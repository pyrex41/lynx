defmodule Lynx.ShenReplayFrontendTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "assembles a reaches witness and rejects it at the unsupported Shen boundary", context do
    source = Path.join(context.tmp_dir, "replay_frontend.erl")

    File.write!(source, """
    -module(shen_replay_frontend).
    -export([ensures/0]).

    ensures() ->
        Parent = self(),
        spawn(fun() -> Parent ! ping end),
        receive ping -> true end.
    """)

    {:ok, :shen_replay_frontend, beam} =
      :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors])

    law = %{
      name: {:a_reachable_outcome, []},
      reaches: :ensures,
      proof: "(normalize)"
    }

    debug_dir = Path.join(context.tmp_dir, "reaches-request")

    reports =
      Lynx.verify(beam, [law],
        backend: :shen,
        cache: false,
        debug_dir: debug_dir
      )

    request = debug_dir |> Path.join("request.json") |> File.read!() |> JSON.decode!()

    theorem =
      request["files"] |> Enum.flat_map(& &1["contents"]) |> Enum.find(&(&1["kind"] == "theorem"))

    assert %{"name" => "a_reachable_outcome", "reaches" => %{"name" => "ensures"}} = theorem
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.diagnostics, fn diagnostic ->
               diagnostic.severity == :error and
                 diagnostic.message ==
                   "lynx-shen runtime: only pure and sequential definitions are supported"
             end)
           end),
           inspect(reports, pretty: true)
  end

  test "the reaches frontend accepts a true witness and rejects a false witness" do
    defmodule WitnessDsl do
      use ExUnit.Case, register: false
      use Lynx.Case

      laws "witness" do
        law reachable, reaches: true
        law unreachable, reaches: false
      end
    end

    assert WitnessDsl.reachable()

    assert_raise RuntimeError, "law unreachable/0 reaches returned false", fn ->
      WitnessDsl.unreachable()
    end
  end

  test "the frontend rejects malformed reaches law options" do
    assert_raise CompileError, ~r/law accepts only one of :expects and :reaches/, fn ->
      Code.eval_quoted(
        quote do
          defmodule MalformedReplayLaw do
            use ExUnit.Case, register: false
            use Lynx.Case

            laws "malformed" do
              law invalid, reaches: true, expects: true
            end
          end
        end
      )
    end
  end
end
