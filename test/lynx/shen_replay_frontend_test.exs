defmodule Lynx.ShenReplayFrontendTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "checks the closed spawn witness against its emitted helper", context do
    source = Path.join(context.tmp_dir, "replay_frontend.erl")

    File.write!(source, """
    -module(shen_replay_frontend).
    -export([ensures/0]).

    ensures() ->
        Parent = self(),
        spawn(fun() -> Parent ! hello end),
        receive hello -> true end.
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
                  diagnostic.message == "invalid closed spawn certificate"
             end)
            end),
            inspect(reports, pretty: true)

    trace = """
    (spawn-send-replay
      ((0 spawn) (0 send) (0 handle) (0 receive) (0 parent-exit) (0 child-exit)))
    """

    proved = Lynx.verify(beam, [%{law | proof: trace}], backend: :shen, cache: false)
    assert [%{status: :ok} | _] = proved
    assert Enum.all?(proved, &(&1.status == :ok)), inspect(proved, pretty: true)
  end

  @tag :tmp_dir
  test "a portable single-root replay proves the Erlang reaches outcome", context do
    source = Path.join(context.tmp_dir, "self_roundtrip.erl")

    File.write!(source, """
    -module(shen_self_roundtrip).
    -export([run/0]).

    run() ->
        self() ! hello,
        receive hello -> true end.
    """)

    {:ok, :shen_self_roundtrip, beam} =
      :compile.file(String.to_charlist(source), [:binary, :debug_info, :return_errors])

    {:module, :shen_self_roundtrip} =
      :code.load_binary(:shen_self_roundtrip, String.to_charlist(source), beam)

    assert Task.await(Task.async(fn -> apply(:shen_self_roundtrip, :run, []) end)) === true

    certificate = self_roundtrip_certificate()
    law = %{name: {:self_roundtrip, []}, reaches: :run, proof: certificate}
    debug_dir = Path.join(context.tmp_dir, "self-roundtrip")
    opts = [backend: :shen, cache: false, debug_dir: debug_dir]

    reports = Lynx.verify(beam, [law], opts)

    request = debug_dir |> Path.join("request.json") |> File.read!() |> JSON.decode!()

    theorem =
      request["files"] |> Enum.flat_map(& &1["contents"]) |> Enum.find(&(&1["kind"] == "theorem"))

    assert %{
             "name" => "self_roundtrip",
             "proof" => %{"source" => ^certificate},
             "reaches" => %{"name" => "run", "purity" => "concurrent"}
           } = theorem

    assert reports != []
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    expectation =
      law
      |> Map.delete(:reaches)
      |> Map.merge(%{ensures: :run, proof: "(single-root-all-runs)"})

    all_runs = Lynx.verify(beam, [expectation], backend: :shen, cache: false)
    assert [%{status: :ok} | _] = all_runs
    assert Enum.all?(all_runs, &(&1.status == :ok)), inspect(all_runs, pretty: true)

    reject = fn beam, proof, name ->
      reports =
        Lynx.verify(beam, [%{law | proof: proof}],
          backend: :shen,
          cache: false,
          debug_dir: Path.join(context.tmp_dir, name)
        )

      assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    end

    reject.(beam, self_roundtrip_certificate(false_terminal: true), "false-terminal")
    reject.(beam, self_roundtrip_certificate(trace: :incomplete), "incomplete-trace")
    reject.(beam, self_roundtrip_certificate(trace: :wrong_event), "wrong-trace")

    mismatched_source = Path.join(context.tmp_dir, "mismatched.erl")

    File.write!(mismatched_source, """
    -module(shen_mismatched_source).
    -export([run/0]).

    run() ->
        self() ! hello,
        receive hello -> false end.
    """)

    {:ok, :shen_mismatched_source, mismatched_beam} =
      :compile.file(String.to_charlist(mismatched_source), [:binary, :debug_info, :return_errors])

    reject.(mismatched_beam, certificate, "mismatched-source")

    reject.(
      mismatched_beam,
      self_roundtrip_certificate(false_terminal: true),
      "false-otp-outcome"
    )
  end

  defp self_roundtrip_certificate(opts \\ []) do
    trace =
      case Keyword.get(opts, :trace) do
        :incomplete ->
          Enum.drop(self_roundtrip_trace(), -1)

        :wrong_event ->
          List.replace_at(
            self_roundtrip_trace(),
            2,
            replay_event("handle", "0", "0", replay_atom("not_hello"))
          )

        _ ->
          self_roundtrip_trace()
      end

    trace =
      if Keyword.get(opts, :false_terminal, false) do
        List.replace_at(trace, -1, replay_event("exit", "0", replay_atom("false")))
      else
        trace
      end

    "(single-root-replay (ja (#{Enum.join(trace, " ")})))"
  end

  defp self_roundtrip_trace do
    [
      replay_event("self", "0"),
      replay_event("send", "0", "0", replay_atom("hello")),
      replay_event("handle", "0", "0", replay_atom("hello")),
      replay_event("receive", "0", replay_atom("hello")),
      replay_event("exit", "0", replay_atom("true"))
    ]
  end

  defp replay_event(name, index),
    do: replay_step(index, ~s|(ja ("#{name}" (ji "#{index}")))|)

  defp replay_event(name, index, payload),
    do: replay_step(index, ~s|(ja ("#{name}" (ji "#{index}") #{payload}))|)

  defp replay_event(name, index, process, payload),
    do: replay_step(index, ~s|(ja ("#{name}" (ji "#{index}") (ji "#{process}") #{payload}))|)

  defp replay_step(index, event),
    do: ~s|(jo (("index" (ji "#{index}")) ("event" #{event})))|

  defp replay_atom(value), do: ~s|(ja ("atom" "#{value}"))|

  test "generated reaches predicates check one Elixir execution" do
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
