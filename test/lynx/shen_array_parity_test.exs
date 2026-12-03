defmodule Lynx.ShenArrayParityTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "closed OTP array update law agrees with the host and rejects a false comparison",
       context do
    {module, beam} =
      compile_erlang!(
        """
        -module(shen_array_parity).
        -export([update_readback/0, wrong_readback/0]).

        update_readback() ->
            Original = array:new(2, [{default, missing}]),
            Updated = array:set(1, value, Original),
            array:get(1, Updated) =:= value andalso
            array:size(Updated) =:= 2.

        wrong_readback() ->
            Original = array:new(2, [{default, missing}]),
            Updated = array:set(1, value, Original),
            array:get(1, Updated) =:= missing.
        """,
        context.tmp_dir
      )

    assert {:module, ^module} = :code.load_binary(module, ~c"shen_array_parity.erl", beam)
    assert apply(module, :update_readback, [])
    refute apply(module, :wrong_readback, [])

    opts = [backend: :shen, cache: false]
    law = %{name: {:update_readback, []}, ensures: :update_readback, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    wrong = %{law | name: {:wrong_readback, []}, ensures: :wrong_readback}
    reports = Lynx.verify(beam, [wrong], opts)

    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end

  @tag :tmp_dir
  test "the original partial-update contract reaches Shen but needs more than evaluation",
       context do
    {module, beam} =
      compile_erlang!(
        """
        -module(shen_array_contract_probe).
        -export([can_set/4, update_contract/4]).

        can_set(Index, Value, _Last, Array) ->
            try array:set(Index, Value, Array) of
                _ -> true
            catch
                _:_ -> false
            end.

        update_contract(Index, First, Last, Array) ->
            Written = array:set(Index, First, Array),
            array:get(Index, Written) =:= First andalso
            array:size(Written) =:= erlang:max(array:size(Array), Index + 1) andalso
            array:set(Index, Last, Written) =:= array:set(Index, Last, Array).
        """,
        context.tmp_dir
      )

    assert {:module, ^module} =
             :code.load_binary(module, ~c"shen_array_contract_probe.erl", beam)

    law = %{
      name:
        {:set_obeys_update_contract,
         [Lynx.var(:index), Lynx.var(:first), Lynx.var(:last), Lynx.var(:array)]},
      requires: :can_set,
      ensures: :update_contract,
      proof: "(normalize)"
    }

    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.diagnostics, fn diagnostic ->
               diagnostic.severity == :error and
                 String.contains?(
                   diagnostic.message,
                   "certificate does not prove the original Lynx theorem"
                 )
             end)
           end),
           "the symbolic update contract unexpectedly verified with evaluation alone"
  end

  defp compile_erlang!(source, directory) do
    path = Path.join(directory, "shen_array_parity.erl")
    File.write!(path, source)

    case :compile.file(String.to_charlist(path), [
           :binary,
           :debug_info,
           :return_errors,
           :return_warnings
         ]) do
      {:ok, module, beam, _warnings} -> {module, beam}
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile array parity fixture: #{inspect(other)}")
    end
  end
end
