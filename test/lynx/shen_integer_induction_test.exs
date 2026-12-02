defmodule Lynx.ShenIntegerInductionTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "nonnegative induction proves a quantified recursive result", context do
    {_module, beam} = compile_fixture(context.tmp_dir)

    law = %{
      name: {:done, [Lynx.var(:n)]},
      requires: :requires,
      ensures: :done,
      proof: certificate(-1)
    }

    debug_dir = Path.join(context.tmp_dir, "shen-evidence")
    opts = [backend: :shen, cache: false, debug_dir: debug_dir]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [-2, 0, 1] do
      reports = Lynx.verify(beam, [%{law | proof: certificate(invalid)}], opts)
      assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    end
  end

  defp certificate(decrement) do
    proposition = ~s|(forall-nonnegative-integer "m" #{stop_returns(~s|(ev-var "m")|)})|
    step_index = ~s|(ev-add (ev-var "k") (ev-int "#{decrement}"))|

    """
    (cases-integer "n"
      (cases-integer-bound "n" "0" (vacuous)
        (returns (intro
          (with-aux #{proposition}
            (induct-nonnegative-integer "k" (evaluate)
              (with-fact #{stop_returns(step_index)} (use-induction-hypothesis #{step_index}) (evaluate)))
            (with-fact #{stop_returns(~s|(ev-var "n")|)}
              (forall-nonnegative-integer-elim #{proposition} (ev-var "n") (hypothesis))
              (evaluate))))))
      (vacuous))
    """
  end

  defp stop_returns(index),
    do: ~s|(returns "Erlang.shen_integer_induction_fixture" "stop" (#{index}) (ev-atom "done"))|

  defp compile_fixture(directory) do
    path = Path.join(directory, "shen_integer_induction_fixture.erl")

    File.write!(
      path,
      """
      -module(shen_integer_induction_fixture).
      -export([stop/1, requires/1, done/1]).
      stop(N) when N > 0 -> stop(N - 1);
      stop(_N) -> done.
      requires(N) -> is_integer(N) andalso N >= 0.
      done(N) -> stop(N) =:= done.
      """
    )

    case :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors]) do
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile induction fixture: #{inspect(other)}")
    end
  end
end
