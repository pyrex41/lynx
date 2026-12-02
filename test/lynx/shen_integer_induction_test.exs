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
      proof: certificate("stop", [{nil, -1}])
    }

    debug_dir = Path.join(context.tmp_dir, "shen-evidence")
    opts = [backend: :shen, cache: false, debug_dir: debug_dir]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [-2, 0, 1] do
      reports = Lynx.verify(beam, [%{law | proof: certificate("stop", [{nil, invalid}])}], opts)
      assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    end
  end

  @tag :tmp_dir
  test "strong induction splits the range before a decrement of two", context do
    {_module, beam} = compile_fixture(context.tmp_dir)

    law = %{
      name: {:done_two, [Lynx.var(:n)]},
      requires: :requires,
      ensures: :done_two,
      proof: certificate("stop_two", [{2, -2}])
    }

    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "shen-evidence")]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    wrong = %{law | proof: certificate("stop_two", [{2, -1}])}
    reports = Lynx.verify(beam, [wrong], opts)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end

  @tag :tmp_dir
  test "strong induction uses the matching decrement in each branch", context do
    {_module, beam} = compile_fixture(context.tmp_dir)

    law = %{
      name: {:done_mixed, [Lynx.var(:n)]},
      requires: :requires,
      ensures: :done_mixed,
      proof: certificate("stop_mixed", [{2, -2}, {4, -4}])
    }

    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "shen-evidence")]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    wrong = %{law | proof: certificate("stop_mixed", [{2, -2}, {4, -2}])}
    reports = Lynx.verify(beam, [wrong], opts)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end

  defp certificate(call, branches) do
    proposition = ~s|(forall-nonnegative-integer "m" #{stop_returns(call, ~s|(ev-var "m")|)})|

    step =
      Enum.reduce(branches, "(evaluate)", fn {cut, decrement}, below ->
        index = ~s|(ev-add (ev-var "k") (ev-int "#{decrement}"))|

        justified =
          ~s|(with-fact #{stop_returns(call, index)} (use-induction-hypothesis #{index}) (evaluate))|

        if cut, do: ~s|(cases-integer-bound "k" "#{cut}" #{below} #{justified})|, else: justified
      end)

    """
    (cases-integer "n"
      (cases-integer-bound "n" "0" (vacuous)
        (returns (intro
          (with-aux #{proposition}
            (induct-nonnegative-integer "k" (evaluate) #{step})
            (with-fact #{stop_returns(call, ~s|(ev-var "n")|)}
              (forall-nonnegative-integer-elim #{proposition} (ev-var "n") (hypothesis))
              (evaluate))))))
      (vacuous))
    """
  end

  defp stop_returns(call, index),
    do:
      ~s|(returns "Erlang.shen_integer_induction_fixture" "#{call}" (#{index}) (ev-atom "done"))|

  defp compile_fixture(directory) do
    path = Path.join(directory, "shen_integer_induction_fixture.erl")

    File.write!(
      path,
      """
      -module(shen_integer_induction_fixture).
      -export([stop/1, stop_two/1, stop_mixed/1, requires/1, done/1, done_two/1, done_mixed/1]).
      stop(N) when N > 0 -> stop(N - 1);
      stop(_N) -> done.
      stop_two(N) when N >= 2 -> stop_two(N - 2);
      stop_two(_N) -> done.
      stop_mixed(N) when N >= 4 -> stop_mixed(N - 4);
      stop_mixed(N) when N >= 2 -> stop_mixed(N - 2);
      stop_mixed(_N) -> done.
      requires(N) -> is_integer(N) andalso N >= 0.
      done(N) -> stop(N) =:= done.
      done_two(N) -> stop_two(N) =:= done.
      done_mixed(N) -> stop_mixed(N) =:= done.
      """
    )

    case :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors]) do
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile induction fixture: #{inspect(other)}")
    end
  end
end
