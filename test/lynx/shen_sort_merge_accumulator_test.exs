defmodule Lynx.ShenSortMergeAccumulatorTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "combined list measure reifies only a checked smaller induction instance", context do
    [{_, beam}] = Code.compile_string("""
    defmodule Lynx.ShenCombinedMeasureProbe do
      @compile :debug_info
      def yes, do: true
    end
    """)

    motive = ~s|(forall-nonnegative-integer "n" (returns "Erlang.erlang" "is_integer" ((ev-var "n")) (ev-atom "true")))|
    instance = ~s|(returns "Erlang.erlang" "is_integer" ((ev-add (ev-int "1") (ev-int "0"))) (ev-atom "true"))|
    bridge = ~s|(use-combined-measure (ev-cons (ev-int "1") (ev-nil)) (ev-nil) (ev-int "1") (ev-int "0") "k" "-1" (evaluate-known) (evaluate-known) (evaluate-known))|
    step = ~s|(cases-integer-bound "k" "2" (evaluate-known) (cases-integer-bound "k" "3" (with-fact #{instance} #{bridge} (evaluate-known)) (evaluate-known)))|
    induction = ~s|(induct-nonnegative-integer "k" (evaluate-known) #{step})|
    proof = ~s|(returns (with-aux #{motive} #{induction} (evaluate)))|
    law = %{name: {:combined_measure, []}, ensures: :yes, proof: proof}
    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "measure")]

    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for {bad_bridge, name} <- [
          {String.replace(bridge, ~s|(ev-cons (ev-int "1") (ev-nil))|, ~s|(ev-nil)|), "wrong-length"},
          {String.replace(bridge, ~s|"-1"|, ~s|"0"|), "not-smaller"},
          {String.replace(bridge, ~s|"-1"|, ~s|"-2"|), "wrong-sum"}
        ] do
      bad_proof = String.replace(proof, bridge, bad_bridge)
      bad_opts = Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, name))
      bad_reports = Lynx.verify(beam, [%{law | proof: bad_proof}], bad_opts)
      assert Enum.any?(bad_reports, &(&1.status == :error)), inspect(bad_reports, pretty: true)
    end

    wrong_motive = String.replace(proof, instance, String.replace(instance, "is_integer", "is_boolean"))
    wrong_opts = Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "wrong-motive"))
    wrong_reports = Lynx.verify(beam, [%{law | proof: wrong_motive}], wrong_opts)
    assert Enum.any?(wrong_reports, &(&1.status == :error)), inspect(wrong_reports, pretty: true)
  end

  @tag :tmp_dir
  test "checked comparator split supports OTP merge reasoning and rejects a false branch claim", context do
    [{module, beam}] =
      Code.compile_string("""
      defmodule Lynx.ShenSortMergeAccumulator do
        @compile :debug_info
        def comparator_total(left, right), do: is_boolean(left <= right)
        def comparator_always_true(left, right), do: left <= right

        def multiplicity([], _value), do: 0
        def multiplicity([head | tail], value),
          do: if(head === value, do: 1, else: 0) + multiplicity(tail, value)
      end
      """)

    params = [Lynx.var(:left), Lynx.var(:right)]
    proof = ~s|(returns (cases-erlang-order "left" "right" (evaluate) (evaluate)))|
    opts = [
      backend: :shen,
      cache: false,
      debug_dir: Path.join(context.tmp_dir, "comparator-split")
    ]

    total_law = %{
      name: {:comparator_total, params},
      ensures: :comparator_total,
      proof: proof
    }
    total_reports = Lynx.verify(beam, [total_law], opts)
    assert Enum.all?(total_reports, &(&1.status == :ok)), inspect(total_reports, pretty: true)

    false_law = %{
      name: {:comparator_always_true, params},
      ensures: :comparator_always_true,
      proof: proof
    }
    false_reports =
      Lynx.verify(beam, [false_law],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "comparator-false"))
      )
    assert Enum.any?(false_reports, &(&1.status == :error)), inspect(false_reports, pretty: true)

    assert apply(module, :comparator_total, [2, 5])
    refute apply(module, :comparator_always_true, [5, 2])

    left = [1, 3, 3, 8]
    right = [2, 3, 7]
    acc = [3, 9]
    actual = :lists.merge(left, right) ++ acc
    expected = left ++ right ++ acc
    assert apply(module, :multiplicity, [actual, 3]) ==
             apply(module, :multiplicity, [expected, 3])
    refute apply(module, :multiplicity, [actual, 3]) ==
             apply(module, :multiplicity, [expected, 3]) + 1
  end
end
