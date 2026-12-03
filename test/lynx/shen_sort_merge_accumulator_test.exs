defmodule Lynx.ShenSortMergeAccumulatorTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "count's exact equality split checks both symbolic branches", context do
    [{module, beam}] =
      Code.compile_string("""
      defmodule Lynx.ShenCountEqualityProbe do
        @compile :debug_info
        def count([], _value), do: 0
        def count([head | tail], value),
          do: if(head === value, do: 1, else: 0) + count(tail, value)
        def singleton(head, value), do: count([head], value) === if(head === value, do: 1, else: 0)
        def dropped(head, value), do: count([head], value) === 0
      end
      """)

    params = [Lynx.var(:head), Lynx.var(:value)]
    proof = ~s|(returns (cases-erlang-exact-equality "head" "value" (evaluate) (evaluate)))|
    law = %{name: {:singleton_count, params}, ensures: :singleton, proof: proof}
    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "count-split")]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    bad =
      Lynx.verify(
        beam,
        [%{law | name: {:dropped_count, params}, ensures: :dropped}],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "count-drop"))
      )

    assert Enum.any?(bad, &(&1.status == :error)), inspect(bad, pretty: true)
    assert apply(module, :count, [[:x], :x]) == 1
    assert apply(module, :count, [[:x], :y]) == 0
    refute apply(module, :dropped, [:x, :x])
  end

  @tag :tmp_dir
  test "reverse is total on proper lists for any accumulator", context do
    [{module, beam}] =
      Code.compile_string("""
      defmodule Lynx.ShenReverseTotalProbe do
        @compile :debug_info
        def proper([]), do: true
        def proper([_ | tail]), do: proper(tail)
        def proper(_), do: false
        def yes, do: {proper([]), :lists.reverse([], [])} === {true, []}
      end
      """)

    v = fn name -> ~s|(ev-var "#{name}")| end

    proper = fn x ->
      ~s|(returns "Elixir.Lynx.ShenReverseTotalProbe" "proper" (#{x}) (ev-atom "true"))|
    end

    reverse = fn x, acc, result ->
      ~s|(returns "Erlang.lists" "reverse" (#{x} #{acc}) #{result})|
    end

    quantified = fn x ->
      ~s|(forall "acc" (exists "out" #{reverse.(x, v.("acc"), v.("out"))}))|
    end

    goal = ~s|(forall "xs" (implies #{proper.(v.("xs"))} #{quantified.(v.("xs"))}))|
    new_acc = ~s|(ev-cons #{v.("head")} #{v.("acc0")})|
    tail = v.("tail")
    recursive = ~s|(exists "out" #{reverse.(tail, new_acc, v.("out"))})|
    tail_hyp = ~s|(apply #{proper.(tail)} (hypothesis) (list-predicate-tail))|
    recursive_proof = ~s|(forall-elim #{quantified.(tail)} #{new_acc} #{tail_hyp})|
    fact = reverse.(tail, new_acc, v.("answer"))
    base = ~s|(intro (forall-intro "acc0" (exists-evaluate)))|

    step =
      ~s|(intro (forall-intro "acc0" (exists-elim #{recursive} "answer" #{recursive_proof} (exists-intro #{v.("answer")} (with-fact #{fact} (hypothesis) (evaluate-known))))))|

    induction = ~s|(induct-list "head" "tail" #{base} #{step} (vacuous))|
    proof = ~s|(returns (with-aux #{goal} #{induction} (evaluate)))|
    law = %{name: {:reverse_totality, []}, ensures: :yes, proof: proof}
    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "reverse-total")]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    bad_goal = String.replace(goal, v.("out"), v.("acc"))
    bad_proof = String.replace(proof, goal, bad_goal)

    bad =
      Lynx.verify(
        beam,
        [%{law | proof: bad_proof}],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "reverse-total-mutated"))
      )

    assert Enum.any?(bad, &(&1.status == :error)), inspect(bad, pretty: true)
    assert apply(module, :proper, [[1, 2, 3]])
    assert :lists.reverse([1, 2, 3], [:a]) == [3, 2, 1, :a]
    refute :lists.reverse([1, 2, 3], [:a]) == [:a]
  end

  @tag :tmp_dir
  test "both translated merge worker base returns preserve symbolic accumulator length",
       context do
    [{_, beam}] =
      Code.compile_string("""
      defmodule Lynx.ShenMergeWorkerBaseProbe do
        @compile :debug_info
        def yes(x), do: :lists.merge([x], [x]) === [x, x]
      end
      """)

    h = ~s|(ev-var "head")|
    pending = ~s|(ev-var "pending")|
    acc = ~s|(ev-var "acc")|
    size = ~s|(ev-var "size")|
    r1 = ~s|(ev-cons #{h} #{acc})|
    r2 = ~s|(ev-cons #{h} (ev-cons #{pending} #{acc}))|
    len = ~s|(returns "Erlang.erlang" "length" (#{acc}) #{size})|

    one =
      ~s|(and (returns "Erlang.lists" "merge2_1" ((ev-nil) #{h} (ev-nil) #{acc}) #{r1}) (returns "Erlang.erlang" "length" (#{r1}) (ev-add #{size} (ev-int "1"))))|

    two =
      ~s|(and (returns "Erlang.lists" "merge2_2" ((ev-nil) #{pending} (ev-nil) #{acc} #{h}) #{r2}) (returns "Erlang.erlang" "length" (#{r2}) (ev-add #{size} (ev-int "2"))))|

    body =
      ~s|(forall "head" (forall "pending" (forall "acc" (forall-integer "size" (implies #{len} (and #{one} #{two}))))))|

    base_proof =
      ~s|(forall-intro "head1" (forall-intro "pending1" (forall-intro "acc1" (forall-integer-intro "size1" (intro (with-list-length "acc1" (ev-var "size1") (hypothesis) (and-intro (and-intro (evaluate-known) (evaluate-known)) (and-intro (evaluate-known) (evaluate-known)))))))))|

    proof = ~s|(returns (with-aux #{body} #{base_proof} (evaluate)))|
    law = %{name: {:worker_bases, [Lynx.var(:x)]}, ensures: :yes, proof: proof}
    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "worker-bases")]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    mutated =
      String.replace(proof, ~s|(ev-add #{size} (ev-int "2"))|, ~s|(ev-add #{size} (ev-int "1"))|)

    bad_reports =
      Lynx.verify(
        beam,
        [%{law | proof: mutated}],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "worker-bases-mutated"))
      )

    assert Enum.any?(bad_reports, &(&1.status == :error)), inspect(bad_reports, pretty: true)

    host_acc = [:kept, :kept, 17]
    assert length(:lists.reverse([], [:head | host_acc])) == length(host_acc) + 1
    assert length(:lists.reverse([], [:head, :pending | host_acc])) == length(host_acc) + 2
    refute length(:lists.reverse([], [:head, :pending | host_acc])) == length(host_acc) + 1
  end

  @tag :tmp_dir
  test "translated merge worker left branch follows its checked recursive return", context do
    [{_, beam}] =
      Code.compile_string("""
      defmodule Lynx.ShenMergeBranchProbe do
        @compile :debug_info
        def yes(x), do: :lists.merge([x], [x]) === [x, x]
      end
      """)

    h = ~s|(ev-var "head")|
    t = ~s|(ev-var "tail")|
    rh = ~s|(ev-var "right_head")|
    rt = ~s|(ev-var "right_tail")|
    acc = ~s|(ev-var "acc")|
    result = ~s|(ev-var "result")|
    compare = ~s|(returns "Erlang.erlang" "=<" (#{h} #{rh}) (ev-atom "true"))|

    recursive =
      ~s|(returns "Erlang.lists" "merge2_1" (#{t} #{rh} #{rt} (ev-cons #{h} #{acc})) #{result})|

    parent =
      ~s|(returns "Erlang.lists" "merge2_1" ((ev-cons #{h} #{t}) #{rh} #{rt} #{acc}) #{result})|

    branch = ~s|(implies #{compare} (implies #{recursive} #{parent}))|
    vars = ["head", "tail", "right_head", "right_tail", "acc", "result"]
    quantified = Enum.reduce(Enum.reverse(vars), branch, fn v, b -> ~s|(forall "#{v}" #{b})| end)

    branch_proof =
      ~s|(intro (intro (with-fact #{compare} (hypothesis) (with-fact #{recursive} (hypothesis) (evaluate-known)))))|

    introductions =
      Enum.reduce(Enum.reverse(vars), branch_proof, fn v, p ->
        ~s|(forall-intro "#{v}_fresh" #{String.replace(p, ~s|"#{v}"|, ~s|"#{v}_fresh"|)})|
      end)

    proof = ~s|(returns (with-aux #{quantified} #{introductions} (evaluate)))|
    law = %{name: {:worker_branch, [Lynx.var(:x)]}, ensures: :yes, proof: proof}
    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "worker-branch")]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    bad_recursive = String.replace(recursive, "(ev-cons #{h} #{acc})", acc)
    bad_proof = String.replace(proof, recursive, bad_recursive)

    bad_reports =
      Lynx.verify(
        beam,
        [%{law | proof: bad_proof}],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "wrong-worker-accumulator"))
      )

    assert Enum.any?(bad_reports, &(&1.status == :error)), inspect(bad_reports, pretty: true)

    # Generalize both worker lists, their length witnesses, all other worker
    # arguments and the accumulator under one measure-indexed motive.
    a = ~s|(ev-var "left_size")|
    b = ~s|(ev-var "right_size")|
    len_l = ~s|(returns "Erlang.erlang" "length" (#{t}) #{a})|
    len_r = ~s|(returns "Erlang.erlang" "length" (#{rt}) #{b})|

    body = fn n ->
      sum = ~s|(returns "Erlang.erlang" "+" (#{a} #{b}) (ev-add #{n} (ev-int "-1")))|
      inner = ~s|(implies #{len_l} (implies #{len_r} (implies #{sum} #{branch})))|
      inner = ~s|(forall-integer "left_size" (forall-integer "right_size" #{inner}))|
      Enum.reduce(Enum.reverse(vars), inner, fn v, rest -> ~s|(forall "#{v}" #{rest})| end)
    end

    indexed = ~s|(forall-nonnegative-integer "measure" #{body.(~s|(ev-var "measure")|)})|

    wrap = fn p ->
      p =
        ~s|(forall-integer-intro "left_size_fresh" (forall-integer-intro "right_size_fresh" (intro (intro (intro #{p})))))|

      Enum.reduce(Enum.reverse(vars), p, fn v, rest -> ~s|(forall-intro "#{v}_fresh" #{rest})| end)
    end

    fresh_branch_proof =
      Enum.reduce(vars, branch_proof, fn v, p ->
        String.replace(p, ~s|"#{v}"|, ~s|"#{v}_fresh"|)
      end)

    base = wrap.(fresh_branch_proof)
    smaller = ~s|(ev-add (ev-var "left_size_fresh") (ev-var "right_size_fresh"))|
    smaller_motive = body.(smaller)

    bridge =
      ~s|(use-combined-measure (ev-var "tail_fresh") (ev-var "right_tail_fresh") (ev-var "left_size_fresh") (ev-var "right_size_fresh") "k" "-1" (hypothesis) (hypothesis) (hypothesis))|

    step = wrap.(~s|(apply #{smaller_motive} (intro #{fresh_branch_proof}) #{bridge})|)
    induction = ~s|(induct-nonnegative-integer "k" #{base} #{step})|
    measured_proof = ~s|(returns (with-aux #{indexed} #{induction} (evaluate)))|

    measured_reports =
      Lynx.verify(
        beam,
        [%{law | proof: measured_proof}],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "symbolic-worker-measure"))
      )

    assert Enum.all?(measured_reports, &(&1.status == :ok)),
           inspect(measured_reports, pretty: true)

    bad_measure =
      String.replace(bridge, ~s|(ev-var "tail_fresh")|, ~s|(ev-var "right_tail_fresh")|)

    invalid_proof = String.replace(measured_proof, bridge, bad_measure)

    invalid_reports =
      Lynx.verify(
        beam,
        [%{law | proof: invalid_proof}],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "symbolic-wrong-measure"))
      )

    assert Enum.any?(invalid_reports, &(&1.status == :error)),
           inspect(invalid_reports, pretty: true)
  end

  @tag :tmp_dir
  test "combined list measure reifies only a checked smaller induction instance", context do
    [{_, beam}] =
      Code.compile_string("""
      defmodule Lynx.ShenCombinedMeasureProbe do
        @compile :debug_info
        def yes, do: true
      end
      """)

    motive =
      ~s|(forall-nonnegative-integer "n" (returns "Erlang.erlang" "is_integer" ((ev-var "n")) (ev-atom "true")))|

    instance =
      ~s|(returns "Erlang.erlang" "is_integer" ((ev-add (ev-int "1") (ev-int "0"))) (ev-atom "true"))|

    bridge =
      ~s|(use-combined-measure (ev-cons (ev-int "1") (ev-nil)) (ev-nil) (ev-int "1") (ev-int "0") "k" "-1" (evaluate-known) (evaluate-known) (evaluate-known))|

    step =
      ~s|(cases-integer-bound "k" "2" (evaluate-known) (cases-integer-bound "k" "3" (with-fact #{instance} #{bridge} (evaluate-known)) (evaluate-known)))|

    induction = ~s|(induct-nonnegative-integer "k" (evaluate-known) #{step})|
    proof = ~s|(returns (with-aux #{motive} #{induction} (evaluate)))|
    law = %{name: {:combined_measure, []}, ensures: :yes, proof: proof}
    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "measure")]

    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for {bad_bridge, name} <- [
          {String.replace(bridge, ~s|(ev-cons (ev-int "1") (ev-nil))|, ~s|(ev-nil)|),
           "wrong-length"},
          {String.replace(bridge, ~s|"-1"|, ~s|"0"|), "not-smaller"},
          {String.replace(bridge, ~s|"-1"|, ~s|"-2"|), "wrong-sum"}
        ] do
      bad_proof = String.replace(proof, bridge, bad_bridge)
      bad_opts = Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, name))
      bad_reports = Lynx.verify(beam, [%{law | proof: bad_proof}], bad_opts)
      assert Enum.any?(bad_reports, &(&1.status == :error)), inspect(bad_reports, pretty: true)
    end

    wrong_motive =
      String.replace(proof, instance, String.replace(instance, "is_integer", "is_boolean"))

    wrong_opts = Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "wrong-motive"))
    wrong_reports = Lynx.verify(beam, [%{law | proof: wrong_motive}], wrong_opts)
    assert Enum.any?(wrong_reports, &(&1.status == :error)), inspect(wrong_reports, pretty: true)
  end

  @tag :tmp_dir
  test "checked comparator split supports OTP merge reasoning and rejects a false branch claim",
       context do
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
      Lynx.verify(
        beam,
        [false_law],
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
