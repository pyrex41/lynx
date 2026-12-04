defmodule Lynx.ShenSequenceContractProbeTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "the live original sequence law and its index mutation retain the original guard", context do
    {module, beam} = compile_original_sequence()
    {mutated, mutated_beam} = compile_original_sequence(mutate: true)
    for args <- [[1, 3, 1, 1], [3, 1, -1, 1]] do
      assert apply(module, :sequence_formula_requires, args)
      assert apply(module, :sequence_formula_ensures, args)
      assert apply(mutated, :sequence_formula_requires, args)
      refute apply(mutated, :sequence_formula_ensures, args)
    end
    for args <- [[5, 4, 1, 0], [4, 5, -1, 0], [7, 7, 0, 0], [7, 7, 0, 1]] do
      assert apply(module, :sequence_formula_requires, args)
      assert apply(module, :sequence_formula_ensures, args)
    end
    for args <- [[5, 3, 1, 0], [4, 6, -1, 0], [1, 2, 0, 0], [1, 3, 1, -1]] do
      refute apply(module, :sequence_formula_requires, args)
    end

    law = %{
      name: {:sequence_formula, Enum.map([:first, :last, :step, :index], &Lynx.var/1)},
      requires: :sequence_formula_requires,
      ensures: :sequence_formula_ensures,
      proof: "(normalize)"
    }
    files =
      Lynx.Translation.new()
      |> Lynx.Translation.add(beam)
      |> Lynx.Translation.verify(module, [law])
      |> Lynx.Translation.assemble()
    theorem_file = Enum.find(files, &(&1["module"] == "Elixir.#{inspect(module)}.laws"))
    assert %{"name" => "sequence_formula", "params" => ["first", "last", "step", "index"],
      "requires" => %{"name" => "sequence_formula_requires"},
      "ensures" => %{"name" => "sequence_formula_ensures"}} =
      Enum.find(theorem_file["contents"], &(&1["kind"] == "theorem"))

    first = ~s|(ev-var "first")|
    last = ~s|(ev-var "last")|
    step = ~s|(ev-var "step")|
    index = ~s|(ev-var "index")|
    boundary = ~s|(ev-add #{first} (ev-neg #{step}))|
    count = ~s|(ev-div (ev-add (ev-add #{last} (ev-neg #{first})) #{step}) #{step})|
    bounds = ~s|(cases-integer-expression-relation #{index} #{count} (normalize) (normalize))|
    positive = ~s|(cases-integer-expression-relation #{last} #{boundary} (vacuous) #{bounds})|
    negative = ~s|(cases-integer-expression-relation #{boundary} #{last} (vacuous) #{bounds})|
    signs = ~s|(cases-integer-bound "index" "0" (vacuous)
      (cases-integer-bound "step" "0" #{negative}
        (cases-integer-bound "step" "1" (normalize) #{positive})))|

    proof =
      Enum.reduce(~w(index step last first), signs, fn variable, body ->
        ~s|(cases-integer "#{variable}" #{body} (vacuous))|
      end)

    bridge = %{law | name: {:sequence_count_and_spare, elem(law.name, 1)},
                     ensures: :sequence_count_and_spare, proof: proof}
    reports = Lynx.verify(beam, [bridge], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    zero_proof =
      ~s|(cases-integer-expression-relation #{first} #{last} (vacuous)
          (cases-integer-expression-relation #{last} #{first} (vacuous)
            (cases-integer-bound "index" "1" (normalize) (normalize))))|

    zero_proof =
      ~s|(cases-integer-bound "index" "0" (vacuous)
          (cases-integer-bound "step" "0" (normalize)
            (cases-integer-bound "step" "1" #{zero_proof} (normalize))))|

    zero_proof =
      Enum.reduce(~w(index step last first), zero_proof, fn variable, body ->
        ~s|(cases-integer "#{variable}" #{body} (vacuous))|
      end)

    zero = %{law | name: {:sequence_zero_step, elem(law.name, 1)},
                   ensures: :sequence_zero_step_ensures, proof: zero_proof}
    reports = Lynx.verify(beam, [zero], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    empty_bounds =
      ~s|(cases-integer-expression-relation #{count} (ev-int "1") (normalize) (normalize))|

    empty_proof = String.replace(proof, bounds, empty_bounds)

    empty = %{law | name: {:sequence_empty_count, elem(law.name, 1)},
                    ensures: :sequence_empty_count_ensures, proof: empty_proof}
    reports = Lynx.verify(beam, [empty], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    worker_last = ~s|(ev-add (ev-mul #{step} (ev-add #{count} (ev-int "-1"))) #{first})|
    tail = "(ev-nil)"
    zero_size = ~s|(ev-int "0")|
    result = ~s|(ev-var "public_sequence")|
    invariant = generic_invariant()
    exists = generic_exists(count, worker_last, step, tail, zero_size)
    initial =
      ~s|(forall-elim-many #{invariant} (#{count} #{worker_last} #{step} #{tail} #{zero_size}) (hypothesis))|
    loop = generic_loop(count, worker_last, step, tail, result)
    len = length_return(result, ~s|(ev-add #{count} #{zero_size})|)
    length_branch = """
    (returns (intro
      (with-aux #{invariant} #{generic_step_proof()}
        (exists-elim #{exists} "public_sequence"
          (apply #{length_return(tail, zero_size)} #{initial} (evaluate-known))
          (with-fact #{loop} (and-left #{len} (hypothesis))
            (with-list-length "public_sequence" #{count}
              (apply #{len} (intro (normalize-return (hypothesis)))
                (and-right #{loop} (hypothesis)))
              (evaluate)))))))
    """

    outside_bounds =
      ~s|(cases-integer-expression-relation #{index} #{count} (normalize) #{length_branch})|

    outside = %{law | name: {:sequence_index_outside, elem(law.name, 1)},
                      ensures: :sequence_index_outside_ensures,
                      proof: String.replace(proof, bounds, outside_bounds)}
    reports = Lynx.verify(beam, [outside], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    spare = ~s|(ev-add (ev-add #{count} (ev-neg #{index})) (ev-int "-1"))|
    indexed_invariant = worker_content_invariant()
    indexed_exists = worker_content_observation(spare, index, worker_last, step, tail)
    indexed = ~s|(ev-var "indexed_sequence")|
    indexed_count = ~s|(ev-add (ev-add #{index} #{spare}) (ev-int "1"))|
    indexed_loop = generic_loop(indexed_count, worker_last, step, tail, indexed)
    position = ~s|(ev-add #{index} (ev-int "1"))|
    value = ~s|(ev-add #{worker_last} (ev-neg (ev-mul #{spare} #{step})))|
    nth = ~s|(returns "Erlang.lists" "nth" (#{position} #{indexed}) #{value})|
    nth_1 = ~s|(returns "Erlang.lists" "nth_1" (#{position} #{indexed}) #{value})|
    indexed_facts = ~s|(and #{nth} #{nth_1})|
    indexed_loop_at_count = generic_loop(count, worker_last, step, tail, indexed)

    indexed_branch = """
    (returns (intro
      (with-aux #{invariant} #{generic_step_proof()}
        (with-aux #{indexed_invariant} #{worker_content_induction()}
          (exists-elim #{exists} "public_sequence"
            (apply #{length_return(tail, zero_size)} #{initial} (evaluate-known))
            (exists-elim #{indexed_exists} "indexed_sequence"
              (forall-elim-many #{indexed_invariant} (#{spare} #{index} #{worker_last} #{step} #{tail}) (hypothesis))
              (with-fact #{indexed_loop_at_count}
                (apply #{indexed_loop} (intro (normalize-return (hypothesis)))
                  (and-left #{indexed_facts} (hypothesis)))
                (with-list-length "indexed_sequence" #{count}
                  (deterministic-return "Erlang.lists" "seq_loop"
                    (#{count} #{worker_last} #{step} #{tail})
                    "public_sequence" #{indexed} #{length_return(result, count)}
                    (and-left #{len} (hypothesis))
                    (apply #{indexed_loop} (intro (normalize-return (hypothesis)))
                      (and-left #{indexed_facts} (hypothesis)))
                    (apply #{len} (intro (normalize-return (hypothesis)))
                      (and-right #{loop} (hypothesis))))
                  (with-fact #{nth}
                    (and-left #{nth_1} (and-right #{indexed_loop} (hypothesis)))
                    (with-fact #{nth_1}
                      (and-right #{nth} (and-right #{indexed_loop} (hypothesis)))
                      (evaluate)))))))))))
    """

    nonempty_bounds =
      ~s|(cases-integer-expression-relation #{index} #{count} #{indexed_branch} #{length_branch})|

    completed_bounds =
      ~s|(cases-integer-expression-relation #{count} (ev-int "1") (normalize) #{nonempty_bounds})|

    oriented = String.replace(proof, bounds, completed_bounds)
    completed = String.replace(oriented, "(cases-integer-bound \"step\" \"1\" (normalize)",
      "(cases-integer-bound \"step\" \"1\" #{zero_branch(first, last)}")

    original = %{law | proof: completed}
    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "sequence-original")]
    reports = Lynx.verify(beam, [original], opts)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    rejected = Lynx.verify(mutated_beam, [original],
      Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "sequence-wrong-index")))

    assert Enum.any?(rejected, fn report ->
             Enum.any?(report.diagnostics, &String.contains?(&1.message, "certificate does not prove"))
           end), inspect(rejected, pretty: true)

    if directory = System.get_env("LYNX_SEQUENCE_CERTIFICATE_DIR") do
      File.mkdir_p!(directory)

      File.write!(
        Path.join(directory, "sequence.json"),
        JSON.encode!(%{"Elixir.ListsProofsTest.laws.sequence_formula/4" => completed})
      )
    end
  end

  defp zero_branch(first, last) do
    ~s|(cases-integer-expression-relation #{first} #{last} (vacuous)
        (cases-integer-expression-relation #{last} #{first} (vacuous)
          (cases-integer-bound "index" "1" (normalize) (normalize))))|
  end

  defp compile_original_sequence(opts \\ []) do
    path = Path.expand("../../examples/otp/lists.exs", __DIR__)
    {:ok, quoted} = Code.string_to_quoted(File.read!(path), file: path)
    {_, found} =
      Macro.prewalk(quoted, [], fn
        {:def, _, [{:sequence_contract, _, _}, _]} = node, acc -> {node, [{:contract, node} | acc]}
        {:law, _, [{:sequence_formula, _, args}, options]} = node, acc ->
          {node, [{:law, args, Keyword.fetch!(options, :requires), Keyword.fetch!(options, :expects)} | acc]}
        node, acc -> {node, acc}
      end)
    {:contract, contract} = Enum.find(found, &match?({:contract, _}, &1))
    {:law, args, requires, expects} = Enum.find(found, &match?({:law, _, _, _}, &1))
    contract =
      if Keyword.get(opts, :mutate, false) do
        Macro.postwalk(contract, fn
          {:+, meta, [{:first, _, nil} = first,
                       {:*, mult_meta, [{:index, _, nil} = index, {:step, _, nil} = step]}]} ->
            {:+, meta, [first, {:*, mult_meta, [{:+, meta, [index, 1]}, step]}]}
          node -> node
        end)
      else
        contract
      end
    requires_def = {:def, [], [{:sequence_formula_requires, [], args}, [do: requires]]}
    ensures_def = {:def, [], [{:sequence_formula_ensures, [], args}, [do: expects]]}
    name = String.to_atom("Elixir.LynxOriginalSequence#{System.unique_integer([:positive, :monotonic])}")
    ast = quote do
      defmodule unquote(name) do
        @compile :debug_info
        unquote(contract)
        unquote(requires_def)
        unquote(ensures_def)

        def sequence_zero_step_ensures(first, last, step, index) do
          step !== 0 or sequence_formula_ensures(first, last, step, index)
        end

        def sequence_count_and_spare(first, last, step, index) do
          if step === 0 do
            true
          else
            count = div(last - first + step, step)
            count >= 0 and (index >= count or count - index - 1 >= 0)
          end
        end

        def sequence_empty_count_ensures(first, last, step, index) do
          step === 0 or div(last - first + step, step) >= 1 or
            sequence_formula_ensures(first, last, step, index)
        end

        def sequence_index_outside_ensures(first, last, step, index) do
          step === 0 or index < div(last - first + step, step) or
            sequence_formula_ensures(first, last, step, index)
        end
      end
    end
    [{^name, beam}] = Code.compile_quoted(ast, path)
    {name, beam}
  end

  @tag :tmp_dir
  test "closed worker element formula for arbitrary index and spare", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    invariant = worker_content_invariant()
    proof = ~s|(returns (with-aux #{invariant} #{worker_content_induction()} (evaluate)))|
    law = %{name: {:nth_shift_closed, []}, ensures: :nth_shift_closed, proof: proof}
    check = fn candidate, label ->
      Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, label))
    end
    reports = check.(law, "worker-content")
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong = %{law | proof: String.replace(proof,
      ~s|(ev-add (ev-var "content_last") (ev-neg (ev-mul (ev-var "content_spare") (ev-var "content_step"))))|,
      ~s|(ev-add (ev-add (ev-var "content_last") (ev-neg (ev-mul (ev-var "content_spare") (ev-var "content_step")))) (ev-int "1"))|)}
    assert Enum.any?(check.(wrong, "worker-content-wrong-value"), &(&1.status == :error))
    wrong_index = %{law | proof: String.replace(proof,
      ~s|(ev-add (ev-var "content_index") (ev-int "1"))|,
      ~s|(ev-add (ev-var "content_index") (ev-int "2"))|)}
    assert Enum.any?(check.(wrong_index, "worker-content-wrong-index"), &(&1.status == :error))
    wrong_sign = %{law | proof: String.replace(proof,
      ~s|(ev-neg (ev-mul (ev-var "content_spare") (ev-var "content_step")))|,
      ~s|(ev-mul (ev-var "content_spare") (ev-var "content_step"))|)}
    assert Enum.any?(check.(wrong_sign, "worker-content-wrong-sign"), &(&1.status == :error))
    captured = %{law | proof: String.replace(proof,
      ~s|"content_rec_result"|, ~s|"content_x"|)}
    assert Enum.any?(check.(captured, "worker-content-captured"), &(&1.status == :error))
  end

  @tag :tmp_dir
  test "closed worker decomposition peels its exact last element for every count", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    invariant = worker_peel_invariant()
    proof = ~s|(returns (with-aux #{invariant} #{worker_peel_induction()} (evaluate)))|
    law = %{name: {:segment_closed, []}, ensures: :segment_closed, proof: proof}
    check = fn candidate, label ->
      Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, label))
    end
    reports = check.(law, "worker-peel")
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong = %{law | proof: String.replace(proof,
      ~s|(ev-cons (ev-var "peel_last") (ev-var "peel_tail"))|,
      ~s|(ev-cons (ev-add (ev-var "peel_last") (ev-int "1")) (ev-var "peel_tail"))|)}
    assert Enum.any?(check.(wrong, "worker-peel-wrong"), &(&1.status == :error))
    wrong_sign = %{law | proof: String.replace(proof,
      ~s|(ev-add (ev-var "peel_last") (ev-neg (ev-var "peel_step")))|,
      ~s|(ev-add (ev-var "peel_last") (ev-var "peel_step"))|)}
    assert Enum.any?(check.(wrong_sign, "worker-peel-wrong-sign"), &(&1.status == :error))
    wrong_base = %{law | proof: String.replace(proof, worker_peel_base(3), worker_peel_base(2))}
    assert Enum.any?(check.(wrong_base, "worker-peel-wrong-base"), &(&1.status == :error))
    captured = %{law | proof: String.replace(proof, ~s|"peel_found"|, ~s|"peel_x"|)}
    assert Enum.any?(check.(captured, "worker-peel-captured"), &(&1.status == :error))
  end

  @tag :tmp_dir
  test "closed unbounded nth shift across a checked prefix", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    invariant = shifted_nth_invariant()
    proof = ~s|(returns (with-aux #{invariant} #{shifted_nth_induction()} (evaluate)))|
    law = %{name: {:nth_shift_closed, []}, ensures: :nth_shift_closed, proof: proof}
    check = fn candidate, label ->
      Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, label))
    end
    reports = check.(law, "nth-shift")
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong = %{law | proof: String.replace(proof,
      ~s|(ev-add (ev-add (ev-var "shift_size") (ev-var "shift_index")) (ev-int "1"))|,
      ~s|(ev-add (ev-add (ev-var "shift_size") (ev-var "shift_index")) (ev-int "2"))|)}
    assert Enum.any?(check.(wrong, "nth-shift-wrong-index"), &(&1.status == :error))
    wrong_step = %{law | proof: String.replace(proof,
      ~s|(ev-add (ev-var "shift_n") (ev-int "-1"))|,
      ~s|(ev-add (ev-var "shift_n") (ev-int "1"))|)}
    assert Enum.any?(check.(wrong_step, "nth-shift-wrong-step"), &(&1.status == :error))
    captured = %{law | proof: String.replace(proof, ~s|(forall-intro "shift_v"|,
      ~s|(forall-intro "shift_h"|)}
    assert Enum.any?(check.(captured, "nth-shift-captured"), &(&1.status == :error))
  end

  @tag :tmp_dir
  test "closed unbounded worker segmentation keeps one prefix for every tail", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    invariant = segment_invariant()
    proof = ~s|(returns (with-aux #{invariant} #{segment_induction()} (evaluate)))|
    law = %{name: {:segment_closed, []}, ensures: :segment_closed, proof: proof}
    check = fn candidate, label ->
      Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, label))
    end
    reports = check.(law, "segment-closed")
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong = %{law | proof: String.replace(proof,
      ~s|(returns "Erlang.erlang" "length" ((ev-var "segment_prefix")) (ev-var "segment_count"))|,
      ~s|(returns "Erlang.erlang" "length" ((ev-var "segment_prefix")) (ev-add (ev-var "segment_count") (ev-int "1")))|)}
    assert Enum.any?(check.(wrong, "segment-wrong-length"), &(&1.status == :error))
    wrong_output = %{law | proof: String.replace(proof,
      ~s|(returns "Erlang.erlang" "++" ((ev-var "segment_prefix") (ev-var "segment_tail")) (ev-var "segment_result"))|,
      ~s|(returns "Erlang.erlang" "++" ((ev-var "segment_prefix") (ev-var "segment_tail")) (ev-nil))|)}
    assert Enum.any?(check.(wrong_output, "segment-wrong-output"), &(&1.status == :error))
    wrong_base = %{law | proof: String.replace(proof, segment_base(3), segment_base(2))}
    assert Enum.any?(check.(wrong_base, "segment-wrong-base"), &(&1.status == :error))
    captured = %{law | proof: String.replace(proof, ~s|"seg_acc"|, ~s|"seg_prefix"|)}
    assert Enum.any?(check.(captured, "segment-captured"), &(&1.status == :error))
  end

  @tag :tmp_dir
  test "the translated worker prefix composes with the same arbitrary accumulator", context do
    {module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    {:module, ^module} = :code.load_binary(module, ~c"sequence_content_probe", beam)
    refute apply(module, :assoc_wrong, [2, :value, []])
    n = ~s|(ev-var "n")|
    v = ~s|(ev-var "v")|
    tail = ~s|(ev-var "tail")|
    nil_term = "(ev-nil)"
    zero = ~s|(ev-int "0")|
    first = ~s|(ev-cons #{v} (ev-nil))|
    merged = ~s|(ev-cons #{v} #{tail})|
    prefix = ~s|(ev-var "prefix_result")|
    joined = ~s|(ev-var "joined_result")|
    result = ~s|(ev-var "associated")|
    sinv = seq_length_invariant()
    seq_ex = seq_length_exists(n, nil_term, zero)
    seq_ih = ~s|(forall-elim-many #{sinv} (#{n} #{nil_term} #{zero}) (hypothesis))|
    loop = seq_loop_returns(n, n, nil_term, prefix)
    len = length_return(prefix, ~s|(ev-add #{n} #{zero})|)
    inv = append_association_invariant()
    obs = append_association_observation(prefix, first, tail, merged)
    ih = ~s|(forall-elim-many #{inv} (#{prefix} #{first} #{tail} #{merged} #{n}) (hypothesis))|
    merge = append_return(first, tail, merged)
    initial = append_return(prefix, first, joined)
    left = append_return(joined, tail, result)
    right = append_return(prefix, merged, result)
    inner = ~s|(exists "result" (and
      #{append_return(joined, tail, ~s|(ev-var "result")|)}
      #{append_return(prefix, merged, ~s|(ev-var "result")|)}))|
    fresh = ~s|(ev-var "other_joined")|
    fresh_initial = append_return(prefix, first, fresh)
    fresh_inner = ~s|(exists "result" (and
      #{append_return(fresh, tail, ~s|(ev-var "result")|)}
      #{append_return(prefix, merged, ~s|(ev-var "result")|)}))|
    obs_proof = ~s|(apply #{merge} (apply #{length_return(prefix, n)} #{ih} (evaluate-known)) (evaluate-known))|
    align = ~s|(exists-intrinsic-equal "Erlang.erlang" "++" #{obs} "other_joined"
      #{joined} (#{prefix} #{first}) #{fresh_inner}
      #{obs_proof}
      (and-left #{inner} (hypothesis))
      (and-left #{fresh_inner} (hypothesis))
      (and-right #{fresh_initial} (hypothesis)))|
    body = ~s|(returns (intro (with-aux #{sinv} #{seq_length_induction(sinv)}
      (with-aux #{inv} #{append_association_induction()}
        (exists-elim #{seq_ex} "prefix_result"
          (apply #{length_return(nil_term, zero)} #{seq_ih} (evaluate-known))
          (with-fact #{loop} (and-left #{len} (hypothesis))
            (with-list-length "prefix_result" #{n}
              (apply #{len} (intro (normalize-return (hypothesis))) (and-right #{loop} (hypothesis)))
              (exists-elim #{obs} "joined_result"
                #{obs_proof}
                (exists-elim #{inner} "associated"
                  #{align}
                  (with-fact #{initial} (and-left #{inner} (hypothesis))
                    (with-fact #{left} (and-left #{right} (hypothesis))
                      (with-fact #{right} (and-right #{left} (hypothesis)) (evaluate)))))))))))))|
    proof = ~s|(cases-integer "n" (cases-integer-bound "n" "1" (vacuous) #{body}) (vacuous))|
    law = %{name: {:assoc_value, [Lynx.var(:n), Lynx.var(:v), Lynx.var(:tail)]},
      requires: :suffix_requires, ensures: :assoc_value, proof: proof}
    check = fn candidate, name ->
      Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, name))
    end
    reports = check.(law, "worker-append-association")
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong = %{law | name: {:assoc_wrong, [Lynx.var(:n), Lynx.var(:v), Lynx.var(:tail)]},
      ensures: :assoc_wrong}
    assert Enum.any?(check.(wrong, "worker-append-wrong"), &(&1.status == :error))
    captured = %{law | proof: String.replace(proof, ~s|"joined_result"|, ~s|"prefix_result"|)}
    assert Enum.any?(check.(captured, "worker-append-captured"), &(&1.status == :error))
    bad_tail = %{law | proof: String.replace(proof,
      ~s|(ev-add (ev-var "m") (ev-int "-1"))|,
      ~s|(ev-add (ev-var "m") (ev-int "1"))|)}
    assert Enum.any?(check.(bad_tail, "worker-append-wrong-shift"), &(&1.status == :error))
    wrong_intrinsic = %{law | proof: String.replace(proof,
      ~s|(exists-intrinsic-equal "Erlang.erlang" "++"|,
      ~s|(exists-intrinsic-equal "Erlang.lists" "nth"|)}
    assert Enum.any?(check.(wrong_intrinsic, "worker-append-wrong-intrinsic"), &(&1.status == :error))
    wrong_args = %{law | proof: String.replace(proof, ~s|#{joined} (#{prefix} #{first})|,
      ~s|#{joined} (#{prefix} #{tail})|)}
    assert Enum.any?(check.(wrong_args, "worker-append-wrong-arguments"), &(&1.status == :error))
    witness_capture = %{law | proof: String.replace(proof,
      ~s|"other_joined"\n      #{joined}|, ~s|"prefix_result"\n      #{joined}|)}
    assert Enum.any?(check.(witness_capture, "worker-append-witness-capture"), &(&1.status == :error))
  end

  @tag :tmp_dir
  test "unbounded sequence prefix carries the exact following nth value", context do
    {module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    {:module, ^module} = :code.load_binary(module, ~c"sequence_content_probe", beam)
    refute apply(module, :suffix_wrong, [2, :actual, []])
    n = ~s|(ev-var "n")|
    v = ~s|(ev-var "v")|
    tail = ~s|(ev-var "tail")|
    zero = ~s|(ev-int "0")|
    nil_term = "(ev-nil)"
    prefix = ~s|(ev-var "prefix_result")|
    result = ~s|(ev-var "appended_result")|
    sinv = seq_length_invariant()
    seq_ex = seq_length_exists(n, nil_term, zero)
    seq_ih = ~s|(forall-elim-many #{sinv} (#{n} #{nil_term} #{zero}) (hypothesis))|
    loop = seq_loop_returns(n, n, nil_term, prefix)
    len = length_return(prefix, ~s|(ev-add #{n} #{zero})|)
    suffix_inv = suffix_invariant()
    obs = suffix_observation(prefix, v, tail, n)
    obs_ih = ~s|(forall-elim-many #{suffix_inv} (#{prefix} #{v} #{tail} #{n}) (hypothesis))|
    append = ~s|(returns "Erlang.erlang" "++" (#{prefix} (ev-cons #{v} #{tail})) #{result})|
    nth = ~s|(returns "Erlang.lists" "nth" ((ev-add #{n} (ev-int "1")) #{result}) #{v})|
    nth_worker = ~s|(returns "Erlang.lists" "nth_1" ((ev-add #{n} (ev-int "1")) #{result}) #{v})|
    nth_pair = ~s|(and #{nth} #{nth_worker})|
    body = ~s|(returns (intro (with-aux #{sinv} #{seq_length_induction(sinv)}
      (with-aux #{suffix_inv} #{suffix_induction()}
        (exists-elim #{seq_ex} "prefix_result"
          (apply #{length_return(nil_term, zero)} #{seq_ih} (evaluate-known))
          (with-fact #{loop} (and-left #{len} (hypothesis))
            (with-list-length "prefix_result" #{n}
              (apply #{len} (intro (normalize-return (hypothesis))) (and-right #{loop} (hypothesis)))
              (exists-elim #{obs} "appended_result"
                (apply #{length_return(prefix, n)} #{obs_ih} (evaluate-known))
                (with-fact #{append} (and-left #{nth_pair} (hypothesis))
                  (with-fact #{nth} (and-left #{nth_worker} (and-right #{append} (hypothesis)))
                    (evaluate)))))))))))|
    proof = ~s|(cases-integer "n" (cases-integer-bound "n" "1" (vacuous) #{body}) (vacuous))|
    law = %{name: {:suffix_value, [Lynx.var(:n), Lynx.var(:v), Lynx.var(:tail)]},
      requires: :suffix_requires, ensures: :suffix_value, proof: proof}
    check = fn candidate, name ->
      Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, name))
    end
    reports = check.(law, "suffix-value")
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong = %{law | name: {:suffix_wrong, [Lynx.var(:n), Lynx.var(:v), Lynx.var(:tail)]},
      ensures: :suffix_wrong}
    assert Enum.any?(check.(wrong, "suffix-wrong"), &(&1.status == :error))
    shifted = %{law | proof: String.replace(proof, ~s|(ev-add (ev-var "n") (ev-int "-1"))|,
      ~s|(ev-add (ev-var "n") (ev-int "1"))|)}
    assert Enum.any?(check.(shifted, "suffix-wrong-shift"), &(&1.status == :error))
    captured = %{law | proof: String.replace(proof, ~s|(forall-intro "v"|,
      ~s|(forall-intro "h"|)}
    assert Enum.any?(check.(captured, "suffix-captured"), &(&1.status == :error))
    fake_cons = %{law | proof: String.replace(proof,
      ~s|(length-cons-below-one (ev-var "h") (ev-var "t") (ev-var "n")|,
      ~s|(length-cons-below-one (ev-var "h") (ev-var "t") (ev-int "2")|)}
    assert Enum.any?(check.(fake_cons, "suffix-fake-cons"), &(&1.status == :error))
  end

  @tag :tmp_dir
  test "unbounded symbolic index has a checked OTP nth witness", context do
    {module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    {:module, ^module} = :code.load_binary(module, ~c"sequence_content_probe", beam)
    i = ~s|(ev-var "i")|
    spare = ~s|(ev-var "spare")|
    n = ~s|(ev-add (ev-add #{i} #{spare}) (ev-int "1"))|
    zero = ~s|(ev-int "0")|
    nil_term = "(ev-nil)"
    final = ~s|(ev-var "final_result")|
    found = ~s|(ev-var "found")|
    seq_inv = seq_length_invariant()
    seq_ex = seq_length_exists(n, nil_term, zero)
    seq_ih = ~s|(forall-elim-many #{seq_inv} (#{n} #{nil_term} #{zero}) (hypothesis))|
    loop = seq_loop_returns(n, n, nil_term, final)
    len = length_return(final, ~s|(ev-add #{n} #{zero})|)
    nth_inv = nth_structural_invariant()
    nth_ex = nth_exists(final, ~s|(ev-add #{i} (ev-int "1"))|)
    nth_ih = ~s|(forall-elim-many #{nth_inv} (#{final} #{i} #{spare}) (hypothesis))|
    nth_ret = ~s|(returns "Erlang.lists" "nth" ((ev-add #{i} (ev-int "1")) #{final}) #{found})|
    nth_worker = ~s|(returns "Erlang.lists" "nth_1" ((ev-add #{i} (ev-int "1")) #{final}) #{found})|
    body = ~s|(returns (intro (with-aux #{seq_inv} #{seq_length_induction(seq_inv)}
      (with-aux #{nth_inv} #{nth_structural_proof()}
        (exists-elim #{seq_ex} "final_result"
          (apply #{length_return(nil_term, zero)} #{seq_ih} (evaluate-known))
          (with-fact #{loop} (and-left #{len} (hypothesis))
            (with-list-length "final_result" #{n}
              (apply #{len} (intro (normalize-return (hypothesis))) (and-right #{loop} (hypothesis)))
              (exists-elim #{nth_ex} "found"
                (apply #{length_return(final, n)} #{nth_ih} (normalize-return (evaluate-known)))
                (with-fact #{nth_ret} (and-left #{nth_worker} (hypothesis)) (evaluate))))))))))|
    proof = ~s|(cases-integer "i" (cases-integer-bound "i" "0" (vacuous)
      (cases-integer "spare" (cases-integer-bound "spare" "0" (vacuous) #{body}) (vacuous)))
      (vacuous))|
    law = %{name: {:nth_witness, [Lynx.var(:i), Lynx.var(:spare)]},
      requires: :nth_witness_requires, ensures: :nth_witness, proof: proof}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "nth-witness"))
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    wrong = %{law | name: {:nth_witness_wrong, [Lynx.var(:i), Lynx.var(:spare)]},
      ensures: :nth_witness_wrong}
    wrong_reports = Lynx.verify(beam, [wrong], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "nth-witness-wrong"))
    assert Enum.any?(wrong_reports, &(&1.status == :error))

    different = %{law | name: {:nth_witness_different, [Lynx.var(:i), Lynx.var(:spare)]},
      ensures: :nth_witness_different}
    refute apply(module, :nth_witness_different, [0, 1])
    different_reports = Lynx.verify(beam, [different], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "nth-witness-different"))
    assert Enum.any?(different_reports, &(&1.status == :error))

    captured = %{law | proof: String.replace(proof, ~s|(forall-nonnegative-integer-intro "index"|,
      ~s|(forall-nonnegative-integer-intro "head"|)}
    captured_reports = Lynx.verify(beam, [captured], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "nth-witness-capture"))
    assert Enum.any?(captured_reports, &(&1.status == :error))

    wrong_shift = %{law | proof: String.replace(proof,
      ~s|(ev-add (ev-var "index") (ev-int "-1"))|,
      ~s|(ev-add (ev-var "index") (ev-int "1"))|)}
    wrong_shift_reports = Lynx.verify(beam, [wrong_shift], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "nth-witness-wrong-shift"))
    assert Enum.any?(wrong_shift_reports, &(&1.status == :error))

    fake_empty = %{law | proof: String.replace(proof,
      ~s|(length-empty-contradiction (ev-add (ev-add (ev-var "index") (ev-var "extra")) (ev-int "1"))|,
      ~s|(length-empty-contradiction (ev-int "0")|)}
    fake_empty_reports = Lynx.verify(beam, [fake_empty], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "nth-witness-fake-empty"))
    assert Enum.any?(fake_empty_reports, &(&1.status == :error))
  end

  @tag :tmp_dir
  test "symbolic relation split checks OTP nth over a nonunit sequence", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    branch = ~s|(cases-integer-bound "i" "2"
      (normalize-return (evaluate)) (normalize-return (evaluate)))|
    proof = ~s|(cases-integer "i" (cases-integer-bound "i" "1" (vacuous)
      (cases-integer-bound "i" "3"
        (cases-integer "step" (cases-integer-bound "step" "2" (vacuous)
          (returns (intro (cases-integer-relation "i" "step" #{branch} #{branch}))))
          (vacuous))
        (vacuous))) (vacuous))|
    law = %{name: {:relation_nth, [Lynx.var(:i), Lynx.var(:step)]},
      requires: :relation_nth_requires, ensures: :relation_nth, proof: proof}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "relation-nth"))
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong = %{law | name: {:relation_nth_wrong, [Lynx.var(:i), Lynx.var(:step)]},
      ensures: :relation_nth_wrong}
    wrong_reports = Lynx.verify(beam, [wrong], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "relation-nth-wrong"))
    assert Enum.any?(wrong_reports, &(&1.status == :error))
  end

  @tag :tmp_dir
  test "scoped integer ordering is preserved by decrement and rejects false branches", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    proof = ~s|(cases-integer "a" (cases-integer "b"
      (returns (intro (cases-integer-relation "a" "b" (evaluate) (evaluate))))
      (vacuous)) (vacuous))|
    law = %{name: {:relation_decrement, [Lynx.var(:a), Lynx.var(:b)]},
      requires: :relation_requires, ensures: :relation_decrement, proof: proof}
    check = fn candidate, label ->
      Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, label))
    end
    reports = check.(law, "relation")
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    wrong = %{law | name: {:relation_wrong, [Lynx.var(:a), Lynx.var(:b)]}, ensures: :relation_wrong}
    assert Enum.any?(check.(wrong, "relation-wrong"), &(&1.status == :error))
    unequal_offsets = %{law | name: {:relation_wrong_offset, [Lynx.var(:a), Lynx.var(:b)]},
      ensures: :relation_wrong_offset}
    assert Enum.any?(check.(unequal_offsets, "relation-wrong-offset"), &(&1.status == :error))
    untyped = %{law | proof: ~s|(cases-integer "a"
      (returns (intro (cases-integer-relation "a" "b" (evaluate) (evaluate)))) (vacuous))|}
    assert Enum.any?(check.(untyped, "relation-untyped"), &(&1.status == :error))
    unbound = %{law | proof: String.replace(proof, ~s|"a" "b" (evaluate)|,
      ~s|"a" "fresh" (evaluate)|)}
    assert Enum.any?(check.(unbound, "relation-unbound"), &(&1.status == :error))

    fact = ~s|(returns "Erlang.shen_otp_sequence_content_probe" "relation_decrement"
      ((ev-int "1") (ev-int "2")) (ev-var "y"))|
    fresh_branch = ~s|(exists-elim (exists "y" (implies #{fact} #{fact}))
      "fresh" (exists-intro (ev-int "1") (intro (hypothesis))) (evaluate))|
    fresh = %{law | proof: String.replace(proof, ~s|"a" "b" (evaluate)|,
      ~s|"a" "b" #{fresh_branch}|)}
    fresh_reports = check.(fresh, "relation-fresh")
    assert fresh_reports != [] and Enum.all?(fresh_reports, &(&1.status == :ok)),
           inspect(fresh_reports, pretty: true)
    captured = %{fresh | proof: String.replace(fresh.proof, ~s|"fresh" (exists-intro|,
      ~s|"a" (exists-intro|)}
    assert Enum.any?(check.(captured, "relation-captured"), &(&1.status == :error))
  end

  @tag :tmp_dir
  test "symbolic opposite-side endpoint exactly one step away is empty", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    body = "(returns (intro (evaluate)))"
    positive_proof = ~s|(cases-integer "first" (cases-integer "step"
      (cases-integer-bound "step" "1" (vacuous) #{body}) (vacuous)) (vacuous))|
    negative_proof = ~s|(cases-integer "first" (cases-integer "step"
      (cases-integer-bound "step" "0" #{body} (vacuous)) (vacuous)) (vacuous))|
    law = %{name: {:opposite_empty, [Lynx.var(:first), Lynx.var(:step)]},
      requires: :empty_positive_requires, ensures: :opposite_empty, proof: positive_proof}
    negative = %{law | requires: :empty_negative_requires, proof: negative_proof}

    for {label, candidate} <- [{"empty-positive", law}, {"empty-negative", negative}] do
      reports = Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, label))
      assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

      mutation = %{candidate | name: {:opposite_wrong, [Lynx.var(:first), Lynx.var(:step)]},
        ensures: :opposite_wrong}
      wrong = Lynx.verify(beam, [mutation], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, label <> "-wrong"))
      assert Enum.any?(wrong, &(&1.status == :error))
    end
  end

  @tag :tmp_dir
  test "symbolic quotient length for arbitrary start and offset", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    first = ~s|(ev-var "first")|
    delta = ~s|(ev-var "delta")|
    s = ~s|(ev-var "step")|
    count = ~s|(ev-div (ev-add #{delta} #{s}) #{s})|
    x = ~s|(ev-add (ev-mul #{s} (ev-add #{count} (ev-int "-1"))) #{first})|
    nil_term = "(ev-nil)"
    zero = ~s|(ev-int "0")|
    exists = generic_exists(count, x, s, nil_term, zero)
    invariant = generic_invariant()
    initial = ~s|(forall-elim-many #{invariant} (#{count} #{x} #{s} #{nil_term} #{zero}) (hypothesis))|
    loop = generic_loop(count, x, s, nil_term, ~s|(ev-var "final_result")|)
    len = length_return(~s|(ev-var "final_result")|, ~s|(ev-add #{count} #{zero})|)
    body = ~s|(returns (intro (with-aux #{invariant} #{generic_step_proof()}
      (exists-elim #{exists} "final_result"
        (apply #{length_return(nil_term, zero)} #{initial} (evaluate-known))
        (with-fact #{loop} (and-left #{len} (hypothesis))
          (with-list-length "final_result" #{count}
            (apply #{len} (intro (normalize-return (hypothesis))) (and-right #{loop} (hypothesis)))
            (evaluate)))))))|
    proof = ~s|(cases-integer "first"
      (cases-integer "delta" (cases-integer-bound "delta" "0" (vacuous)
        (cases-integer "step" (cases-integer-bound "step" "1" (vacuous) #{body}) (vacuous)))
        (vacuous)) (vacuous))|
    law = %{name: {:offset_length, [Lynx.var(:first), Lynx.var(:delta), Lynx.var(:step)]},
      requires: :offset_requires, ensures: :offset_length, proof: proof}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "offset-length"))
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    negative_proof = ~s|(cases-integer "first"
      (cases-integer "delta" (cases-integer-bound "delta" "1"
        (cases-integer "step" (cases-integer-bound "step" "0" #{body} (vacuous)) (vacuous))
        (vacuous)) (vacuous)) (vacuous))|
    negative = %{law | requires: :offset_negative_requires, proof: negative_proof}
    negative_reports = Lynx.verify(beam, [negative], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "offset-negative-length"))
    assert negative_reports != [] and Enum.all?(negative_reports, &(&1.status == :ok)),
           inspect(negative_reports, pretty: true)

    for {label, candidate} <- [
          {"offset-wrong", %{law | name: {:offset_wrong, [Lynx.var(:first), Lynx.var(:delta), Lynx.var(:step)]}, ensures: :offset_wrong}},
          {"offset-negative-wrong", %{negative | name: {:offset_wrong, [Lynx.var(:first), Lynx.var(:delta), Lynx.var(:step)]}, ensures: :offset_wrong}}
        ] do
      wrong_reports = Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, label))
      assert Enum.any?(wrong_reports, &(&1.status == :error))
    end

    for {label, invalid_count} <- [
          {"offset-zero-divisor", ~s|(ev-div (ev-add #{delta} #{s}) (ev-int "0"))|},
          {"offset-reversed-divisor", ~s|(ev-div #{s} (ev-add #{delta} #{s}))|},
          {"offset-noninteger-divisor", ~s|(ev-div (ev-add #{delta} #{s}) (ev-atom "bad"))|}
        ] do
      candidate = %{law | proof: String.replace(proof, count, invalid_count)}
      invalid_reports = Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, label))
      assert Enum.any?(invalid_reports, &(&1.status == :error))
    end
  end

  @tag :tmp_dir
  test "unbounded nonunit sequence length through the OTP worker", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    n = ~s|(ev-var "n")|
    s = ~s|(ev-var "step")|
    nil_term = "(ev-nil)"
    x = ~s|(ev-mul #{s} #{n})|
    zero = ~s|(ev-int "0")|
    exists = generic_exists(n, x, s, nil_term, zero)
    invariant = generic_invariant()
    initial = ~s|(forall-elim-many #{invariant} (#{n} #{x} #{s} #{nil_term} #{zero}) (hypothesis))|
    loop = generic_loop(n, x, s, nil_term, ~s|(ev-var "final_result")|)
    len = length_return(~s|(ev-var "final_result")|, ~s|(ev-add #{n} #{zero})|)
    body = ~s|(returns (intro
          (with-aux #{invariant} #{generic_step_proof()}
              (exists-elim #{exists} "final_result"
                (apply #{length_return(nil_term, zero)} #{initial} (evaluate-known))
                (with-fact #{loop} (and-left #{len} (hypothesis))
                  (with-list-length "final_result" #{n}
                    (apply #{len} (intro (normalize-return (hypothesis))) (and-right #{loop} (hypothesis)))
                    (evaluate)))))))|
    proof = ~s|(cases-integer "n" (cases-integer-bound "n" "1" (vacuous)
      (cases-integer "step" (cases-integer-bound "step" "2" (vacuous) #{body})
        (vacuous))) (vacuous))|
    law = %{name: {:sequence_nonunit_length, [Lynx.var(:n), Lynx.var(:step)]},
      requires: :sequence_nonunit_length_requires, ensures: :sequence_nonunit_length, proof: proof}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-nonunit"))
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    negative_proof = ~s|(cases-integer "n" (cases-integer-bound "n" "1" (vacuous)
      (cases-integer "step" (cases-integer-bound "step" "-1" #{body} (vacuous))
        (vacuous))) (vacuous))|
    negative = %{law | requires: :sequence_negative_length_requires, proof: negative_proof}
    negative_reports = Lynx.verify(beam, [negative], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-negative"))
    assert negative_reports != [] and Enum.all?(negative_reports, &(&1.status == :ok)),
           inspect(negative_reports, pretty: true)

    wrong = %{law | name: {:sequence_nonunit_wrong, [Lynx.var(:n), Lynx.var(:step)]},
      ensures: :sequence_nonunit_wrong}
    wrong_reports = Lynx.verify(beam, [wrong], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-wrong"))
    assert Enum.any?(wrong_reports, &(&1.status == :error))
    negative_wrong = %{wrong | requires: :sequence_negative_length_requires, proof: negative_proof}
    negative_wrong_reports = Lynx.verify(beam, [negative_wrong], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-negative-wrong"))
    assert Enum.any?(negative_wrong_reports, &(&1.status == :error))

    # Symbolic products are opaque and order-sensitive, not a commutative equality oracle.
    reversed = %{law | proof: String.replace(proof, x, ~s|(ev-mul #{n} #{s})|)}
    reversed_reports = Lynx.verify(beam, [reversed], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-reversed"))
    assert Enum.any?(reversed_reports, &(&1.status == :error))

    invalid = %{law | proof: String.replace(proof, x, ~s|(ev-mul (ev-atom "bad") #{n})|)}
    invalid_reports = Lynx.verify(beam, [invalid], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-invalid"))
    assert Enum.any?(invalid_reports, &(&1.status == :error))

    invalid_neg = %{law | proof: String.replace(proof, ~s|(ev-neg (ev-var "s"))|,
      ~s|(ev-neg (ev-atom "bad"))|)}
    invalid_neg_reports = Lynx.verify(beam, [invalid_neg], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-invalid-negation"))
    assert Enum.any?(invalid_neg_reports, &(&1.status == :error))

    unbound = %{law | proof: String.replace(proof, x, ~s|(ev-mul (ev-var "missing") #{n})|)}
    unbound_reports = Lynx.verify(beam, [unbound], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-unbound"))
    assert Enum.any?(unbound_reports, &(&1.status == :error))

    captured = %{law | proof: String.replace(proof, ~s|(forall-integer "stride"|,
      ~s|(forall-integer "n"|)}
    captured_reports = Lynx.verify(beam, [captured], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-capture"))
    assert Enum.any?(captured_reports, &(&1.status == :error))

    bignum = %{name: {:sequence_big_integer, []}, ensures: :sequence_big_integer,
      proof: "(returns (evaluate))"}
    big_reports = Lynx.verify(beam, [bignum], backend: :shen, cache: false,
      debug_dir: Path.join(context.tmp_dir, "unbounded-bignum"))
    assert big_reports != [] and Enum.all?(big_reports, &(&1.status == :ok))
  end

  @tag :tmp_dir
  test "symbolic nonunit step reaches the OTP worker with two elements", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    proof = ~s|(cases-integer "step" (cases-integer-bound "step" "2"
      (vacuous) (returns (intro (evaluate)))) (vacuous))|
    law = %{name: {:sequence_two_steps, [Lynx.var(:step)]},
      requires: :sequence_nonunit_requires, ensures: :sequence_two_steps, proof: proof}
    check = fn law, dir ->
      Lynx.verify(beam, [law], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, dir))
    end
    reports = check.(law, "sequence-two-steps")
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    mutation = %{law | name: {:sequence_two_steps_wrong, [Lynx.var(:step)]},
      ensures: :sequence_two_steps_wrong}
    assert Enum.any?(check.(mutation, "sequence-two-steps-wrong"), &(&1.status == :error))

    negative = %{law | requires: :sequence_negative_nonunit_requires,
      proof: ~s|(cases-integer "step" (cases-integer-bound "step" "-1"
        (returns (intro (evaluate))) (vacuous)) (vacuous))|}
    negative_reports = check.(negative, "sequence-two-steps-negative")
    assert negative_reports != [] and Enum.all?(negative_reports, &(&1.status == :ok)),
           inspect(negative_reports, pretty: true)

    negative_mutation = %{negative | name: {:sequence_two_steps_wrong, [Lynx.var(:step)]},
      ensures: :sequence_two_steps_wrong}
    assert Enum.any?(check.(negative_mutation, "sequence-two-steps-negative-wrong"),
             &(&1.status == :error))

    zero_included = %{law | requires: :sequence_integer_requires,
      proof: ~s|(cases-integer "step" (returns (intro (evaluate))) (vacuous))|}
    assert Enum.any?(check.(zero_included, "sequence-two-steps-zero"), &(&1.status == :error))
  end

  @tag :tmp_dir
  test "symbolic exact step quotient cancels only a nonzero step", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    proof = ~s|(cases-integer "n" (cases-integer "step"
      (cases-integer-bound "step" "1" (vacuous) (normalize)) (vacuous)) (vacuous))|

    law = %{
      name: {:sequence_step_quotient, [Lynx.var(:n), Lynx.var(:step)]},
      requires: :sequence_step_requires,
      ensures: :sequence_step_quotient,
      proof: proof
    }

    check = fn candidate, name ->
      Lynx.verify(beam, [candidate], backend: :shen, cache: false,
        debug_dir: Path.join(context.tmp_dir, name))
    end

    reports = check.(law, "step-quotient")
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    reversed = %{law | name: {:sequence_step_quotient_reversed, [Lynx.var(:n), Lynx.var(:step)]},
      ensures: :sequence_step_quotient_reversed}
    reversed_reports = check.(reversed, "step-quotient-reversed")
    assert reversed_reports != [] and Enum.all?(reversed_reports, &(&1.status == :ok)),
           inspect(reversed_reports, pretty: true)

    mutation = %{law | name: {:sequence_step_wrong, [Lynx.var(:n), Lynx.var(:step)]},
      ensures: :sequence_step_wrong}
    assert Enum.any?(check.(mutation, "step-quotient-wrong"), &(&1.status == :error))

    unchecked = %{law | requires: :sequence_step_integer_requires,
      proof: ~s|(cases-integer "n" (cases-integer "step" (normalize) (vacuous)) (vacuous))|}
    assert Enum.any?(check.(unchecked, "step-quotient-zero"), &(&1.status == :error))

    negative = %{law | requires: :sequence_negative_step_requires,
      proof: ~s|(cases-integer "n" (cases-integer "step"
        (cases-integer-bound "step" "0" (normalize) (vacuous)) (vacuous)) (vacuous))|}
    negative_reports = check.(negative, "step-quotient-negative")
    assert negative_reports != [] and Enum.all?(negative_reports, &(&1.status == :ok)),
           inspect(negative_reports, pretty: true)
  end

  @tag :tmp_dir
  test "indexed sequence contract covers signed steps and rejects a false element", context do
    {module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)
    {:module, ^module} = :code.load_binary(module, ~c"sequence_content_probe", beam)

    for name <- ~w(contract_ascending_index contract_descending_index
                   contract_empty contract_zero_step contract_outside)a do
      assert apply(module, name, []), "native OTP #{name} did not return true"

      reports =
        Lynx.verify(beam, [%{name: {name, []}, ensures: name, proof: "(returns (evaluate))"}],
          backend: :shen,
          cache: false,
          debug_dir: Path.join(context.tmp_dir, Atom.to_string(name))
        )

      assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
             "#{name}: #{inspect(reports, pretty: true)}"
    end

    refute apply(module, :contract_wrong_index, [])

    reports =
      Lynx.verify(beam, [
        %{name: {:contract_wrong_index, []}, ensures: :contract_wrong_index,
          proof: "(returns (evaluate))"}
      ],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "contract-wrong-index")
      )

    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end

  @tag :tmp_dir
  test "strong induction proves the first element for symbolic OTP sequence length", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)

    law = %{
      name: {:sequence_first, [Lynx.var(:n)]},
      requires: :sequence_requires,
      ensures: :sequence_first,
      proof: sequence_first_certificate()
    }

    reports =
      Lynx.verify(beam, [law],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "symbolic-sequence-first")
      )

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    wrong_law = %{
      law
      | name: {:sequence_first_wrong, [Lynx.var(:n)]},
        ensures: :sequence_first_wrong
    }

    wrong_reports =
      Lynx.verify(beam, [wrong_law],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "symbolic-sequence-first-wrong")
      )

    assert Enum.any?(wrong_reports, &(&1.status == :error)), inspect(wrong_reports, pretty: true)
  end

  @tag :tmp_dir
  test "first-element invariant does not prove sequence length", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)

    law = %{
      name: {:sequence_length_and_first, [Lynx.var(:n)]},
      requires: :sequence_requires,
      ensures: :sequence_length_and_first,
      proof: sequence_first_certificate()
    }

    reports =
      Lynx.verify(beam, [law],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "sequence-length-probe")
      )

    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    # The invariant's nth fact alone cannot imply the missing length fact.
    assert hd([1]) == 1 and length([1]) != 2
  end

  defp seq_loop_returns(n, x, tail, result) do
    ~s|(returns "Erlang.lists" "seq_loop" (#{n} #{x} (ev-int "1") #{tail}) #{result})|
  end

  @tag :tmp_dir
  test "accumulator length proves symbolic sequence length", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)

    law = %{
      name: {:sequence_length, [Lynx.var(:n)]},
      requires: :sequence_requires,
      ensures: :sequence_length,
      proof: seq_length_certificate()
    }

    reports =
      Lynx.verify(beam, [law],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "sequence-length")
      )

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  defp length_return(value, size),
    do: ~s|(returns "Erlang.erlang" "length" (#{value}) #{size})|

  defp append_return(left, right, result),
    do: ~s|(returns "Erlang.erlang" "++" (#{left} #{right}) #{result})|

  defp shifted_nth_result(prefix, tail, index, value, size) do
    result = ~s|(ev-var "shift_result")|
    position = ~s|(ev-add (ev-add #{size} #{index}) (ev-int "1"))|
    ~s|(exists "shift_result" (and #{append_return(prefix, tail, result)}
      (and (returns "Erlang.lists" "nth" (#{position} #{result}) #{value})
           (returns "Erlang.lists" "nth_1" (#{position} #{result}) #{value}))))|
  end

  defp shifted_nth_invariant do
    p = ~s|(ev-var "shift_prefix")|
    tail = ~s|(ev-var "shift_tail")|
    index = ~s|(ev-var "shift_index")|
    value = ~s|(ev-var "shift_value")|
    size = ~s|(ev-var "shift_size")|
    one_based = ~s|(ev-add #{index} (ev-int "1"))|
    nth = ~s|(returns "Erlang.lists" "nth" (#{one_based} #{tail}) #{value})|
    nth1 = ~s|(returns "Erlang.lists" "nth_1" (#{one_based} #{tail}) #{value})|
    ~s|(forall "shift_prefix" (forall "shift_tail" (forall "shift_value"
      (forall-nonnegative-integer "shift_index" (forall-nonnegative-integer "shift_size"
        (implies #{length_return(p, size)} (implies #{nth} (implies #{nth1}
          #{shifted_nth_result(p, tail, index, value, size)}))))))))|
  end

  defp shifted_nth_induction do
    h = ~s|(ev-var "shift_h")|
    t = ~s|(ev-var "shift_t")|
    tail = ~s|(ev-var "shift_r")|
    value = ~s|(ev-var "shift_v")|
    index = ~s|(ev-var "shift_j")|
    size = ~s|(ev-var "shift_n")|
    prev = ~s|(ev-add #{size} (ev-int "-1"))|
    result = ~s|(ev-var "shift_found")|
    one = ~s|(ev-int "1")|
    suffix_pos = ~s|(ev-add #{index} #{one})|
    suffix_nth = ~s|(returns "Erlang.lists" "nth" (#{suffix_pos} #{tail}) #{value})|
    suffix_worker = ~s|(returns "Erlang.lists" "nth_1" (#{suffix_pos} #{tail}) #{value})|
    rec_pos = ~s|(ev-add (ev-add #{prev} #{index}) #{one})|
    rec_append = append_return(t, tail, result)
    rec_nth = ~s|(returns "Erlang.lists" "nth" (#{rec_pos} #{result}) #{value})|
    rec_worker = ~s|(returns "Erlang.lists" "nth_1" (#{rec_pos} #{result}) #{value})|
    rec_pair = ~s|(and #{rec_nth} #{rec_worker})|
    rec = shifted_nth_result(t, tail, index, value, prev)
    ih_body = ~s|(forall "shift_tail" (forall "shift_value"
      (forall-nonnegative-integer "shift_index" (forall-nonnegative-integer "shift_size"
        (implies #{length_return(t, ~s|(ev-var "shift_size")|)}
          (implies (returns "Erlang.lists" "nth" ((ev-add (ev-var "shift_index") #{one}) (ev-var "shift_tail")) (ev-var "shift_value"))
            (implies (returns "Erlang.lists" "nth_1" ((ev-add (ev-var "shift_index") #{one}) (ev-var "shift_tail")) (ev-var "shift_value"))
              #{shifted_nth_result(t, ~s|(ev-var "shift_tail")|, ~s|(ev-var "shift_index")|, ~s|(ev-var "shift_value")|, ~s|(ev-var "shift_size")|)})))))))|
    ih = ~s|(forall-elim-many #{ih_body} (#{tail} #{value} #{index} #{prev}) (hypothesis))|
    rec_proof = ~s|(apply #{suffix_worker}
      (apply #{suffix_nth}
        (apply #{length_return(t, prev)} #{ih}
          (length-cons-tail #{h} (normalize-return (hypothesis))))
        (hypothesis)) (hypothesis))|
    cons = ~s|(exists-elim #{rec} "shift_found" #{rec_proof}
      (with-fact #{rec_append} (and-left #{rec_pair} (hypothesis))
        (with-fact #{rec_worker} (and-right #{rec_nth} (and-right #{rec_append} (hypothesis)))
          (exists-intro (ev-cons #{h} #{result}) (and-intro
            (normalize-return (evaluate-known))
            (and-intro (normalize-return (evaluate-known)) (normalize-return (evaluate-known))))))))|
    nil_case = ~s|(exists-intro #{tail} (and-intro (normalize-return (evaluate-known))
      (and-intro (normalize-return (hypothesis)) (normalize-return (hypothesis)))))|
    intro = fn body ->
      ~s|(forall-intro "shift_r" (forall-intro "shift_v"
        (forall-nonnegative-integer-intro "shift_j" (forall-nonnegative-integer-intro "shift_n"
          (intro (intro (intro #{body})))))))|
    end
    nil_proof = intro.(~s|(cases-integer-bound "shift_n" "1" #{nil_case}
      (length-empty-contradiction #{size} (hypothesis)))|)
    cons_proof = intro.(~s|(cases-integer-bound "shift_n" "1"
      (length-cons-below-one #{h} #{t} #{size} (hypothesis)) #{cons})|)
    other = intro.(~s|(length-nonlist-contradiction "shift_prefix" #{size} (hypothesis))|)
    ~s|(induct-list "shift_h" "shift_t" #{nil_proof} #{cons_proof} #{other})|
  end

  defp worker_peel_observation(n, x, step, tail) do
    result = ~s|(ev-var "peel_result")|
    next = ~s|(ev-add #{x} (ev-neg #{step}))|
    ~s|(exists "peel_result" (and
      #{generic_loop(~s|(ev-add #{n} (ev-int "1"))|, x, step, tail, result)}
      #{generic_loop(n, next, step, ~s|(ev-cons #{x} #{tail})|, result)}))|
  end

  defp worker_peel_invariant do
    ~s|(forall-nonnegative-integer "peel_count"
      (forall-integer "peel_last" (forall-integer "peel_step" (forall "peel_tail"
        #{worker_peel_observation(~s|(ev-var "peel_count")|, ~s|(ev-var "peel_last")|, ~s|(ev-var "peel_step")|, ~s|(ev-var "peel_tail")|)}))))|
  end

  defp worker_peel_base(count) do
    x = ~s|(ev-var "peel_x")|
    step = ~s|(ev-var "peel_stride")|
    tail = ~s|(ev-var "peel_acc")|
    {result, _} =
      Enum.reduce(0..count//1, {tail, x}, fn _, {list, current} ->
        {~s|(ev-cons #{current} #{list})|, ~s|(ev-add #{current} (ev-neg #{step}))|}
      end)
    ~s|(exists-intro #{result} (and-intro
      (normalize-return (evaluate-known)) (normalize-return (evaluate-known))))|
  end

  defp worker_peel_step do
    n = ~s|(ev-var "peel_k")|
    x = ~s|(ev-var "peel_x")|
    step = ~s|(ev-var "peel_stride")|
    tail = ~s|(ev-var "peel_acc")|
    prev = ~s|(ev-add #{n} (ev-int "-4"))|
    {tail4, x4} =
      Enum.reduce(1..4, {tail, x}, fn _, {list, current} ->
        {~s|(ev-cons #{current} #{list})|, ~s|(ev-add #{current} (ev-neg #{step}))|}
      end)
    x5 = ~s|(ev-add #{x4} (ev-neg #{step}))|
    result = ~s|(ev-var "peel_found")|
    obs = worker_peel_observation(prev, x4, step, tail4)
    ih_body = ~s|(forall-integer "peel_last" (forall-integer "peel_step" (forall "peel_tail"
      #{worker_peel_observation(prev, ~s|(ev-var "peel_last")|, ~s|(ev-var "peel_step")|, ~s|(ev-var "peel_tail")|)})))|
    ih = ~s|(forall-elim-many #{ih_body} (#{x4} #{step} #{tail4})
      (forall-nonnegative-integer-elim #{worker_peel_invariant()} #{prev} (hypothesis)))|
    left = generic_loop(~s|(ev-add #{prev} (ev-int "1"))|, x4, step, tail4, result)
    right = generic_loop(prev, x5, step, ~s|(ev-cons #{x4} #{tail4})|, result)
    ~s|(exists-elim #{obs} "peel_found" #{ih}
      (with-fact #{left} (and-left #{right} (hypothesis))
        (with-fact #{right} (and-right #{left} (hypothesis))
          (exists-intro #{result} (and-intro
            (normalize-return (evaluate-known)) (normalize-return (evaluate-known)))))))|
  end

  defp worker_peel_induction do
    intro = fn body ->
      ~s|(forall-integer-intro "peel_x" (forall-integer-intro "peel_stride"
        (forall-intro "peel_acc" #{body})))|
    end
    lower = ~s|(cases-integer-bound "peel_k" "3" #{worker_peel_base(2)} #{worker_peel_base(3)})|
    upper = ~s|(cases-integer-bound "peel_k" "5" #{worker_peel_base(4)} #{worker_peel_step()})|
    step = ~s|(cases-integer-bound "peel_k" "4" #{lower} #{upper})|
    ~s|(induct-nonnegative-integer-from-two "peel_k" #{intro.(worker_peel_base(0))}
      #{intro.(worker_peel_base(1))} #{intro.(step)})|
  end

  defp worker_content_observation(spare, index, last, step, tail) do
    result = ~s|(ev-var "content_result")|
    count = ~s|(ev-add (ev-add #{index} #{spare}) (ev-int "1"))|
    position = ~s|(ev-add #{index} (ev-int "1"))|
    value = ~s|(ev-add #{last} (ev-neg (ev-mul #{spare} #{step})))|
    nth = ~s|(returns "Erlang.lists" "nth" (#{position} #{result}) #{value})|
    nth1 = ~s|(returns "Erlang.lists" "nth_1" (#{position} #{result}) #{value})|
    ~s|(exists "content_result" (and #{generic_loop(count, last, step, tail, result)}
      (and #{nth} #{nth1})))|
  end

  defp worker_content_invariant do
    ~s|(forall-nonnegative-integer "content_spare"
      (forall-nonnegative-integer "content_index"
        (forall-integer "content_last" (forall-integer "content_step" (forall "content_tail"
          #{worker_content_observation(~s|(ev-var "content_spare")|, ~s|(ev-var "content_index")|, ~s|(ev-var "content_last")|, ~s|(ev-var "content_step")|, ~s|(ev-var "content_tail")|)})))))|
  end

  defp worker_content_small(spare, index) do
    x = ~s|(ev-var "content_x")|
    step = ~s|(ev-var "content_stride")|
    tail = ~s|(ev-var "content_acc")|
    {list, _} =
      Enum.reduce(1..(spare + index + 1)//1, {tail, x}, fn _, {acc, current} ->
        {~s|(ev-cons #{current} #{acc})|, ~s|(ev-add #{current} (ev-neg #{step}))|}
      end)
    ~s|(exists-intro #{list} (and-intro (normalize-return (evaluate-known))
      (and-intro (normalize-return (evaluate-known)) (normalize-return (evaluate-known)))))|
  end

  defp worker_content_suffix(spare) do
    index = ~s|(ev-var "content_i")|
    x = ~s|(ev-var "content_x")|
    step = ~s|(ev-var "content_stride")|
    tail = ~s|(ev-var "content_acc")|
    prev = if spare == 3, do: index, else: ~s|(ev-add #{index} (ev-int "#{spare - 3}"))|
    {heads, x4} =
      Enum.reduce(1..4, {[], x}, fn _, {items, current} ->
        {[current | items], ~s|(ev-add #{current} (ev-neg #{step}))|}
      end)
    tail4 = Enum.reduce(Enum.reverse(heads), tail, fn head, rest -> ~s|(ev-cons #{head} #{rest})| end)
    prefix = ~s|(ev-var "content_prefix")|
    result = ~s|(ev-var "content_full")|
    seg_obs = segment_observation(prev, x4, step)
    seg_body = ~s|(forall-integer "segment_x" (forall-integer "segment_step"
      #{segment_observation(prev, ~s|(ev-var "segment_x")|, ~s|(ev-var "segment_step")|)}))|
    seg_ih = ~s|(forall-elim-many #{seg_body} (#{x4} #{step})
      (forall-nonnegative-integer-elim #{segment_invariant()} #{prev} (hypothesis)))|
    seg_base = generic_loop(prev, x4, step, "(ev-nil)", prefix)
    seg_len = length_return(prefix, prev)
    seg_tails = ~s|(forall "segment_tail" #{segment_tail(prev, x4, step, prefix, ~s|(ev-var "segment_tail")|)})|
    seg_result = segment_tail(prev, x4, step, prefix, tail4)
    rec_worker = generic_loop(prev, x4, step, tail4, result)
    rec_append = append_return(prefix, tail4, result)
    seg_tail_proof = ~s|(forall-elim #{seg_tails} #{tail4}
      (and-right #{seg_len} (and-right #{seg_base} (hypothesis))))|
    offset = ~s|(ev-int "#{3 - spare}")|
    value = ~s|(ev-add #{x} (ev-neg (ev-mul (ev-int "#{spare}") #{step})))|
    suffix_nth = ~s|(returns "Erlang.lists" "nth" ((ev-add #{offset} (ev-int "1")) #{tail4}) #{value})|
    suffix_nth1 = ~s|(returns "Erlang.lists" "nth_1" ((ev-add #{offset} (ev-int "1")) #{tail4}) #{value})|
    shift_obs = shifted_nth_result(prefix, tail4, offset, value, prev)
    shift_ih = ~s|(forall-elim-many #{shifted_nth_invariant()}
      (#{prefix} #{tail4} #{value} #{offset} #{prev}) (hypothesis))|
    shift_proof = ~s|(apply #{suffix_nth1} (apply #{suffix_nth}
      (apply #{seg_len} #{shift_ih} (and-left #{seg_tails} (and-right #{seg_base} (hypothesis))))
      (normalize-return (evaluate-known))) (normalize-return (evaluate-known)))|
    fresh = ~s|(ev-var "content_shifted")|
    fresh_append = append_return(prefix, tail4, fresh)
    shifted_pos = ~s|(ev-add (ev-add #{prev} #{offset}) (ev-int "1"))|
    fresh_nth = ~s|(returns "Erlang.lists" "nth" (#{shifted_pos} #{fresh}) #{value})|
    fresh_nth1 = ~s|(returns "Erlang.lists" "nth_1" (#{shifted_pos} #{fresh}) #{value})|
    fresh_pair = ~s|(and #{fresh_nth} #{fresh_nth1})|
    nth_result = ~s|(returns "Erlang.lists" "nth" (#{shifted_pos} #{result}) #{value})|
    nth1_result = ~s|(returns "Erlang.lists" "nth_1" (#{shifted_pos} #{result}) #{value})|
    pair = ~s|(and #{nth_result} #{nth1_result})|
    aligned = ~s|(exists-intrinsic-equal "Erlang.erlang" "++" #{shift_obs}
      "content_shifted" #{result} (#{prefix} #{tail4}) #{fresh_pair}
      #{shift_proof} (and-right #{rec_worker} (hypothesis))
      (and-left #{fresh_pair} (hypothesis)) (and-right #{fresh_append} (hypothesis)))|
    ~s|(exists-elim #{seg_obs} "content_prefix" #{seg_ih}
      (exists-elim #{seg_result} "content_full" #{seg_tail_proof}
        (with-fact #{rec_worker} (and-left #{rec_append} (hypothesis))
          (apply #{pair}
            (intro (exists-intro #{result} (and-intro (normalize-return (evaluate-known))
              (and-intro
                (apply #{nth_result} (intro (normalize-return (hypothesis))) (and-left #{nth1_result} (hypothesis)))
                (apply #{nth1_result} (intro (normalize-return (hypothesis))) (and-right #{nth_result} (hypothesis)))))))
            #{aligned}))))|
  end

  defp worker_content_case(spare) do
    tail = worker_content_suffix(spare)
    Enum.reduce(3..0//-1, tail, fn index, above ->
      ~s|(cases-integer-bound "content_i" "#{index + 1}" #{worker_content_small(spare, index)} #{above})|
    end)
  end

  defp worker_content_step do
    spare = ~s|(ev-var "content_k")|
    index = ~s|(ev-var "content_i")|
    x = ~s|(ev-var "content_x")|
    step = ~s|(ev-var "content_stride")|
    tail = ~s|(ev-var "content_acc")|
    prev = ~s|(ev-add #{spare} (ev-int "-4"))|
    {tail4, x4} =
      Enum.reduce(1..4, {tail, x}, fn _, {list, current} ->
        {~s|(ev-cons #{current} #{list})|, ~s|(ev-add #{current} (ev-neg #{step}))|}
      end)
    result = ~s|(ev-var "content_rec_result")|
    rec = worker_content_observation(prev, index, x4, step, tail4)
    rec_count = ~s|(ev-add (ev-add #{index} #{prev}) (ev-int "1"))|
    rec_worker = generic_loop(rec_count, x4, step, tail4, result)
    position = ~s|(ev-add #{index} (ev-int "1"))|
    value = ~s|(ev-add #{x4} (ev-neg (ev-mul #{prev} #{step})))|
    rec_nth = ~s|(returns "Erlang.lists" "nth" (#{position} #{result}) #{value})|
    rec_nth1 = ~s|(returns "Erlang.lists" "nth_1" (#{position} #{result}) #{value})|
    rec_pair = ~s|(and #{rec_nth} #{rec_nth1})|
    ih_body = ~s|(forall-nonnegative-integer "content_index"
      (forall-integer "content_last" (forall-integer "content_step" (forall "content_tail"
        #{worker_content_observation(prev, ~s|(ev-var "content_index")|, ~s|(ev-var "content_last")|, ~s|(ev-var "content_step")|, ~s|(ev-var "content_tail")|)}))))|
    ih = ~s|(forall-elim-many #{ih_body} (#{index} #{x4} #{step} #{tail4})
      (forall-nonnegative-integer-elim #{worker_content_invariant()} #{prev} (hypothesis)))|
    ~s|(exists-elim #{rec} "content_rec_result" #{ih}
      (with-fact #{rec_worker} (and-left #{rec_pair} (hypothesis))
        (exists-intro #{result} (and-intro (normalize-return (evaluate-known))
          (and-intro
            (apply #{rec_nth} (intro (normalize-return (hypothesis)))
              (and-left #{rec_nth1} (and-right #{rec_worker} (hypothesis))))
            (apply #{rec_nth1} (intro (normalize-return (hypothesis)))
              (and-right #{rec_nth} (and-right #{rec_worker} (hypothesis)))))))))|
  end

  defp worker_content_induction do
    intro = fn body ->
      ~s|(forall-nonnegative-integer-intro "content_i" (forall-integer-intro "content_x"
        (forall-integer-intro "content_stride" (forall-intro "content_acc" #{body}))))|
    end
    upper = ~s|(cases-integer-bound "content_k" "4" #{worker_content_case(3)} #{worker_content_step()})|
    step = ~s|(cases-integer-bound "content_k" "3" #{worker_content_case(2)} #{upper})|
    induction = ~s|(induct-nonnegative-integer-from-two "content_k" #{intro.(worker_content_case(0))}
      #{intro.(worker_content_case(1))} #{intro.(step)})|
    ~s|(with-aux #{segment_invariant()} #{segment_induction()}
      (with-aux #{shifted_nth_invariant()} #{shifted_nth_induction()} #{induction}))|
  end

  defp append_four(p, a, b, c, d, n) do
    four = ~s|(ev-cons #{a} (ev-cons #{b} (ev-cons #{c} (ev-cons #{d} (ev-nil)))))|
    result = ~s|(ev-var "joined")|
    ~s|(exists "joined" (and #{append_return(p, four, result)}
      #{length_return(result, ~s|(ev-add #{n} (ev-int "4"))|)}))|
  end

  defp append_four_invariant do
    p = ~s|(ev-var "p")|
    a = ~s|(ev-var "a")|
    b = ~s|(ev-var "b")|
    c = ~s|(ev-var "c")|
    d = ~s|(ev-var "d")|
    n = ~s|(ev-var "n")|
    ~s|(forall "p" (forall "a" (forall "b" (forall "c" (forall "d"
      (forall-nonnegative-integer "n" (implies #{length_return(p, n)}
        #{append_four(p, a, b, c, d, n)})))))))|
  end

  defp append_four_induction do
    h = ~s|(ev-var "four_head")|
    t = ~s|(ev-var "four_tail")|
    a = ~s|(ev-var "four_a")|
    b = ~s|(ev-var "four_b")|
    c = ~s|(ev-var "four_c")|
    d = ~s|(ev-var "four_d")|
    n = ~s|(ev-var "four_n")|
    prev = ~s|(ev-add #{n} (ev-int "-1"))|
    four = ~s|(ev-cons #{a} (ev-cons #{b} (ev-cons #{c} (ev-cons #{d} (ev-nil)))))|
    joined = ~s|(ev-var "four_joined")|
    rec = append_four(t, a, b, c, d, prev)
    rec_append = append_return(t, four, joined)
    rec_len = length_return(joined, ~s|(ev-add #{prev} (ev-int "4"))|)
    ih_body = ~s|(forall "a" (forall "b" (forall "c" (forall "d"
      (forall-nonnegative-integer "n" (implies #{length_return(t, ~s|(ev-var "n")|)}
        #{append_four(t, ~s|(ev-var "a")|, ~s|(ev-var "b")|, ~s|(ev-var "c")|, ~s|(ev-var "d")|, ~s|(ev-var "n")|)}))))))|
    ih = ~s|(forall-elim-many #{ih_body} (#{a} #{b} #{c} #{d} #{prev}) (hypothesis))|
    base = ~s|(exists-intro #{four} (and-intro
      (normalize-return (evaluate-known)) (normalize-return (evaluate-known))))|
    step = ~s|(exists-elim #{rec} "four_joined"
      (apply #{length_return(t, prev)} #{ih}
        (length-cons-tail #{h} (normalize-return (hypothesis))))
      (with-fact #{rec_append} (and-left #{rec_len} (hypothesis))
        (with-list-length "four_joined" (ev-add #{prev} (ev-int "4"))
          (and-right #{rec_append} (hypothesis))
          (exists-intro (ev-cons #{h} #{joined}) (and-intro
            (normalize-return (evaluate-known)) (normalize-return (evaluate-known)))))))|
    intro = fn body ->
      ~s|(forall-intro "four_a" (forall-intro "four_b" (forall-intro "four_c"
        (forall-intro "four_d" (forall-nonnegative-integer-intro "four_n" (intro #{body}))))))|
    end
    nil_case = intro.(~s|(cases-integer-bound "four_n" "1" #{base}
      (length-empty-contradiction #{n} (hypothesis)))|)
    cons_case = intro.(~s|(cases-integer-bound "four_n" "1"
      (length-cons-below-one #{h} #{t} #{n} (hypothesis)) #{step})|)
    nonlist = intro.(~s|(length-nonlist-contradiction "p" #{n} (hypothesis))|)
    ~s|(induct-list "four_head" "four_tail" #{nil_case} #{cons_case} #{nonlist})|
  end

  defp segment_tail(n, x, step, prefix, tail) do
    result = ~s|(ev-var "segment_result")|
    ~s|(exists "segment_result" (and #{generic_loop(n, x, step, tail, result)}
      #{append_return(prefix, tail, result)}))|
  end

  defp segment_observation(n, x, step) do
    prefix = ~s|(ev-var "segment_prefix")|
    tail = ~s|(ev-var "segment_tail")|
    ~s|(exists "segment_prefix" (and #{generic_loop(n, x, step, "(ev-nil)", prefix)}
      (and #{length_return(prefix, n)} (forall "segment_tail" #{segment_tail(n, x, step, prefix, tail)}))))|
  end

  defp segment_invariant do
    ~s|(forall-nonnegative-integer "segment_count"
      (forall-integer "segment_x" (forall-integer "segment_step"
        #{segment_observation(~s|(ev-var "segment_count")|, ~s|(ev-var "segment_x")|, ~s|(ev-var "segment_step")|)})))|
  end

  defp segment_base(count) do
    x = ~s|(ev-var "seg_x")|
    step = ~s|(ev-var "seg_step")|
    acc = ~s|(ev-var "seg_acc")|
    build = fn tail ->
      Enum.reduce(1..count//1, {tail, x}, fn _, {list, current} ->
        {~s|(ev-cons #{current} #{list})|, ~s|(ev-add #{current} (ev-neg #{step}))|}
      end)
      |> elem(0)
    end
    prefix = build.("(ev-nil)")
    full = build.(acc)
    body = ~s|(exists-intro #{prefix} (and-intro (normalize-return (evaluate-known))
      (and-intro (normalize-return (evaluate-known))
        (forall-intro "seg_acc" (exists-intro #{full}
          (and-intro (normalize-return (evaluate-known)) (normalize-return (evaluate-known))))))))|
    body
  end

  defp segment_step do
    n = ~s|(ev-var "seg_k")|
    x = ~s|(ev-var "seg_x")|
    s = ~s|(ev-var "seg_step")|
    acc = ~s|(ev-var "seg_acc")|
    prev = ~s|(ev-add #{n} (ev-int "-4"))|
    {rev_heads, x4} =
      Enum.reduce(1..4, {[], x}, fn _, {heads, current} ->
        {[current | heads], ~s|(ev-add #{current} (ev-neg #{s}))|}
      end)
    [a, b, c, d] = rev_heads
    mk_tail = fn tail ->
      Enum.reduce(Enum.reverse(rev_heads), tail, fn head, rest -> ~s|(ev-cons #{head} #{rest})| end)
    end
    fixed = mk_tail.("(ev-nil)")
    tailed = mk_tail.(acc)
    base = ~s|(ev-var "seg_base")|
    prefix = ~s|(ev-var "seg_prefix")|
    full = ~s|(ev-var "seg_full")|
    rec_base = generic_loop(prev, x4, s, "(ev-nil)", base)
    rec_len = length_return(base, prev)
    rec_tails = ~s|(forall "segment_tail" #{segment_tail(prev, x4, s, base, ~s|(ev-var "segment_tail")|)})|
    rec_obs = segment_observation(prev, x4, s)
    rec_body = ~s|(forall-integer "segment_x" (forall-integer "segment_step"
      #{segment_observation(prev, ~s|(ev-var "segment_x")|, ~s|(ev-var "segment_step")|)}))|
    rec_ih = ~s|(forall-elim-many #{rec_body} (#{x4} #{s})
      (forall-nonnegative-integer-elim #{segment_invariant()} #{prev} (hypothesis)))|
    four_inv = append_four_invariant()
    four_obs = append_four(base, a, b, c, d, prev)
    four_ih = ~s|(forall-elim-many #{four_inv} (#{base} #{a} #{b} #{c} #{d} #{prev}) (hypothesis))|
    prefix_append = append_return(base, fixed, prefix)
    prefix_len = length_return(prefix, ~s|(ev-add #{prev} (ev-int "4"))|)
    first_ex = segment_tail(prev, x4, s, base, fixed)
    first_fresh = ~s|(ev-var "seg_first_candidate")|
    first_worker_fresh = generic_loop(prev, x4, s, fixed, first_fresh)
    first_append_fresh = append_return(base, fixed, first_fresh)
    first_worker = generic_loop(prev, x4, s, fixed, prefix)
    first_ih = ~s|(forall-elim #{rec_tails} #{fixed} (and-right #{rec_len} (and-right #{rec_base} (hypothesis))))|
    first_aligned = ~s|(exists-intrinsic-equal "Erlang.erlang" "++" #{first_ex} "seg_first_candidate"
      #{prefix} (#{base} #{fixed}) #{first_worker_fresh} #{first_ih}
      (and-left #{prefix_len} (hypothesis))
      (and-right #{first_worker_fresh} (hypothesis))
      (and-left #{first_append_fresh} (hypothesis)))|
    tail_ex = segment_tail(prev, x4, s, base, tailed)
    tail_worker = generic_loop(prev, x4, s, tailed, full)
    tail_append = append_return(base, tailed, full)
    tail_ih = ~s|(forall-elim #{rec_tails} #{tailed}
      (and-right #{rec_len} (and-right #{rec_base} (hypothesis))))|
    assoc_inv = append_association_invariant()
    assoc_obs = append_association_observation(base, fixed, acc, tailed)
    assoc_ih = ~s|(forall-elim-many #{assoc_inv} (#{base} #{fixed} #{acc} #{tailed} #{prev}) (hypothesis))|
    assoc_proof = ~s|(apply #{append_return(fixed, acc, tailed)}
      (apply #{rec_len} #{assoc_ih} (and-left #{rec_tails} (and-right #{rec_base} (hypothesis))))
      (evaluate-known))|
    other_prefix = ~s|(ev-var "seg_other_prefix")|
    result_var = ~s|(ev-var "result")|
    other_initial = append_return(base, fixed, other_prefix)
    other_inner = ~s|(exists "result" (and #{append_return(other_prefix, acc, result_var)}
      #{append_return(base, tailed, result_var)}))|
    expected_inner = ~s|(exists "result" (and #{append_return(prefix, acc, result_var)}
      #{append_return(base, tailed, result_var)}))|
    assoc_prefix_aligned = ~s|(exists-intrinsic-equal "Erlang.erlang" "++" #{assoc_obs}
      "seg_other_prefix" #{prefix} (#{base} #{fixed}) #{other_inner}
      #{assoc_proof} (and-left #{prefix_len} (hypothesis))
      (and-left #{other_inner} (hypothesis)) (and-right #{other_initial} (hypothesis)))|
    other_full = ~s|(ev-var "seg_other_full")|
    assoc_left_other = append_return(prefix, acc, other_full)
    assoc_right_other = append_return(base, tailed, other_full)
    assoc_full_aligned = ~s|(exists-intrinsic-equal "Erlang.erlang" "++" #{expected_inner}
      "seg_other_full" #{full} (#{base} #{tailed}) #{assoc_left_other}
      #{assoc_prefix_aligned} (and-right #{tail_worker} (hypothesis))
      (and-right #{assoc_left_other} (hypothesis)) (and-left #{assoc_right_other} (hypothesis)))|
    accumulator = ~s|(forall-intro "seg_acc" (exists-elim #{tail_ex} "seg_full" #{tail_ih}
      (with-fact #{tail_worker} (and-left #{tail_append} (hypothesis))
        (exists-intro #{full}
          (and-intro (normalize-return (evaluate-known)) #{assoc_full_aligned})))))|
    actual = ~s|(exists-elim #{rec_obs} "seg_base" #{rec_ih}
      (exists-elim #{four_obs} "seg_prefix"
        (apply #{rec_len} #{four_ih} (and-left #{rec_tails} (and-right #{rec_base} (hypothesis))))
        (with-fact #{first_worker} #{first_aligned}
          (with-list-length "seg_prefix" #{n}
            (apply #{prefix_len} (intro (normalize-return (hypothesis))) (and-right #{prefix_append} (hypothesis)))
            (exists-intro #{prefix}
              (and-intro (normalize-return (evaluate-known))
                (and-intro (evaluate-known) #{accumulator})))))))|
    actual
  end

  defp segment_induction do
    intro = fn proof ->
      ~s|(forall-integer-intro "seg_x" (forall-integer-intro "seg_step" #{proof}))|
    end
    lower = ~s|(cases-integer-bound "seg_k" "3" #{segment_base(2)} #{segment_base(3)})|
    upper = ~s|(cases-integer-bound "seg_k" "5" #{segment_base(4)} #{segment_step()})|
    step = ~s|(cases-integer-bound "seg_k" "4" #{lower} #{upper})|
    ~s|(with-aux #{append_four_invariant()} #{append_four_induction()}
      (with-aux #{append_association_invariant()} #{append_association_induction()}
        (induct-nonnegative-integer-from-two "seg_k" #{intro.(segment_base(0))}
          #{intro.(segment_base(1))} #{intro.(step)})))|
  end

  defp append_association_observation(prefix, left, right, merged) do
    joined = ~s|(ev-var "joined")|
    result = ~s|(ev-var "result")|
    ~s|(exists "joined" (and #{append_return(prefix, left, joined)}
      (exists "result" (and #{append_return(joined, right, result)}
        #{append_return(prefix, merged, result)}))))|
  end

  defp append_association_invariant do
    p = ~s|(ev-var "prefix")|
    l = ~s|(ev-var "left")|
    r = ~s|(ev-var "right")|
    m = ~s|(ev-var "merged")|
    size = ~s|(ev-var "size")|
    ~s|(forall "prefix" (forall "left" (forall "right" (forall "merged" (forall-integer "size"
      (implies #{length_return(p, size)}
        (implies #{append_return(l, r, m)} #{append_association_observation(p, l, r, m)})))))))|
  end

  defp append_association_induction do
    h = ~s|(ev-var "h")|
    t = ~s|(ev-var "t")|
    l = ~s|(ev-var "l")|
    r = ~s|(ev-var "r")|
    merged = ~s|(ev-var "merged_value")|
    size = ~s|(ev-var "m")|
    prev = ~s|(ev-add #{size} (ev-int "-1"))|
    joined = ~s|(ev-var "joined_tail")|
    result = ~s|(ev-var "associated_tail")|
    premise = append_return(l, r, merged)
    rec_initial = append_return(t, l, joined)
    rec_left = append_return(joined, r, result)
    rec_right = append_return(t, merged, result)
    rec_inner = ~s|(exists "result" (and
      #{append_return(joined, r, ~s|(ev-var "result")|)}
      #{append_return(t, merged, ~s|(ev-var "result")|)}))|
    rec_observation = append_association_observation(t, l, r, merged)
    ih_body = ~s|(forall "left" (forall "right" (forall "merged" (forall-integer "size"
      (implies #{length_return(t, ~s|(ev-var "size")|)}
        (implies #{append_return(~s|(ev-var "left")|, ~s|(ev-var "right")|, ~s|(ev-var "merged")|)}
          #{append_association_observation(t, ~s|(ev-var "left")|, ~s|(ev-var "right")|, ~s|(ev-var "merged")|)}))))))|
    ih = ~s|(forall-elim-many #{ih_body} (#{l} #{r} #{merged} #{prev}) (hypothesis))|
    premise_len = length_return(t, prev)
    step = ~s|(exists-elim #{rec_observation} "joined_tail"
      (apply #{premise} (apply #{premise_len} #{ih}
        (length-cons-tail #{h} (normalize-return (hypothesis)))) (hypothesis))
      (exists-elim #{rec_inner} "associated_tail" (and-right #{rec_initial} (hypothesis))
        (with-fact #{rec_initial} (and-left #{rec_inner} (hypothesis))
          (with-fact #{rec_left} (and-left #{rec_right} (hypothesis))
            (with-fact #{rec_right} (and-right #{rec_left} (hypothesis))
              (exists-intro (ev-cons #{h} #{joined})
                (and-intro (evaluate-known)
                  (exists-intro (ev-cons #{h} #{result})
                    (and-intro (evaluate-known) (evaluate-known))))))))))|
    nil_case = ~s|(exists-intro #{l} (and-intro (evaluate-known)
      (exists-intro #{merged} (and-intro (hypothesis) (evaluate-known)))))|
    intro = fn body ->
      ~s|(forall-intro "l" (forall-intro "r" (forall-intro "merged_value"
        (forall-integer-intro "m" (intro (intro #{body}))))))|
    end
    nonlist = intro.(~s|(length-nonlist-contradiction "prefix" #{size} (hypothesis))|)
    ~s|(induct-list "h" "t" #{intro.(nil_case)} #{intro.(step)} #{nonlist})|
  end

  defp suffix_observation(prefix, value, suffix, size) do
    result = ~s|(ev-var "result")|
    ~s|(exists "result" (and
      (returns "Erlang.erlang" "++" (#{prefix} (ev-cons #{value} #{suffix})) #{result})
      (and (returns "Erlang.lists" "nth" ((ev-add #{size} (ev-int "1")) #{result}) #{value})
           (returns "Erlang.lists" "nth_1" ((ev-add #{size} (ev-int "1")) #{result}) #{value}))))|
  end

  defp suffix_invariant do
    prefix = ~s|(ev-var "prefix")|
    value = ~s|(ev-var "value")|
    suffix = ~s|(ev-var "suffix")|
    size = ~s|(ev-var "size")|
    ~s|(forall "prefix" (forall "value" (forall "suffix" (forall-nonnegative-integer "size"
      (implies #{length_return(prefix, size)} #{suffix_observation(prefix, value, suffix, size)})))))|
  end

  defp suffix_induction do
    v = ~s|(ev-var "v")|
    rest = ~s|(ev-var "rest")|
    h = ~s|(ev-var "h")|
    t = ~s|(ev-var "t")|
    n = ~s|(ev-var "n")|
    prev = ~s|(ev-add #{n} (ev-int "-1"))|
    appended = ~s|(ev-var "appended")|
    cell = ~s|(ev-cons #{v} #{rest})|
    append_ret = ~s|(returns "Erlang.erlang" "++" (#{t} #{cell}) #{appended})|
    nth_ret = ~s|(returns "Erlang.lists" "nth" ((ev-add #{prev} (ev-int "1")) #{appended}) #{v})|
    nth_worker = ~s|(returns "Erlang.lists" "nth_1" ((ev-add #{prev} (ev-int "1")) #{appended}) #{v})|
    nth_pair = ~s|(and #{nth_ret} #{nth_worker})|
    ih = ~s|(forall-elim-many
      (forall "value" (forall "suffix" (forall-nonnegative-integer "size"
        (implies #{length_return(t, ~s|(ev-var "size")|)}
          #{suffix_observation(t, ~s|(ev-var "value")|, ~s|(ev-var "suffix")|, ~s|(ev-var "size")|)}))))
      (#{v} #{rest} #{prev}) (hypothesis))|
    tail_len = length_return(t, prev)
    recurse = ~s|(exists-elim #{suffix_observation(t, v, rest, prev)} "appended"
      (apply #{tail_len} #{ih} (length-cons-tail #{h} (normalize-return (hypothesis))))
      (with-fact #{append_ret} (and-left #{nth_pair} (hypothesis))
        (with-fact #{nth_worker} (and-right #{nth_ret} (and-right #{append_ret} (hypothesis)))
          (exists-intro (ev-cons #{h} #{appended})
            (and-intro (normalize-return (evaluate-known))
              (and-intro (normalize-return (evaluate-known)) (normalize-return (evaluate-known))))))))|
    intro = fn body ->
      ~s|(forall-intro "v" (forall-intro "rest"
        (forall-nonnegative-integer-intro "n" (intro #{body}))))|
    end
    nil_base = ~s|(exists-intro #{cell}
      (and-intro (normalize-return (evaluate-known))
        (and-intro (normalize-return (evaluate-known)) (normalize-return (evaluate-known)))))|
    nil_proof = intro.(~s|(cases-integer-bound "n" "1" #{nil_base}
      (length-empty-contradiction #{n} (hypothesis)))|)
    cons_proof = intro.(~s|(cases-integer-bound "n" "1"
      (length-cons-below-one #{h} #{t} #{n} (hypothesis))
      #{recurse})|)
    other = intro.(~s|(length-nonlist-contradiction "prefix" #{n} (hypothesis))|)
    ~s|(induct-list "h" "t" #{nil_proof} #{cons_proof} #{other})|
  end

  defp nth_exists(xs, i) do
    ~s|(exists "value" (and
      (returns "Erlang.lists" "nth" (#{i} #{xs}) (ev-var "value"))
      (returns "Erlang.lists" "nth_1" (#{i} #{xs}) (ev-var "value"))))|
  end

  defp nth_structural_invariant do
    xs = ~s|(ev-var "xs")|
    i = ~s|(ev-var "i")|
    spare = ~s|(ev-var "spare")|
    size = ~s|(ev-add (ev-add #{i} #{spare}) (ev-int "1"))|
    ~s|(forall "xs" (forall-nonnegative-integer "i" (forall-nonnegative-integer "spare"
      (implies #{length_return(xs, size)} #{nth_exists(xs, ~s|(ev-add #{i} (ev-int "1"))|)}))))|
  end

  defp nth_structural_proof do
    i = ~s|(ev-var "index")|
    spare = ~s|(ev-var "extra")|
    head = ~s|(ev-var "head")|
    tail = ~s|(ev-var "tail")|
    one = ~s|(ev-int "1")|
    size = ~s|(ev-add (ev-add #{i} #{spare}) #{one})|
    prev = ~s|(ev-add #{i} (ev-int "-1"))|
    tail_size = ~s|(ev-add (ev-add #{prev} #{spare}) #{one})|
    derived_size = ~s|(ev-add #{size} (ev-int "-1"))|
    tail_len = length_return(tail, tail_size)
    ih_inner = ~s|(forall-nonnegative-integer "spare"
      (implies #{length_return(tail, ~s|(ev-add (ev-add #{prev} (ev-var "spare")) #{one})|)}
        #{nth_exists(tail, ~s|(ev-add #{prev} #{one})|)}))|
    # The body used for eliminating i must still contain the bound i.
    ih_body = ~s|(forall-nonnegative-integer "i" (forall-nonnegative-integer "spare"
      (implies #{length_return(tail, ~s|(ev-add (ev-add (ev-var "i") (ev-var "spare")) #{one})|)}
        #{nth_exists(tail, ~s|(ev-add (ev-var "i") #{one})|)})))|
    ih = ~s|(forall-nonnegative-integer-elim #{ih_inner} #{spare}
      (forall-nonnegative-integer-elim #{ih_body} #{prev} (hypothesis)))|
    tail_proof = ~s|(apply #{length_return(tail, derived_size)}
      (intro (normalize-return (hypothesis))) (length-cons-tail #{head} (normalize-return (hypothesis))))|
    rec = nth_exists(tail, ~s|(ev-add #{prev} #{one})|)
    ret = ~s|(returns "Erlang.lists" "nth_1" ((ev-add #{prev} #{one}) #{tail}) (ev-var "found"))|
    public = ~s|(returns "Erlang.lists" "nth" ((ev-add #{prev} #{one}) #{tail}) (ev-var "found"))|
    positive = ~s|(exists-elim #{rec} "found" (apply #{tail_len} #{ih} #{tail_proof})
      (with-fact #{ret} (and-right #{public} (hypothesis))
        (exists-intro (ev-var "found") (and-intro
          (normalize-return (evaluate-known)) (normalize-return (evaluate-known))))))|
    zero = ~s|(exists-intro #{head} (and-intro
      (normalize-return (evaluate-known)) (normalize-return (evaluate-known))))|
    intros = fn body ->
      ~s|(forall-nonnegative-integer-intro "index"
        (forall-nonnegative-integer-intro "extra" (intro #{body})))|
    end
    nil_case = intros.(~s|(length-empty-contradiction #{size} (hypothesis))|)
    nonlist = intros.(~s|(length-nonlist-contradiction "xs" #{size} (hypothesis))|)
    cons = intros.(~s|(cases-integer-bound "index" "1" #{zero} #{positive})|)
    ~s|(induct-list "head" "tail" #{nil_case} #{cons} #{nonlist})|
  end

  defp generic_loop(n, x, step, tail, result),
    do: ~s|(returns "Erlang.lists" "seq_loop" (#{n} #{x} #{step} #{tail}) #{result})|

  defp generic_exists(n, x, step, tail, size) do
    result = ~s|(ev-var "result")|
    ~s|(exists "result" (and #{generic_loop(n, x, step, tail, result)} #{length_return(result, ~s|(ev-add #{n} #{size})|)}))|
  end

  defp generic_invariant do
    n = ~s|(ev-var "n")|
    x = ~s|(ev-var "x")|
    step = ~s|(ev-var "stride")|
    tail = ~s|(ev-var "tail")|
    size = ~s|(ev-var "m")|
    ~s|(forall-nonnegative-integer "n" (forall-integer "x" (forall-integer "stride" (forall "tail" (forall-integer "m" (implies #{length_return(tail, size)} #{generic_exists(n, x, step, tail, size)}))))))|
  end

  defp generic_direct(count, tail) do
    x = ~s|(ev-var "value")|
    step = ~s|(ev-var "s")|
    {result, _} =
      Enum.reduce(1..count//1, {tail, x}, fn _, {list, current} ->
        {~s|(ev-cons #{current} #{list})|, ~s|(ev-add #{current} (ev-neg #{step}))|}
      end)
    ~s|(exists-intro #{result} (and-intro (normalize-return (evaluate-known)) (normalize-return (evaluate-known))))|
  end

  defp generic_step_proof do
    k = ~s|(ev-var "k")|
    x = ~s|(ev-var "value")|
    s = ~s|(ev-var "s")|
    xs = ~s|(ev-var "xs")|
    m = ~s|(ev-var "size")|
    result = ~s|(ev-var "loop_result")|
    index = ~s|(ev-add #{k} (ev-int "-4"))|
    next_x = Enum.reduce(1..4, x, fn _, a -> ~s|(ev-add #{a} (ev-neg #{s}))| end)
    {tail4, _} =
      Enum.reduce(1..4, {xs, x}, fn _, {list, current} ->
        {~s|(ev-cons #{current} #{list})|, ~s|(ev-add #{current} (ev-neg #{s}))|}
      end)
    m4 = ~s|(ev-add #{m} (ev-int "4"))|
    exists = generic_exists(index, next_x, s, tail4, m4)
    loop = generic_loop(index, next_x, s, tail4, result)
    len = length_return(result, ~s|(ev-add #{index} #{m4})|)
    inner = ~s|(forall-integer "x" (forall-integer "stride" (forall "tail" (forall-integer "m"
      (implies #{length_return(~s|(ev-var "tail")|, ~s|(ev-var "m")|)}
        #{generic_exists(index, ~s|(ev-var "x")|, ~s|(ev-var "stride")|, ~s|(ev-var "tail")|, ~s|(ev-var "m")|)})))))|
    ih = ~s|(forall-elim-many #{inner} (#{next_x} #{s} #{tail4} #{m4})
      (forall-nonnegative-integer-elim #{generic_invariant()} #{index} (hypothesis)))|
    main = ~s|(exists-elim #{exists} "loop_result"
      (apply #{length_return(tail4, m4)} #{ih} (normalize-return (evaluate-known)))
      (with-fact #{loop} (and-left #{len} (hypothesis))
        (apply #{len} (intro (exists-intro #{result}
          (and-intro (normalize-return (evaluate-known)) (normalize-return (hypothesis)))))
          (and-right #{loop} (hypothesis)))))|
    below4 = ~s|(cases-integer-bound "k" "3" #{generic_direct(2, xs)} #{generic_direct(3, xs)})|
    at_least4 = ~s|(cases-integer-bound "k" "5" #{generic_direct(4, xs)} #{main})|
    intro = fn body ->
      ~s|(forall-integer-intro "value" (forall-integer-intro "s" (forall-intro "xs"
        (forall-integer-intro "size" (intro (with-list-length "xs" #{m} (hypothesis) #{body}))))))|
    end
    ~s|(induct-nonnegative-integer-from-two "k" #{intro.(generic_direct(0, xs))}
      #{intro.(generic_direct(1, xs))} #{intro.(~s|(cases-integer-bound "k" "4" #{below4} #{at_least4})|)})|
  end

  defp seq_length_exists(n, tail, m) do
    result = ~s|(ev-var "result")|

    ~s|(exists "result" (and #{seq_loop_returns(n, n, tail, result)} #{length_return(result, ~s|(ev-add #{n} #{m})|)}))|
  end

  defp seq_length_invariant do
    n = ~s|(ev-var "n")|
    tail = ~s|(ev-var "tail")|
    m = ~s|(ev-var "m")|

    ~s|(forall-nonnegative-integer "n" (forall "tail" (forall-integer "m" (implies #{length_return(tail, m)} #{seq_length_exists(n, tail, m)}))))|
  end

  defp seq_length_direct(count, tail) do
    result =
      if count == 0 do
        tail
      else
        Enum.reduce(Enum.reverse(1..count), tail, fn value, rest ->
          ~s|(ev-cons (ev-int "#{value}") #{rest})|
        end)
      end

    ~s|(exists-intro #{result} (and-intro (evaluate-known) (normalize-return (evaluate-known))))|
  end

  defp seq_length_induction(invariant) do
    tail = ~s|(ev-var "step_tail")|
    m = ~s|(ev-var "step_m")|

    base = fn count ->
      ~s|(forall-intro "step_tail" (forall-integer-intro "step_m"
        (intro (with-list-length "step_tail" #{m} (hypothesis) #{seq_length_direct(count, tail)}))))|
    end

    recursive_n = ~s|(ev-add (ev-var "k") (ev-int "-4"))|
    recursive_tail = ~s|(ev-cons (ev-add (ev-var "k") (ev-int "-3"))
      (ev-cons (ev-add (ev-var "k") (ev-int "-2"))
      (ev-cons (ev-add (ev-var "k") (ev-int "-1")) (ev-cons (ev-var "k") #{tail}))))|
    recursive_m = ~s|(ev-add #{m} (ev-int "4"))|
    recursive_exists = seq_length_exists(recursive_n, recursive_tail, recursive_m)

    recursive_return =
      seq_loop_returns(recursive_n, recursive_n, recursive_tail, ~s|(ev-var "recursive_result")|)

    recursive_length =
      length_return(~s|(ev-var "recursive_result")|, ~s|(ev-add #{recursive_n} #{recursive_m})|)

    tail_forall =
      ~s|(forall "tail" (forall-integer "m" (implies #{length_return(~s|(ev-var "tail")|, ~s|(ev-var "m")|)} #{seq_length_exists(recursive_n, ~s|(ev-var "tail")|, ~s|(ev-var "m")|)})))|

    int_forall =
      ~s|(forall-integer "m" (implies #{length_return(recursive_tail, ~s|(ev-var "m")|)} #{seq_length_exists(recursive_n, recursive_tail, ~s|(ev-var "m")|)}))|

    ih = ~s|(forall-integer-elim #{int_forall} #{recursive_m}
      (forall-elim #{tail_forall} #{recursive_tail}
        (forall-nonnegative-integer-elim #{invariant} #{recursive_n} (hypothesis))))|
    general = ~s|(exists-elim #{recursive_exists} "recursive_result"
      (apply #{length_return(recursive_tail, recursive_m)} #{ih} (normalize-return (evaluate-known)))
      (with-fact #{recursive_return} (and-left #{recursive_length} (hypothesis))
        (apply #{recursive_length}
          (intro
          (exists-intro (ev-var "recursive_result")
            (and-intro (evaluate-known) (normalize-return (hypothesis)))))
          (and-right #{recursive_return} (hypothesis)))))|

    below4 =
      ~s|(cases-integer-bound "k" "3" #{seq_length_direct(2, tail)} #{seq_length_direct(3, tail)})|

    at_least4 = ~s|(cases-integer-bound "k" "5" #{seq_length_direct(4, tail)} #{general})|
    step = ~s|(forall-intro "step_tail" (forall-integer-intro "step_m" (intro
      (with-list-length "step_tail" #{m} (hypothesis)
        (cases-integer-bound "k" "4" #{below4} #{at_least4})))))|
    ~s|(induct-nonnegative-integer-from-two "k" #{base.(0)} #{base.(1)} #{step})|
  end

  defp seq_length_certificate do
    invariant = seq_length_invariant()
    n = ~s|(ev-var "n")|
    tail = ~s|(ev-nil)|
    m = ~s|(ev-int "0")|
    result = ~s|(ev-var "sequence_result")|
    loop = seq_loop_returns(n, n, tail, result)
    len = length_return(result, ~s|(ev-add #{n} #{m})|)
    exists = seq_length_exists(n, tail, m)
    ih = ~s|(forall-elim-many #{invariant} (#{n} #{tail} #{m}) (hypothesis))|
    application = ~s|(exists-elim #{exists} "sequence_result"
      (apply #{length_return(tail, m)} #{ih} (evaluate-known))
      (with-fact #{loop} (and-left #{len} (hypothesis))
        (with-list-length "sequence_result" #{n}
          (apply #{len} (intro (normalize-return (hypothesis))) (and-right #{loop} (hypothesis)))
          (evaluate))))|
    ~s|(cases-integer "n" (cases-integer-bound "n" "1" (vacuous)
      (returns (intro (with-aux #{invariant} #{seq_length_induction(invariant)} #{application})))) (vacuous))|
  end

  @tag :tmp_dir
  test "one worker result proves symbolic sequence length and first", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)

    law = %{
      name: {:sequence_length_and_first, [Lynx.var(:n)]},
      requires: :sequence_requires,
      ensures: :sequence_length_and_first,
      proof: seq_combined_certificate()
    }

    reports =
      Lynx.verify(beam, [law],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "sequence-combined")
      )

    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
           inspect(reports, pretty: true)

    wrong_law = %{
      law
      | name: {:sequence_wrong_length, [Lynx.var(:n)]},
        ensures: :sequence_wrong_length
    }

    wrong_reports =
      Lynx.verify(beam, [wrong_law],
        backend: :shen,
        cache: false,
        debug_dir: Path.join(context.tmp_dir, "sequence-combined-wrong")
      )

    assert Enum.any?(wrong_reports, fn report ->
             Enum.any?(report.diagnostics, fn diagnostic ->
               diagnostic.severity == :error and
                 String.contains?(diagnostic.message, "certificate does not prove") and
                 String.contains?(diagnostic.message, "sequence_wrong_length/1")
             end)
           end),
           inspect(wrong_reports, pretty: true)
  end

  defp seq_combined_exists(n, tail, m) do
    count = ~s|(ev-add #{n} (ev-int "1"))|
    rest = ~s|(ev-var "result_tail")|
    result = ~s|(ev-cons (ev-int "1") #{rest})|

    ~s|(exists "result_tail" (and #{seq_loop_returns(count, count, tail, result)} #{length_return(rest, ~s|(ev-add #{n} #{m})|)}))|
  end

  defp seq_combined_invariant do
    n = ~s|(ev-var "n")|
    tail = ~s|(ev-var "tail")|
    m = ~s|(ev-var "m")|

    ~s|(forall-nonnegative-integer "n" (forall "tail" (forall-integer "m" (implies #{length_return(tail, m)} #{seq_combined_exists(n, tail, m)}))))|
  end

  defp seq_combined_direct(n, tail) do
    rest =
      if n == 0 do
        tail
      else
        Enum.reduce(Enum.reverse(2..(n + 1)), tail, fn value, acc ->
          ~s|(ev-cons (ev-int "#{value}") #{acc})|
        end)
      end

    ~s|(exists-intro #{rest} (and-intro (evaluate-known) (normalize-return (evaluate-known))))|
  end

  defp seq_combined_induction(invariant) do
    tail = ~s|(ev-var "step_tail")|
    m = ~s|(ev-var "step_m")|

    base = fn count ->
      ~s|(forall-intro "step_tail" (forall-integer-intro "step_m"
        (intro (with-list-length "step_tail" #{m} (hypothesis) #{seq_combined_direct(count, tail)}))))|
    end

    index = ~s|(ev-add (ev-var "k") (ev-int "-4"))|
    count = ~s|(ev-add #{index} (ev-int "1"))|
    rec_tail = ~s|(ev-cons (ev-add (ev-var "k") (ev-int "-2"))
      (ev-cons (ev-add (ev-var "k") (ev-int "-1"))
      (ev-cons (ev-var "k") (ev-cons (ev-add (ev-var "k") (ev-int "1")) #{tail}))))|
    rec_m = ~s|(ev-add #{m} (ev-int "4"))|
    rest = ~s|(ev-var "recursive_tail")|
    result = ~s|(ev-cons (ev-int "1") #{rest})|
    rec_return = seq_loop_returns(count, count, rec_tail, result)
    normalized_count = ~s|(ev-add (ev-var "k") (ev-int "-3"))|
    normalized_return = seq_loop_returns(normalized_count, normalized_count, rec_tail, result)
    rec_length = length_return(rest, ~s|(ev-add #{index} #{rec_m})|)
    rec_exists = seq_combined_exists(index, rec_tail, rec_m)

    tail_forall =
      ~s|(forall "tail" (forall-integer "m" (implies #{length_return(~s|(ev-var "tail")|, ~s|(ev-var "m")|)} #{seq_combined_exists(index, ~s|(ev-var "tail")|, ~s|(ev-var "m")|)})))|

    int_forall =
      ~s|(forall-integer "m" (implies #{length_return(rec_tail, ~s|(ev-var "m")|)} #{seq_combined_exists(index, rec_tail, ~s|(ev-var "m")|)}))|

    ih = ~s|(forall-integer-elim #{int_forall} #{rec_m}
      (forall-elim #{tail_forall} #{rec_tail}
        (forall-nonnegative-integer-elim #{invariant} #{index} (hypothesis))))|
    general = ~s|(exists-elim #{rec_exists} "recursive_tail"
      (apply #{length_return(rec_tail, rec_m)} #{ih} (normalize-return (evaluate-known)))
      (with-fact #{normalized_return}
        (apply #{rec_return} (intro (normalize-return (hypothesis))) (and-left #{rec_length} (hypothesis)))
        (apply #{rec_length}
          (intro (exists-intro #{rest}
            (and-intro (evaluate-known) (normalize-return (hypothesis)))))
          (and-right #{rec_return} (hypothesis)))))|

    below4 =
      ~s|(cases-integer-bound "k" "3" #{seq_combined_direct(2, tail)} #{seq_combined_direct(3, tail)})|

    step = ~s|(forall-intro "step_tail" (forall-integer-intro "step_m" (intro
      (with-list-length "step_tail" #{m} (hypothesis)
        (cases-integer-bound "k" "4" #{below4} #{general})))))|
    ~s|(induct-nonnegative-integer-from-two "k" #{base.(0)} #{base.(1)} #{step})|
  end

  defp seq_combined_certificate do
    invariant = seq_combined_invariant()
    n = ~s|(ev-var "n")|
    index = ~s|(ev-add #{n} (ev-int "-1"))|
    count = ~s|(ev-add #{index} (ev-int "1"))|
    tail = ~s|(ev-nil)|
    zero = ~s|(ev-int "0")|
    rest = ~s|(ev-var "sequence_tail")|
    result = ~s|(ev-cons (ev-int "1") #{rest})|
    loop = seq_loop_returns(count, count, tail, result)
    normalized_loop = seq_loop_returns(n, n, tail, result)
    len = length_return(rest, ~s|(ev-add #{index} #{zero})|)
    exists = seq_combined_exists(index, tail, zero)
    ih = ~s|(forall-elim-many #{invariant} (#{index} #{tail} #{zero}) (hypothesis))|
    application = ~s|(exists-elim #{exists} "sequence_tail"
      (apply #{length_return(tail, zero)} #{ih} (evaluate-known))
      (with-fact #{normalized_loop}
        (apply #{loop} (intro (normalize-return (hypothesis))) (and-left #{len} (hypothesis)))
        (with-list-length "sequence_tail" #{index}
          (apply #{len} (intro (normalize-return (hypothesis))) (and-right #{loop} (hypothesis)))
          (evaluate))))|
    ~s|(cases-integer "n" (cases-integer-bound "n" "1" (vacuous)
      (returns (intro (with-aux #{invariant} #{seq_combined_induction(invariant)} #{application})))) (vacuous))|
  end

  defp sequence_first_certificate do
    invariant = seq_first_invariant()
    induction = seq_first_induction(invariant)
    n = ~s|(ev-var "n")|
    tail = ~s|(ev-nil)|
    result = ~s|(ev-var "sequence_result")|
    loop_fact = seq_loop_returns(n, n, tail, result)
    pos = seq_first_positive(n)
    nth = seq_first_nth(result)
    exists = seq_first_exists(n, tail)
    values = ~s|((ev-var "n") #{tail})|
    implication = ~s|(implies #{pos} #{nth})|

    application =
      ~s|(exists-elim #{exists} "sequence_result"
        (forall-elim-many #{invariant} #{values} (hypothesis))
        (with-fact #{loop_fact} (and-left #{implication} (hypothesis))
        (with-fact #{nth}
          (apply #{pos} (and-right #{loop_fact} (hypothesis)) (evaluate-known))
          (evaluate))))|

    ~s|(cases-integer "n"
      (cases-integer-bound "n" "1" (vacuous)
        (returns (intro (with-aux #{invariant} #{induction} #{application}))))
      (vacuous))|
  end

  defp seq_first_invariant do
    body = seq_first_exists(~s|(ev-var "n")|, ~s|(ev-var "tail")|)
    ~s|(forall-nonnegative-integer "n" (forall "tail" #{body}))|
  end

  defp seq_first_exists(n, tail) do
    result = ~s|(ev-var "result")|
    loop = seq_loop_returns(n, n, tail, result)
    implication = ~s|(implies #{seq_first_positive(n)} #{seq_first_nth(result)})|
    ~s|(exists "result" (and #{loop} #{implication}))|
  end

  defp seq_first_positive(n),
    do: ~s|(returns "Erlang.erlang" ">" (#{n} (ev-int "0")) (ev-atom "true"))|

  defp seq_first_nth(result),
    do: ~s|(returns "Erlang.lists" "nth" ((ev-int "1") #{result}) (ev-int "1"))|

  defp seq_first_induction(invariant) do
    zero =
      ~s|(forall-intro "base_tail"
        (exists-intro (ev-var "base_tail") (and-intro (evaluate-known) (vacuous))))|

    one_result = ~s|(ev-cons (ev-int "1") (ev-var "base_tail"))|

    one =
      ~s|(forall-intro "base_tail"
        (exists-intro #{one_result}
          (and-intro (evaluate-known) (intro (evaluate-known)))))|

    direct2 = seq_first_direct(2)
    direct3 = seq_first_direct(3)
    direct4 = seq_first_direct(4)
    general = seq_first_general(invariant)
    below4 = ~s|(cases-integer-bound "k" "3" #{direct2} #{direct3})|
    at_least4 = ~s|(cases-integer-bound "k" "5" #{direct4} #{general})|

    step =
      ~s|(forall-intro "step_tail"
        (cases-integer-bound "k" "4" #{below4} #{at_least4}))|

    ~s|(induct-nonnegative-integer-from-two "k" #{zero} #{one} #{step})|
  end

  defp seq_first_direct(length) do
    tail = ~s|(ev-var "step_tail")|

    result =
      Enum.reduce(Enum.reverse(1..length), tail, fn value, rest ->
        ~s|(ev-cons (ev-int "#{value}") #{rest})|
      end)

    ~s|(exists-intro #{result} (and-intro (evaluate-known) (intro (evaluate-known))))|
  end

  defp seq_first_general(invariant) do
    recursive_n = ~s|(ev-add (ev-var "k") (ev-int "-4"))|
    tail = ~s|(ev-var "step_tail")|

    recursive_tail =
      ~s|(ev-cons (ev-add (ev-var "k") (ev-int "-3"))
        (ev-cons (ev-add (ev-var "k") (ev-int "-2"))
          (ev-cons (ev-add (ev-var "k") (ev-int "-1")) (ev-cons (ev-var "k") #{tail}))))|

    recursive_result = ~s|(ev-var "recursive_result")|

    recursive_return =
      seq_loop_returns(recursive_n, recursive_n, recursive_tail, recursive_result)

    recursive_pos = seq_first_positive(recursive_n)
    recursive_nth = seq_first_nth(recursive_result)
    recursive_implication = ~s|(implies #{recursive_pos} #{recursive_nth})|
    recursive_exists = seq_first_exists(recursive_n, recursive_tail)

    ih_n = ~s|(forall-nonnegative-integer-elim #{invariant} #{recursive_n} (hypothesis))|
    ih_tail = ~s|(forall-elim #{seq_first_tail_forall(recursive_n)} #{recursive_tail} #{ih_n})|

    current_result = recursive_result

    next =
      ~s|(exists-intro #{current_result}
        (with-fact #{recursive_return} (and-left #{recursive_implication} (hypothesis))
          (and-intro (evaluate-known)
            (intro
              (apply #{recursive_pos}
                (and-right #{recursive_return} (hypothesis))
                (evaluate-known))))))|

    ~s|(exists-elim #{recursive_exists} "recursive_result" #{ih_tail} #{next})|
  end

  defp seq_first_tail_forall(n) do
    ~s|(forall "tail" #{seq_first_exists(n, ~s|(ev-var "tail")|)})|
  end

  defp compile_otp_sequence_content_probe(directory) do
    path = Path.join(directory, "shen_otp_sequence_content_probe.erl")

    File.write!(
      path,
      """
      -module(shen_otp_sequence_content_probe).
      -export([sequence_nth_matches/0, sequence_nth_mismatch/0, sequence_out_of_bounds/0,
               sequence_first/1, sequence_first_wrong/1, sequence_requires/1,
               sequence_length_and_first/1, sequence_length/1, sequence_wrong_length/1,
               contract_ascending_index/0, contract_descending_index/0, contract_empty/0,
               contract_zero_step/0, contract_outside/0, contract_wrong_index/0,
               sequence_step_requires/2, sequence_negative_step_requires/2,
               sequence_step_integer_requires/2, sequence_step_quotient/2,
               sequence_step_quotient_reversed/2, sequence_step_wrong/2,
               sequence_nonunit_requires/1, sequence_negative_nonunit_requires/1,
               sequence_integer_requires/1, sequence_two_steps/1, sequence_two_steps_wrong/1,
               sequence_nonunit_length_requires/2, sequence_negative_length_requires/2,
               sequence_nonunit_length/2, sequence_nonunit_wrong/2,
               sequence_big_integer/0, offset_requires/3, offset_negative_requires/3,
               offset_length/3, offset_wrong/3, empty_positive_requires/2,
               empty_negative_requires/2, opposite_empty/2, opposite_wrong/2,
               relation_requires/2, relation_decrement/2, relation_wrong/2, relation_wrong_offset/2,
               relation_nth_requires/2, relation_nth/2, relation_nth_wrong/2,
               nth_witness_requires/2, nth_witness/2, nth_witness_wrong/2, nth_witness_different/2,
               suffix_requires/3, suffix_value/3, suffix_wrong/3, assoc_value/3, assoc_wrong/3,
               segment_closed/0, nth_shift_closed/0]).
      nth_shift_closed() -> lists:nth(1, lists:seq(1, 1, 1)) =:= 1.
      segment_closed() -> lists:seq(1, 1, 1) =:= [1].
      assoc_value(N, V, Tail) ->
        Prefix = lists:seq(1, N, 1),
        lists:append(lists:append(Prefix, [V]), Tail) =:=
          lists:append(Prefix, lists:append([V], Tail)).
      assoc_wrong(N, V, Tail) ->
        Prefix = lists:seq(1, N, 1),
        lists:append(lists:append(Prefix, [V]), Tail) =:=
          lists:append(Prefix, Tail).
      suffix_requires(N, _, _) -> is_integer(N) andalso N >= 1.
      suffix_value(N, V, Tail) ->
        Prefix = lists:seq(1, N, 1),
        lists:nth(N + 1, lists:append(Prefix, [V | Tail])) =:= V.
      suffix_wrong(N, V, Tail) ->
        Prefix = lists:seq(1, N, 1),
        lists:nth(N, lists:append(Prefix, [V | Tail])) =:= V.
      nth_witness_requires(I, Spare) ->
        is_integer(I) andalso I >= 0 andalso is_integer(Spare) andalso Spare >= 0.
      nth_witness(I, Spare) ->
        Values = lists:seq(1, I + Spare + 1, 1),
        lists:nth(I + 1, Values) =:= lists:nth(I + 1, Values).
      nth_witness_wrong(I, Spare) ->
        Values = lists:seq(1, I + Spare + 1, 1),
        lists:nth(I + 1, Values) =/= lists:nth(I + 1, Values).
      nth_witness_different(I, Spare) ->
        Values = lists:seq(1, I + Spare + 1, 1),
        lists:nth(I + 1, Values) =:= lists:nth(I + 2, Values).
      relation_nth_requires(I, Step) ->
        is_integer(I) andalso I >= 1 andalso I =< 2 andalso is_integer(Step) andalso Step > 1.
      relation_nth(I, Step) -> lists:nth(I, lists:seq(Step, 2 * Step, Step)) =:= I * Step.
      relation_nth_wrong(I, Step) -> lists:nth(I, lists:seq(Step, 2 * Step, Step)) =:= (I + 1) * Step.
      relation_requires(A, B) -> is_integer(A) andalso is_integer(B).
      relation_decrement(A, B) -> (A < B) =:= (A - 1 < B - 1).
      relation_wrong(A, B) -> (A < B) =:= (A - 1 >= B - 1).
      relation_wrong_offset(A, B) -> (A < B) =:= (A - 1 < B - 2).
      empty_positive_requires(First, Step) -> is_integer(First) andalso is_integer(Step) andalso Step > 0.
      empty_negative_requires(First, Step) -> is_integer(First) andalso is_integer(Step) andalso Step < 0.
      opposite_empty(First, Step) -> length(lists:seq(First, First - Step, Step)) =:= 0.
      opposite_wrong(First, Step) -> length(lists:seq(First, First - Step, Step)) =:= 1.
      offset_requires(First, Delta, Step) ->
        is_integer(First) andalso is_integer(Delta) andalso Delta >= 0 andalso
          is_integer(Step) andalso Step > 0.
      offset_length(First, Delta, Step) ->
        length(lists:seq(First, First + Delta, Step)) =:= (Delta + Step) div Step.
      offset_negative_requires(First, Delta, Step) ->
        is_integer(First) andalso is_integer(Delta) andalso Delta =< 0 andalso
          is_integer(Step) andalso Step < 0.
      offset_wrong(First, Delta, Step) ->
        length(lists:seq(First, First + Delta, Step)) =:= (Delta + Step) div Step + 1.
      sequence_nonunit_length_requires(N, Step) ->
        is_integer(N) andalso N >= 1 andalso is_integer(Step) andalso Step > 1.
      sequence_negative_length_requires(N, Step) ->
        is_integer(N) andalso N >= 1 andalso is_integer(Step) andalso Step < -1.
      sequence_nonunit_length(N, Step) -> length(lists:seq(Step, N * Step, Step)) =:= N.
      sequence_nonunit_wrong(N, Step) -> length(lists:seq(Step, N * Step, Step)) =:= N + 1.
      sequence_big_integer() ->
        sequence_nonunit_length(2, 100000000000000000000000000000000000000000000000001).
      sequence_nonunit_requires(Step) -> is_integer(Step) andalso Step > 1.
      sequence_negative_nonunit_requires(Step) -> is_integer(Step) andalso Step < -1.
      sequence_integer_requires(Step) -> is_integer(Step).
      sequence_two_steps(Step) -> length(lists:seq(Step, 2 * Step, Step)) =:= 2.
      sequence_two_steps_wrong(Step) -> length(lists:seq(Step, 2 * Step, Step)) =:= 3.
      sequence_step_requires(N, Step) -> is_integer(N) andalso is_integer(Step) andalso Step > 0.
      sequence_negative_step_requires(N, Step) -> is_integer(N) andalso is_integer(Step) andalso Step < 0.
      sequence_step_integer_requires(N, Step) -> is_integer(N) andalso is_integer(Step).
      sequence_step_quotient(N, Step) -> (N * Step) div Step =:= N.
      sequence_step_quotient_reversed(N, Step) -> (Step * N) div Step =:= N.
      sequence_step_wrong(N, Step) -> (N * Step) div Step =:= N + 1.
      sequence_contract(First, Last, Step, Index) ->
        Values = lists:seq(First, Last, Step),
        Count = case Step of 0 -> 1; _ -> (Last - First + Step) div Step end,
        length(Values) =:= Count andalso
          (Index >= Count orelse lists:nth(Index + 1, Values) =:= First + Index * Step).
      contract_ascending_index() -> sequence_contract(-5, 7, 3, 3).
      contract_descending_index() -> sequence_contract(7, -5, -3, 3).
      contract_empty() -> sequence_contract(5, 3, 2, 0).
      contract_zero_step() -> sequence_contract(-3, -3, 0, 0).
      contract_outside() -> sequence_contract(7, -5, -3, 5).
      contract_wrong_index() ->
        First = 7, Last = -5, Step = -3, Index = 3,
        Values = lists:seq(First, Last, Step),
        Count = (Last - First + Step) div Step,
        length(Values) =:= Count andalso
          (Index >= Count orelse lists:nth(Index + 1, Values) =:= First + (Index - 1) * Step).
      sequence_nth_matches() -> lists:nth(1, lists:seq(1, 2, 1)) =:= 1.
      sequence_nth_mismatch() -> lists:nth(1, lists:seq(1, 2, 1)) =:= 2.
      sequence_first(N) -> lists:nth(1, lists:seq(1, N, 1)) =:= 1.
      sequence_length(N) -> length(lists:seq(1, N, 1)) =:= N.
      sequence_length_and_first(N) ->
        Values = lists:seq(1, N, 1),
        length(Values) =:= N andalso lists:nth(1, Values) =:= 1.
      sequence_wrong_length(N) ->
        Values = lists:seq(1, N, 1),
        length(Values) =:= N + 1 andalso lists:nth(1, Values) =:= 1.
      sequence_first_wrong(N) -> lists:nth(1, lists:seq(1, N, 1)) =:= 2.
      sequence_requires(N) -> is_integer(N) andalso N >= 1.
      sequence_out_of_bounds() ->
        try lists:nth(3, lists:seq(1, 2, 1)) of
          _ -> false
        catch
          error:function_clause -> true
        end.
      """
    )

    case :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors]) do
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile OTP sequence content probe: #{inspect(other)}")
    end
  end
end
