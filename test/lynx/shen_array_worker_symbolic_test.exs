defmodule Lynx.ShenArrayWorkerSymbolicTest do
  use ExUnit.Case, async: false
  import Bitwise

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end
  if System.otp_release() != "29" do
    @moduletag skip: "scratch worker bridge targets OTP 29 private functions"
  end

  defp check_path(_index, depth, current, cache) when depth <= 0, do: current === cache
  defp check_path(index, depth, current, cache) when is_tuple(current) and tuple_size(current) == 16 do
    slot = (index >>> depth &&& 15) + 1
    Enum.all?(1..16, fn i -> i == slot or elem(current, i - 1) === [] end) and
      check_path(index, depth - 4, elem(current, slot - 1), cache)
  end
  defp check_path(_, _, _, _), do: false

  @tag :tmp_dir
  test "actual OTP workers retain their bodies and symbolic guards remain open", context do
    {:ok, {:array, [abstract_code: {:raw_abstract_v1, forms}]}} =
      :beam_lib.chunks(:code.which(:array), [:abstract_code])

    # Retain OTP's actual worker bodies; make the two private functions visible
    # to the scratch law module without modifying the installed OTP module.
    forms =
      Enum.flat_map(forms, fn
        {:attribute, line, :module, :array} ->
          [{:attribute, line, :module, :shen_otp_array_workers},
           {:attribute, line, :export, [{:grow_1, 3}, {:set_leaf_1, 3}, {:get_leaf, 4}]}]
        form -> [form]
      end)

    {:ok, :shen_otp_array_workers, worker_beam, _} =
      :compile.forms(forms, [:binary, :debug_info, :return_errors, :return_warnings])

    {:ok, {:shen_otp_array_workers, [abstract_code: {:raw_abstract_v1, rebuilt}]}} =
      :beam_lib.chunks(worker_beam, [:abstract_code])

    for {name, arity} <- [grow_1: 3, set_leaf_1: 3, get_leaf: 4] do
      worker = fn forms ->
        Enum.find(forms, fn
          {:function, _, ^name, ^arity, _} -> true
          _ -> false
        end)
      end
      assert worker.(forms) != nil
      assert worker.(forms) == worker.(rebuilt)
    end

    worker_path = Path.join(context.tmp_dir, "shen_otp_array_workers.beam")
    File.write!(worker_path, worker_beam)
    {:module, :shen_otp_array_workers} =
      :code.load_binary(:shen_otp_array_workers, String.to_charlist(worker_path), worker_beam)

    on_exit(fn ->
      :code.purge(:shen_otp_array_workers)
      :code.delete(:shen_otp_array_workers)
    end)

    for depth <- [0, 4, 8, 16, 32, 64, 128, 256] do
      index = -12_345_678
      cache = {:arbitrary, depth}
      {microseconds, tree} =
        :timer.tc(fn -> apply(:shen_otp_array_workers, :set_leaf_1, [index, depth, cache]) end)
      assert check_path(index, depth, tree, cache)
      if System.get_env("LYNX_ARRAY_BENCH") == "1" do
        IO.puts("set_leaf_1 bits=#{depth} elapsed_us=#{microseconds}")
      end
    end
    tree = apply(:shen_otp_array_workers, :set_leaf_1, [15, 4, :leaf])
    assert apply(:shen_otp_array_workers, :get_leaf, [15, 4, tree, :missing]) === :leaf
    refute apply(:shen_otp_array_workers, :get_leaf, [16, 4, tree, :missing]) === :leaf

    source = """
    -module(shen_array_worker_symbolic).
    -export([guard/3, base/3, wrong/3, leaf_base/3, leaf_wrong/3,
             leaf_guard/3, leaf_direct/3, leaf_direct_wrong/3,
             step_guard/3, step/3, step_wrong/3, range_guard/3, range/3, range_wrong/3,
             radix_get/3, radix_untouched/3, radix_wrong/3, witness/0,
             composed/4, composed_wrong/4, positive/4,
             nonempty/4, base_roundtrip/4, base_wrong/4, empty_base/4, empty_wrong/4,
             outer/5]).
    witness() ->
      shen_otp_array_workers:set_leaf_1(0, 0, true) =:= true andalso
      shen_otp_array_workers:get_leaf(0, 0, true, false) =:= true andalso
      positive(0, 1, true, false) andalso composed(0, 0, true, false) andalso
      composed_wrong(0, 0, true, false) andalso outer(0, 4, true, false, true) andalso
      nonempty(0, 0, true, false).
    positive(_, S, _, _) -> S > 0.
    outer(I, S, C, D, R) ->
      Slot = ((I bsr S) band 15) + 1,
      T = setelement(Slot, {[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]}, R),
      shen_otp_array_workers:get_leaf(I, S, T, D) =:= C.
    nonempty(_, _, C, _) -> C =/= [].
    base_roundtrip(I, _, C, D) ->
      T = shen_otp_array_workers:set_leaf_1(I, 0, C),
      shen_otp_array_workers:get_leaf(I, 0, T, D) =:= C.
    base_wrong(I, _, C, D) ->
      T = shen_otp_array_workers:set_leaf_1(I, 0, C),
      shen_otp_array_workers:get_leaf(I, 0, T, D) =:= D.
    empty_base(I, _, _, D) ->
      shen_otp_array_workers:get_leaf(I, 0, [], D) =:= erlang:make_tuple(16, D).
    empty_wrong(I, _, _, D) ->
      shen_otp_array_workers:get_leaf(I, 0, [], D) =:= [].
    composed(I, S, C, D) ->
      T = shen_otp_array_workers:set_leaf_1(I, S, C),
      shen_otp_array_workers:get_leaf(I, S, T, D) =:= C.
    composed_wrong(I, S, C, D) ->
      T = shen_otp_array_workers:set_leaf_1(I, S, C),
      shen_otp_array_workers:get_leaf(I + 1, S, T, D) =:= C.
    guard(I, S, _) -> I < (1 bsl (S + 4)).
    base(I, S, Tree) ->
      shen_otp_array_workers:grow_1(I, Tree, S) =:= {Tree, S}.
    wrong(I, S, Tree) ->
      shen_otp_array_workers:grow_1(I, Tree, S) =:= {Tree, S + 4}.
    leaf_base(I, S, Tree) when is_integer(S), S =< 0 ->
      shen_otp_array_workers:set_leaf_1(I, S, Tree) =:= Tree;
    leaf_base(_, _, _) -> true.
    leaf_wrong(I, S, Tree) when is_integer(S), S =< 0 ->
      shen_otp_array_workers:set_leaf_1(I, S, Tree) =:= {Tree};
    leaf_wrong(_, _, _) -> true.
    leaf_guard(_, S, _) -> is_integer(S) andalso S =< 0.
    leaf_direct(I, S, Tree) ->
      shen_otp_array_workers:set_leaf_1(I, S, Tree) =:= Tree.
    leaf_direct_wrong(I, S, Tree) ->
      shen_otp_array_workers:set_leaf_1(I, S, Tree) =:= {Tree}.
    step_guard(I, S, _) -> is_integer(I) andalso is_integer(S) andalso S > 0.
    range_guard(I, S, _) -> is_integer(I) andalso is_integer(S) andalso S > 0.
    range(I, S, _) ->
      Digit = (I bsr S) band 15,
      Digit >= 0 andalso Digit < 16.
    range_wrong(I, S, _) ->
      Digit = (I bsr S) band 15,
      Digit >= 0 andalso Digit < 15.
    radix_get(I, S, Value) ->
      Slot = ((I bsr S) band 15) + 1,
      T = {a,a,a,a,a,a,a,a,a,a,a,a,a,a,a,a,untouched},
      element(Slot, setelement(Slot, T, Value)) =:= Value.
    radix_untouched(I, S, Value) ->
      Slot = ((I bsr S) band 15) + 1,
      T = {a,a,a,a,a,a,a,a,a,a,a,a,a,a,a,a,untouched},
      element(17, setelement(Slot, T, Value)) =:= untouched.
    radix_wrong(I, S, Value) ->
      Slot = ((I bsr S) band 15) + 1,
      T = {a,a,a,a,a,a,a,a,a,a,a,a,a,a,a,a,untouched},
      element(Slot, setelement(Slot, T, Value)) =:= untouched.
    step(I, S, Tree) ->
      Child = shen_otp_array_workers:set_leaf_1(I, S - 4, Tree),
      Digit = (I bsr S) band 15,
      Expected = setelement(Digit + 1,
        {[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]}, Child),
      shen_otp_array_workers:set_leaf_1(I, S, Tree) =:= Expected.
    step_wrong(I, S, Tree) ->
      Child = shen_otp_array_workers:set_leaf_1(I, S - 4, Tree),
      Digit = (I bsr S) band 15,
      Expected = setelement(Digit + 2,
        {[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]}, Child),
      shen_otp_array_workers:set_leaf_1(I, S, Tree) =:= Expected.
    """
    path = Path.join(context.tmp_dir, "shen_array_worker_symbolic.erl")
    File.write!(path, source)
    {:ok, _, beam, _} =
      :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors, :return_warnings])

    law = fn name ->
      %{
        name: {name, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:tree)]},
        requires: :guard,
        ensures: name,
        proof: "(normalize)"
      }
    end
    reports = Lynx.verify(beam, [law.(:base)], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    reports = Lynx.verify(beam, [law.(:wrong)], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    leaf = fn name ->
      %{
        name: {name, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:tree)]},
        ensures: name,
        proof: ~s|(cases-integer "s" (returns (cases-integer-bound "s" "1" (evaluate) (evaluate))) (normalize))|
      }
    end
    reports = Lynx.verify(beam, [leaf.(:leaf_base)], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    reports = Lynx.verify(beam, [leaf.(:leaf_wrong)], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    direct = %{
      name: {:leaf_direct, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:tree)]},
      requires: :leaf_guard,
      ensures: :leaf_direct,
      proof: ~s|(cases-integer "s" (cases-integer-bound "s" "1" (normalize) (vacuous)) (vacuous))|
    }
    reports = Lynx.verify(beam, [direct], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    direct_wrong = %{
      direct
      | name: {:leaf_direct_wrong, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:tree)]},
        ensures: :leaf_direct_wrong
    }
    reports = Lynx.verify(beam, [direct_wrong], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    range = %{
      name: {:range, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:tree)]},
      requires: :range_guard,
      ensures: :range,
      proof: ~s|(cases-integer "i" (cases-integer "s" (cases-integer-bound "s" "1" (vacuous) (normalize)) (vacuous)) (vacuous))|
    }
    reports = Lynx.verify(beam, [range], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    range_wrong = %{range | name: {:range_wrong, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:tree)]}, ensures: :range_wrong}
    reports = Lynx.verify(beam, [range_wrong], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    for function <- [:radix_get, :radix_untouched] do
      property = %{
        name: {function, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:tree)]},
        requires: :range_guard,
        ensures: function,
        proof: range.proof
      }
      reports = Lynx.verify(beam, [property], backend: :shen, cache: false)
      assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    end
    wrong_slot = %{
      name: {:radix_wrong, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:tree)]},
      requires: :range_guard,
      ensures: :radix_wrong,
      proof: range.proof
    }
    reports = Lynx.verify(beam, [wrong_slot], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    for {name, requirement} <- [step: :step_guard, step_wrong: :step_guard] do
      obligation = %{
        name: {name, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:tree)]},
        requires: requirement,
        ensures: name,
        proof: "(normalize)"
      }
      reports = Lynx.verify(beam, [obligation], backend: :shen, cache: false)
      assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    end

    prior = ~s|(returns "Erlang.shen_otp_array_workers" "set_leaf_1" ((ev-var "i0") (ev-add (ev-var "s0") (ev-int "-4")) (ev-var "c0")) (ev-var "r0"))|
    generic_prior = ~s|(returns "Erlang.shen_otp_array_workers" "set_leaf_1" ((ev-var "I") (ev-add (ev-var "S") (ev-int "-4")) (ev-var "C")) (ev-var "R"))|
    generic_result = ~s|(exists "out" (returns "Erlang.shen_otp_array_workers" "set_leaf_1" ((ev-var "I") (ev-var "S") (ev-var "C")) (ev-var "out")))|
    prop = ~s|(forall-integer "I" (forall-integer "S" (forall "C" (forall "R" (implies #{generic_prior} #{generic_result})))))|
    proof = """
    (returns
      (with-aux #{prop}
        (forall-integer-intro "i0" (forall-integer-intro "s0"
          (forall-intro "c0" (forall-intro "r0" (intro
            (cases-integer-bound "s0" "1"
              (exists-evaluate)
              (with-fact #{prior} (hypothesis) (exists-evaluate))))))))
        (evaluate)))
    """
    witness = %{name: {:witness, []}, ensures: :witness, proof: proof}
    reports = Lynx.verify(beam, [witness], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    false_fact = String.replace(prior, ~s|(ev-int "-4")|, ~s|(ev-int "-8")|)
    false_proof = String.replace(proof, "(with-fact #{prior}", "(with-fact #{false_fact}")
    reports = Lynx.verify(beam, [%{witness | proof: false_proof}], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    worker = "Erlang.shen_otp_array_workers"
    ret = fn i, s, c, r ->
      ~s|(returns "#{worker}" "set_leaf_1" (#{i} #{s} #{c}) #{r})|
    end
    v = fn name -> ~s|(ev-var "#{name}")| end
    shifted = ~s|(ev-add #{v.("n")} (ev-int "-4"))|
    child = ret.(v.("i0"), shifted, v.("c0"), v.("out"))
    child_exists = ~s|(exists "out" #{child})|
    ih_body = ~s|(forall "C" (exists "out" #{ret.(v.("i0"), shifted, v.("C"), v.("out"))}))|
    ih_all = ~s|(forall-integer "I" (forall "C" (exists "out" #{ret.(v.("I"), shifted, v.("C"), v.("out"))})))|
    all = ~s|(forall-nonnegative-integer "S" (forall-integer "I" (forall "C" (exists "out" #{ret.(v.("I"), v.("S"), v.("C"), v.("out"))}))))|
    induction = """
    (returns
      (with-aux #{all}
        (induct-nonnegative-integer "n"
            (forall-integer-intro "i0" (forall-intro "c0" (exists-evaluate)))
            (forall-integer-intro "i0" (forall-intro "c0"
              (cases-integer-bound "n" "4"
                (exists-evaluate)
                (exists-elim #{child_exists} "r0"
                  (forall-elim #{ih_body} #{v.("c0")}
                    (forall-integer-elim #{ih_all} #{v.("i0")}
                      (use-induction-hypothesis #{shifted})))
                  (with-fact #{ret.(v.("i0"), shifted, v.("c0"), v.("r0"))}
                    (hypothesis) (exists-evaluate)))))))
        (evaluate)))
    """
    reports = Lynx.verify(beam, [%{witness | proof: induction}], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    wrong_index = ~s|(ev-add #{v.("n")} (ev-int "-3"))|
    wrong_induction = String.replace(induction, "(use-induction-hypothesis #{shifted})",
      "(use-induction-hypothesis #{wrong_index})")
    reports = Lynx.verify(beam, [%{witness | proof: wrong_induction}], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    four = fn x -> ~s|(ev-add #{x} (ev-add #{x} (ev-add #{x} #{x})))| end
    previous = ~s|(ev-add #{v.("K")} (ev-int "-1"))|
    left_depth = four.(previous)
    right_depth = ~s|(ev-add #{four.(v.("K"))} (ev-int "-4"))|
    prior_stride = ret.(v.("I"), left_depth, v.("C"), v.("R"))
    next_stride = ret.(v.("I"), right_depth, v.("C"), v.("R"))
    stride = ~s|(forall-integer "K" (forall-integer "I" (forall "C" (forall "R" (implies #{prior_stride} #{next_stride})))))|
    stride_proof = """
    (returns (with-aux #{stride}
      (forall-integer-intro "k0" (forall-integer-intro "i0"
       (forall-intro "c0" (forall-intro "r0" (intro (normalize-return (hypothesis)))))))
      (evaluate)))
    """
    reports = Lynx.verify(beam, [%{witness | proof: stride_proof}], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong_stride = String.replace(stride_proof, ~s|(ev-int "-4")|, ~s|(ev-int "-3")|)
    reports = Lynx.verify(beam, [%{witness | proof: wrong_stride}], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    get = fn i, s, c, d, r ->
      ~s|(returns "#{worker}" "get_leaf" (#{i} #{s} #{c} #{d}) #{r})|
    end
    ne = fn i, c, d ->
      ~s|(returns "Erlang.shen_array_worker_symbolic" "nonempty" (#{i} (ev-int "0") #{c} #{d}) (ev-atom "true"))|
    end
    linked = fn k, i, c, d ->
      dep = four.(k)
      ~s|(exists "H" (and #{ret.(i, dep, c, v.("H"))} #{get.(i, dep, v.("H"), d, c)}))|
    end
    body = ~s|(forall-integer "I" (forall "C" (forall "D" (implies #{ne.(v.("I"), v.("C"), v.("D"))} #{linked.(v.("K"), v.("I"), v.("C"), v.("D"))}))))|
    joint = ~s|(forall-nonnegative-integer "K" #{body})|
    prev = ~s|(ev-add #{v.("k0")} (ev-int "-1"))|
    pdep = four.(prev)
    ih0 = String.replace(body, ~s|(ev-var "K")|, prev)
    ih1 = ~s|(forall "C" (forall "D" (implies #{ne.(v.("i0"), v.("C"), v.("D"))} #{linked.(prev, v.("i0"), v.("C"), v.("D"))})))|
    ih2 = ~s|(forall "D" (implies #{ne.(v.("i0"), v.("c0"), v.("D"))} #{linked.(prev, v.("i0"), v.("c0"), v.("D"))}))|
    previous_link = linked.(prev, v.("i0"), v.("c0"), v.("d0"))
    child_set = ret.(v.("i0"), pdep, v.("c0"), v.("hp"))
    child_get = get.(v.("i0"), pdep, v.("hp"), v.("d0"), v.("c0"))
    actual_depth = ~s|(ev-add #{v.("k0")} (ev-add #{v.("k0")} (ev-add #{v.("k0")} (ev-add #{v.("k0")} (ev-int "-4")))))|
    actual_set = ret.(v.("i0"), actual_depth, v.("c0"), v.("hp"))
    actual_get = get.(v.("i0"), actual_depth, v.("hp"), v.("d0"), v.("c0"))
    joint_proof = """
    (returns (with-aux #{joint}
      (induct-nonnegative-integer "k0"
        (forall-integer-intro "i0" (induct-list "head0" "tail0"
          (forall-intro "d0" (vacuous))
          (forall-intro "d0" (intro (exists-pair-evaluate)))
          (forall-intro "d0" (intro (exists-pair-evaluate)))))
        (forall-integer-intro "i0" (forall-intro "c0" (forall-intro "d0" (intro
          (exists-elim #{previous_link} "hp"
            (apply #{ne.(v.("i0"), v.("c0"), v.("d0"))}
              (forall-elim #{ih2} #{v.("d0")}
                (forall-elim #{ih1} #{v.("c0")}
                  (forall-integer-elim #{ih0} #{v.("i0")}
                    (use-induction-hypothesis #{prev}))))
              (hypothesis))
            (and-elim #{child_set} #{child_get} (hypothesis)
              (with-fact #{actual_set} (normalize-return (hypothesis))
                (with-fact #{actual_get} (normalize-return (hypothesis))
                  (exists-pair-evaluate))))))))))
      (evaluate)))
    """
    zero = ~s|(ev-int "0")|
    concrete_link = linked.(zero, zero, ~s|(ev-atom "true")|, ~s|(ev-atom "false")|)
    concrete_proof = ~s|(returns (with-aux (forall "unused" #{concrete_link}) (forall-intro "z0" (exists-pair-evaluate)) (evaluate)))|
    reports = Lynx.verify(beam, [%{witness | proof: concrete_proof}], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    base_joint = ~s|(forall-integer "I" (forall "C" (forall "D" (implies #{ne.(v.("I"), v.("C"), v.("D"))} #{linked.(zero, v.("I"), v.("C"), v.("D"))}))))|
    base_joint_proof = """
    (returns (with-aux #{base_joint}
      (forall-integer-intro "i0" (induct-list "head0" "tail0"
        (forall-intro "d0" (vacuous))
        (forall-intro "d0" (intro (exists-pair-evaluate)))
        (forall-intro "d0" (intro (exists-pair-evaluate)))))
      (evaluate)))
    """
    reports = Lynx.verify(beam, [%{witness | proof: base_joint_proof}], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    reports = Lynx.verify(beam, [%{witness | proof: joint_proof}], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong_joint = String.replace(joint_proof, "(use-induction-hypothesis #{prev})",
      ~s|(use-induction-hypothesis (ev-add (ev-var "k0") (ev-int "-2")))|)
    reports = Lynx.verify(beam, [%{witness | proof: wrong_joint}], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    correct_get = get.(v.("I"), four.(v.("K")), v.("H"), v.("D"), v.("C"))
    wrong_get = get.(v.("I"), four.(v.("K")), v.("H"), v.("D"), v.("D"))
    wrong_joint_statement = String.replace(joint, correct_get, wrong_get)
    refute wrong_joint_statement == joint
    wrong_joint_proof = String.replace(joint_proof, joint, wrong_joint_statement)
    reports = Lynx.verify(beam, [%{witness | proof: wrong_joint_proof}], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    positive = fn i, s, c, d -> ~s|(returns "Erlang.shen_array_worker_symbolic" "positive" (#{i} #{s} #{c} #{d}) (ev-atom "true"))| end
    compose = fn i, s, c, d ->
      ~s|(returns "Erlang.shen_array_worker_symbolic" "composed" (#{i} #{s} #{c} #{d}) (ev-atom "true"))|
    end
    minus4 = fn x -> ~s|(ev-add #{x} (ev-int "-4"))| end
    cprior = ret.(v.("I"), minus4.(v.("S")), v.("C"), v.("R"))
    gprior = get.(v.("I"), minus4.(v.("S")), v.("R"), v.("D"), v.("C"))
    composition = ~s|(forall-integer "S" (forall-integer "I" (forall "C" (forall "D" (forall "R" (implies #{positive.(v.("I"), v.("S"), v.("C"), v.("D"))} (implies #{cprior} (implies #{gprior} #{compose.(v.("I"), v.("S"), v.("C"), v.("D"))}))))))))|
    current_c = ret.(v.("i0"), minus4.(v.("s0")), v.("c0"), v.("r0"))
    current_g = get.(v.("i0"), minus4.(v.("s0")), v.("r0"), v.("d0"), v.("c0"))
    scoped = ~s|(forall-integer "S" (forall-integer "I" (forall "C" (forall "D" (forall "R" (implies #{cprior} (implies #{gprior} #{gprior})))))))|
    scoped_proof = """
    (returns (with-aux #{scoped}
      (forall-integer-intro "s0" (forall-integer-intro "i0"
       (forall-intro "c0" (forall-intro "d0" (forall-intro "r0"
        (intro (intro (hypothesis))))))))
      (evaluate)))
    """
    reports = Lynx.verify(beam, [%{witness | proof: scoped_proof}], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    same_call_r = ret.(v.("I"), v.("S"), v.("C"), v.("R"))
    same_call_a = ret.(v.("I"), v.("S"), v.("C"), v.("A"))
    read_r = get.(v.("I"), v.("S"), v.("R"), v.("D"), v.("C"))
    read_a = get.(v.("I"), v.("S"), v.("A"), v.("D"), v.("C"))
    deterministic = ~s|(forall-integer "S" (forall-integer "I" (forall "C" (forall "D" (forall "R" (forall "A" (implies #{same_call_r} (implies #{same_call_a} (implies #{read_r} #{read_a})))))))))|
    renamed_read = get.(v.("i0"), v.("s0"), v.("r0"), v.("d0"), v.("c0"))
    deterministic_proof = """
    (returns (with-aux #{deterministic}
      (forall-integer-intro "s0" (forall-integer-intro "i0"
       (forall-intro "c0" (forall-intro "d0" (forall-intro "r0" (forall-intro "a0"
        (intro (intro (intro
          (deterministic-return "#{worker}" "set_leaf_1"
            (#{v.("i0")} #{v.("s0")} #{v.("c0")}) "r0" #{v.("a0")} #{renamed_read}
            (hypothesis) (hypothesis) (hypothesis)))))))))))
      (evaluate)))
    """
    reports = Lynx.verify(beam, [%{witness | proof: deterministic_proof}], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong_deterministic = String.replace(deterministic_proof,
      ~s|(deterministic-return "#{worker}" "set_leaf_1"|,
      ~s|(deterministic-return "#{worker}" "get_leaf"|)
    reports = Lynx.verify(beam, [%{witness | proof: wrong_deterministic}], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    wrong_value = String.replace(deterministic_proof, ~s|"r0" (ev-var "a0")|,
      ~s|"r0" (ev-var "d0")|)
    reports = Lynx.verify(beam, [%{witness | proof: wrong_value}], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    circular = String.replace(deterministic_proof, ~s|"r0" (ev-var "a0")|,
      ~s|"c0" (ev-var "a0")|)
    reports = Lynx.verify(beam, [%{witness | proof: circular}], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    outer_result = ~s|(returns "Erlang.shen_array_worker_symbolic" "outer" (#{v.("I")} #{v.("S")} #{v.("C")} #{v.("D")} #{v.("R")}) (ev-atom "true"))|
    outer_prop = String.replace(composition, compose.(v.("I"), v.("S"), v.("C"), v.("D")), outer_result)
    outer_proof = """
    (returns (with-aux #{outer_prop}
      (forall-integer-intro "s0" (forall-integer-intro "i0"
       (forall-intro "c0" (forall-intro "d0" (forall-intro "r0"
        (cases-integer-bound "s0" "1" (vacuous)
         (intro (intro (intro (with-fact #{current_g} (hypothesis) (evaluate)))))))))))
      (evaluate)))
    """
    reports = Lynx.verify(beam, [%{witness | proof: outer_proof}], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    comp_proof = """
    (returns (with-aux #{composition}
      (forall-integer-intro "s0" (forall-integer-intro "i0"
       (forall-intro "c0" (forall-intro "d0" (forall-intro "r0"
        (cases-integer-bound "s0" "1"
         (vacuous)
         (intro (intro (intro
          (with-fact #{current_c} (hypothesis)
           (with-fact #{current_g} (hypothesis) (evaluate))))))))))))
      (evaluate)))
    """
    reports = Lynx.verify(beam, [%{witness | proof: comp_proof}], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    wrong_comp_proof = String.replace(comp_proof, ~s|"composed"|, ~s|"composed_wrong"|)
    reports = Lynx.verify(beam, [%{witness | proof: wrong_comp_proof}], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    base_law = fn name ->
      %{
        name: {name, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:c), Lynx.var(:d)]},
        requires: :nonempty,
        ensures: name,
        proof: ~s|(cases-list "c" "head" "tail" (vacuous) (normalize) (normalize))|
      }
    end
    reports = Lynx.verify(beam, [base_law.(:base_roundtrip)], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    reports = Lynx.verify(beam, [base_law.(:base_wrong)], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    for {name, expected} <- [empty_base: :ok, empty_wrong: :error] do
      law = %{
        name: {name, [Lynx.var(:i), Lynx.var(:s), Lynx.var(:c), Lynx.var(:d)]},
        ensures: name,
        proof: "(normalize)"
      }
      reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
      assert reports != [] and Enum.all?(reports, &(&1.status == expected)),
             inspect(reports, pretty: true)
    end
  end
end
