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

  @tag :tmp_dir
  test "a quantified accumulator invariant proves a pinned OTP lists sequence returns", context do
    {_module, beam} = compile_otp_sequence_probe(context.tmp_dir)

    # The 4,004-element call exceeds the evaluator-only fuel bound; this proof
    # must instantiate the checked seq_loop invariant to finish.
    invariant = seq_loop_invariant()
    induction = seq_loop_induction(invariant)

    proof =
      seq_loop_proof(invariant, induction, ~s|(ev-int "4004")|, ~s|(ev-int "4004")|, ~s|(ev-nil)|)

    law = %{name: {:sequence_completes, []}, ensures: :sequence_completes, proof: proof}

    opts = [
      backend: :shen,
      cache: false,
      debug_dir: Path.join(context.tmp_dir, "seq-loop-evidence")
    ]

    reports = Lynx.verify(beam, [law], opts)

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    wrong_index =
      seq_loop_proof(invariant, induction, ~s|(ev-int "-1")|, ~s|(ev-int "4004")|, ~s|(ev-nil)|)

    wrong_accumulator =
      seq_loop_proof(invariant, induction, ~s|(ev-int "4004")|, ~s|(ev-int "4003")|, ~s|(ev-nil)|)

    for {invalid, suffix} <- [
          {~s|(returns (evaluate))|, "direct-evaluation"},
          {wrong_index, "wrong-index"},
          {wrong_accumulator, "wrong-accumulator"}
        ] do
      invalid_opts = Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, suffix))
      reports = Lynx.verify(beam, [%{law | proof: invalid}], invalid_opts)
      assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    end
  end

  @tag :tmp_dir
  test "a typed OTP accumulator invariant supports exact nth and bounds cases", context do
    {_module, beam} = compile_otp_sequence_content_probe(context.tmp_dir)

    # OTP 29 raises error:function_clause when lists:nth/2 is out of bounds.
    proof = seq_loop_two_content_proof(~s|(ev-int "2")|, seq_list_1_to_2())

    opts = [
      backend: :shen,
      cache: false,
      debug_dir: Path.join(context.tmp_dir, "sequence-content")
    ]

    for name <- [:sequence_nth_matches, :sequence_out_of_bounds] do
      law = %{name: {name, []}, ensures: name, proof: proof}
      reports = Lynx.verify(beam, [law], opts)
      assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    end

    mismatch = %{
      name: {:sequence_nth_mismatch, []},
      ensures: :sequence_nth_mismatch,
      proof: proof
    }

    reports =
      Lynx.verify(
        beam,
        [mismatch],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "mismatch"))
      )

    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    wrong_contents = %{
      name: {:sequence_nth_matches, []},
      ensures: :sequence_nth_matches,
      proof: seq_loop_two_content_proof(~s|(ev-int "2")|, seq_list_1_to_2_but_wrong())
    }

    reports =
      Lynx.verify(
        beam,
        [wrong_contents],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "wrong-contents"))
      )

    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    wrong_type = %{
      name: {:sequence_nth_matches, []},
      ensures: :sequence_nth_matches,
      proof: seq_loop_two_content_proof(~s|(ev-atom "not_an_integer")|, seq_list_1_to_2())
    }

    reports =
      Lynx.verify(
        beam,
        [wrong_type],
        Keyword.put(opts, :debug_dir, Path.join(context.tmp_dir, "wrong-type"))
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

  defp seq_loop_invariant do
    body = seq_loop_exists(~s|(ev-var "n")|, ~s|(ev-var "x")|, ~s|(ev-var "tail")|)
    tail = ~s|(forall "tail" #{body})|
    integer_x = ~s|(forall-integer "x" #{tail})|
    ~s|(forall-nonnegative-integer "n" #{integer_x})|
  end

  defp seq_loop_exists(n, x, tail) do
    returned = seq_loop_returns(n, x, tail, ~s|(ev-var "result")|)
    ~s|(exists "result" #{returned})|
  end

  defp seq_loop_returns(n, x, tail, result) do
    ~s|(returns "Erlang.lists" "seq_loop" (#{n} #{x} (ev-int "1") #{tail}) #{result})|
  end

  defp seq_loop_two_content_proof(x, result) do
    invariant = seq_loop_two_content_invariant()

    invariant_proof =
      ~s|(forall-integer-intro "typed_x" (forall-intro "typed_tail" (evaluate-known)))|

    args = ~s|(#{x} (ev-nil))|
    fact = seq_loop_returns(~s|(ev-int "2")|, x, ~s|(ev-nil)|, result)

    ~s|(returns (with-aux #{invariant} #{invariant_proof}
      (with-fact #{fact} (forall-elim-many #{invariant} #{args} (hypothesis)) (evaluate))))|
  end

  defp seq_loop_two_content_invariant do
    body =
      seq_loop_returns(
        ~s|(ev-int "2")|,
        ~s|(ev-var "x")|,
        ~s|(ev-var "tail")|,
        ~s|(ev-cons (ev-add (ev-var "x") (ev-int "-1")) (ev-cons (ev-var "x") (ev-var "tail")))|
      )

    ~s|(forall-integer "x" (forall "tail" #{body}))|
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

  defp seq_list_1_to_2_but_wrong do
    ~s|(ev-cons (ev-int "1") (ev-cons (ev-int "3") (ev-nil)))|
  end

  defp seq_list_1_to_2 do
    ~s|(ev-cons (ev-int "1") (ev-cons (ev-int "2") (ev-nil)))|
  end

  defp seq_loop_tail_forall(n, x) do
    exists = seq_loop_exists(n, x, ~s|(ev-var "tail")|)
    ~s|(forall "tail" #{exists})|
  end

  defp seq_loop_x_forall(n) do
    ~s|(forall-integer "x" #{seq_loop_tail_forall(n, ~s|(ev-var "x")|)})|
  end

  defp seq_loop_branch(invariant, n, x, tail) do
    ih_n = ~s|(forall-nonnegative-integer-elim #{invariant} #{n} (hypothesis))|
    ih_x = ~s|(forall-integer-elim #{seq_loop_x_forall(n)} #{x} #{ih_n})|
    ih_tail = ~s|(forall-elim #{seq_loop_tail_forall(n, x)} #{tail} #{ih_x})|
    exists = seq_loop_exists(n, x, tail)
    fact = seq_loop_returns(n, x, tail, ~s|(ev-var "sequence_result")|)

    next =
      ~s|(with-fact #{fact} (hypothesis) (exists-evaluate))|

    ~s|(exists-elim #{exists} "sequence_result" #{ih_tail} #{next})|
  end

  defp seq_loop_proof(invariant, induction, n, x, tail) do
    application = seq_loop_application(invariant, n, x, tail)
    ~s|(returns (with-aux #{invariant} #{induction} #{application}))|
  end

  defp seq_loop_application(invariant, n, x, tail) do
    exists = seq_loop_exists(n, x, tail)
    fact = seq_loop_returns(n, x, tail, ~s|(ev-var "sequence_result")|)
    values = ~s|(#{n} #{x} #{tail})|

    ~s|(exists-elim #{exists} "sequence_result"
      (forall-elim-many #{invariant} #{values} (hypothesis))
      (with-fact #{fact} (hypothesis) (evaluate)))|
  end

  defp seq_loop_induction(invariant) do
    zero = ~s|(forall-integer-intro "base_x" (forall-intro "base_tail" (exists-evaluate)))|
    one = zero
    n2 = ~s|(ev-add (ev-var "k") (ev-int "-2"))|
    x2 = ~s|(ev-add (ev-var "step_x") (ev-int "-2"))|

    tail2 =
      ~s|(ev-cons (ev-add (ev-var "step_x") (ev-int "-1")) (ev-cons (ev-var "step_x") (ev-var "step_tail")))|

    n4 = ~s|(ev-add (ev-var "k") (ev-int "-4"))|
    x4 = ~s|(ev-add (ev-var "step_x") (ev-int "-4"))|

    tail4 =
      ~s|(ev-cons (ev-add (ev-var "step_x") (ev-int "-3")) (ev-cons (ev-add (ev-var "step_x") (ev-int "-2")) (ev-cons (ev-add (ev-var "step_x") (ev-int "-1")) (ev-cons (ev-var "step_x") (ev-var "step_tail")))))|

    branch2 = seq_loop_branch(invariant, n2, x2, tail2)
    branch4 = seq_loop_branch(invariant, n4, x4, tail4)

    step =
      ~s|(forall-integer-intro "step_x" (forall-intro "step_tail" (cases-integer-bound "k" "4" #{branch2} #{branch4})))|

    ~s|(induct-nonnegative-integer-from-two "k" #{zero} #{one} #{step})|
  end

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

  defp compile_otp_sequence_probe(directory) do
    path = Path.join(directory, "shen_otp_sequence_probe.erl")

    File.write!(
      path,
      """
      -module(shen_otp_sequence_probe).
      -export([sequence_completes/0]).
      sequence_completes() -> lists:seq(1, 4004, 1), true.
      """
    )

    case :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors]) do
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile OTP sequence probe: #{inspect(other)}")
    end
  end

  defp compile_otp_sequence_content_probe(directory) do
    path = Path.join(directory, "shen_otp_sequence_content_probe.erl")

    File.write!(
      path,
      """
      -module(shen_otp_sequence_content_probe).
      -export([sequence_nth_matches/0, sequence_nth_mismatch/0, sequence_out_of_bounds/0,
               sequence_first/1, sequence_first_wrong/1, sequence_requires/1]).
      sequence_nth_matches() -> lists:nth(1, lists:seq(1, 2, 1)) =:= 1.
      sequence_nth_mismatch() -> lists:nth(1, lists:seq(1, 2, 1)) =:= 2.
      sequence_first(N) -> lists:nth(1, lists:seq(1, N, 1)) =:= 1.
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
