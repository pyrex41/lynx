defmodule Lynx.ShenArrayPathSymbolicTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end
  if System.otp_release() != "29" do
    @moduletag skip: "certificate targets the OTP 29 cached array representation"
  end

  @tag :tmp_dir
  test "every cache on an arbitrary path is preserved by the OTP sparse miss", context do
    source = """
    -module(shen_array_path_symbolic).
    -export([path/3, wrong/3, carry/3, carry_wrong/3]).

    path([], _, _) -> true;
    path([Cache | Rest], Value, Default) ->
      Written = array:set(16, Value, {array,17,0,true,Default,Cache,0,[],4}),
      element(1, element(8, Written)) =:= Cache andalso path(Rest, Value, Default);
    path(_, _, _) -> true.

    wrong([], _, _) -> true;
    wrong([Cache | Rest], Value, Default) ->
      Written = array:set(16, Value, {array,17,0,true,Default,Cache,0,[],4}),
      element(2, element(8, Written)) =:= Cache andalso wrong(Rest, Value, Default);
    wrong(_, _, _) -> true.

    carry([], _, _) -> true;
    carry([_ | Rest], Cache, Value) ->
      Written = array:set(16, Value, {array,17,0,true,missing,Cache,0,[],4}),
      Next = element(8, Written),
      element(1, Next) =:= Cache andalso carry(Rest, Next, Value);
    carry(_, _, _) -> true.

    carry_wrong([], _, _) -> true;
    carry_wrong([_ | Rest], Cache, Value) ->
      Written = array:set(16, Value, {array,17,0,true,missing,Cache,0,[],4}),
      Next = element(8, Written),
      element(2, Next) =:= Cache andalso carry_wrong(Rest, Next, Value);
    carry_wrong(_, _, _) -> true.
    """
    path = Path.join(context.tmp_dir, "shen_array_path_symbolic.erl")
    File.write!(path, source)
    {:ok, _, beam, _} =
      :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors, :return_warnings])

    proof = """
    (induct-list "path" "head" "tail"
      (normalize)
      (returns
        (evaluate-with
          (returns "Erlang.shen_array_path_symbolic" "path"
            ((ev-var "tail") (ev-var "value") (ev-var "default")) (ev-atom "true"))
          (hypothesis)))
      (normalize))
    """
    law = fn name ->
      %{
        name: {name, [Lynx.var(:path), Lynx.var(:value), Lynx.var(:default)]},
        ensures: name,
        proof: proof
      }
    end
    reports = Lynx.verify(beam, [law.(:path)], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    reports = Lynx.verify(beam, [law.(:wrong)], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    # Strong induction hypothesis: the old tree is generalized, since every
    # iteration passes a newly constructed tree to the recursive call.
    ret = fn path, cache, value ->
      ~s|(returns "Erlang.shen_array_path_symbolic" "carry" (#{path} #{cache} #{value}) (ev-atom "true"))|
    end
    var = fn name -> ~s|(ev-var "#{name}")| end
    tree = "(ev-tuple (#{var.("cache")} #{Enum.join(List.duplicate("(ev-nil)", 15), " ")}))"
    inner = ~s|(forall "c" (forall "v" #{ret.(var.("tail"), var.("c"), var.("v"))}))|
    inv = ~s|(forall "p" (forall "c" (forall "v" #{ret.(var.("p"), var.("c"), var.("v"))})))|
    fact = ret.(var.("tail"), tree, var.("value"))
    step = """
    (forall-intro "cache" (forall-intro "value"
      (evaluate-with #{fact}
        (forall-elim-many #{inner} (#{tree} #{var.("value")}) (hypothesis)))))
    """
    induction = """
    (induct-list "head" "tail"
      (forall-intro "cache" (forall-intro "value" (evaluate)))
      #{step}
      (forall-intro "cache" (forall-intro "value" (evaluate))))
    """
    carry_proof = """
    (returns (with-aux #{inv} #{induction}
      (forall-elim-many #{inv} (#{var.("path")} #{var.("cache0")} #{var.("value0")}) (hypothesis))))
    """
    carry = %{
      name: {:carry, [Lynx.var(:path), Lynx.var(:cache0), Lynx.var(:value0)]},
      ensures: :carry,
      proof: carry_proof
    }
    reports = Lynx.verify(beam, [carry], backend: :shen, cache: false)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    wrong_carry = %{
      carry
      | name: {:carry_wrong, [Lynx.var(:path), Lynx.var(:cache0), Lynx.var(:value0)]},
        ensures: :carry_wrong,
        proof: String.replace(carry_proof, ~s("carry"), ~s("carry_wrong"))
    }
    reports = Lynx.verify(beam, [wrong_carry], backend: :shen, cache: false)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end
end
