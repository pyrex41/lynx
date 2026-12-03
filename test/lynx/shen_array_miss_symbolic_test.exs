defmodule Lynx.ShenArrayMissSymbolicTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end
  if System.otp_release() != "29" do
    @moduletag skip: "certificate targets the OTP 29 cached array representation"
  end

  @tag :tmp_dir
  test "an arbitrary old cache is carried through a sparse miss", context do
    source = """
    -module(shen_array_miss_symbolic).
    -export([prepared/4, readback/4, overwrite/4, wrong/4, malformed_tree/4,
             growth/4, growth_readback/4, growth_overwrite/4, growth_wrong/4]).

    array(Default, Cache) -> {array,17,0,true,Default,Cache,0,[],4}.
    leaf(Value, Default) ->
      {Value,Default,Default,Default,Default,Default,Default,Default,
       Default,Default,Default,Default,Default,Default,Default,Default}.
    tree(Cache) -> {Cache,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]}.

    prepared(Value, Default, Cache, _Last) ->
      array:set(16, Value, array(Default, Cache)) =:=
        {array,17,0,true,Default,leaf(Value, Default),16,tree(Cache),4}.

    readback(Value, Default, Cache, _Last) ->
      array:get(16, array:set(16, Value, array(Default, Cache))) =:= Value.

    overwrite(Value, Default, Cache, Last) ->
      A = array(Default, Cache),
      array:set(16, Last, array:set(16, Value, A)) =:= array:set(16, Last, A).

    wrong(Value, Default, Cache, _Last) ->
      array:set(16, Value, array(Default, Cache)) =:=
        {array,17,0,true,Default,leaf(Value, Default),0,tree(Cache),4}.

    malformed_tree(Value, Default, Cache, _Last) ->
      array:set(16, Value, {array,17,0,true,Default,Cache,0,broken,4}) =:=
        {array,17,0,true,Default,leaf(Value, Default),16,tree(Cache),4}.

    growth(Value, Default, Cache, _Last) ->
      A = {array,1,0,false,Default,Cache,0,[],0},
      array:set(256, Value, A) =:=
        {array,257,0,false,Default,leaf(Value, Default),256,tree(tree(Cache)),8}.

    growth_readback(Value, Default, Cache, _Last) ->
      A = {array,1,0,false,Default,Cache,0,[],0},
      array:get(256, array:set(256, Value, A)) =:= Value.

    growth_overwrite(Value, Default, Cache, Last) ->
      A = {array,1,0,false,Default,Cache,0,[],0},
      array:set(256, Last, array:set(256, Value, A)) =:= array:set(256, Last, A).

    growth_wrong(Value, Default, Cache, _Last) ->
      A = {array,1,0,false,Default,Cache,0,[],0},
      array:set(256, Value, A) =:=
        {array,257,0,false,Default,leaf(Value, Default),256,tree(tree(Cache)),4}.
    """

    path = Path.join(context.tmp_dir, "shen_array_miss_symbolic.erl")
    File.write!(path, source)

    {:ok, _, beam, _} =
      :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors, :return_warnings])

    law = fn function ->
      %{
        name: {function, [Lynx.var(:value), Lynx.var(:default), Lynx.var(:cache), Lynx.var(:last)]},
        ensures: function,
        proof: "(normalize)"
      }
    end

    for function <- [:prepared, :readback, :overwrite, :growth, :growth_readback, :growth_overwrite] do
      reports = Lynx.verify(beam, [law.(function)], backend: :shen, cache: false)
      assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
             inspect(reports, pretty: true)
    end

    for function <- [:wrong, :malformed_tree, :growth_wrong] do
      reports = Lynx.verify(beam, [law.(function)], backend: :shen, cache: false)
      assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    end

  end
end
