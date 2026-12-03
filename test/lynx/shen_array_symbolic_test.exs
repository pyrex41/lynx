defmodule Lynx.ShenArraySymbolicTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end
  if System.otp_release() != "29" do
    @moduletag skip: "certificate targets the OTP 29 cached array representation"
  end

  @tag :tmp_dir
  test "translated OTP cache-hit set prepares a symbolic leaf", context do
    source = """
    -module(shen_array_symbolic).
    -export([prepared/5, readback/5, overwrite/5, wrong/5, malformed/5]).

    prepared(Value, Default, Old, Tree, _Last) ->
        Cache = {Default,Old,Default,Default,Default,Default,Default,Default,
                 Default,Default,Default,Default,Default,Default,Default,Default},
        Expected = {Default,Value,Default,Default,Default,Default,Default,Default,
                    Default,Default,Default,Default,Default,Default,Default,Default},
        array:set(1, Value, {array,2,0,true,Default,Cache,0,Tree,0}) =:=
            {array,2,0,true,Default,Expected,0,Tree,0}.

    readback(Value, Default, Old, Tree, _Last) ->
        Cache = {Default,Old,Default,Default,Default,Default,Default,Default,
                 Default,Default,Default,Default,Default,Default,Default,Default},
        Written = array:set(1, Value, {array,2,0,true,Default,Cache,0,Tree,0}),
        array:get(1, Written) =:= Value.

    overwrite(Value, Default, Old, Tree, Last) ->
        Cache = {Default,Old,Default,Default,Default,Default,Default,Default,
                 Default,Default,Default,Default,Default,Default,Default,Default},
        A = {array,2,0,true,Default,Cache,0,Tree,0},
        array:set(1, Last, array:set(1, Value, A)) =:= array:set(1, Last, A).

    wrong(Value, Default, Old, Tree, _Last) ->
        Cache = {Default,Old,Default,Default,Default,Default,Default,Default,
                 Default,Default,Default,Default,Default,Default,Default,Default},
        array:set(1, Value, {array,2,0,true,Default,Cache,0,Tree,0}) =:=
            {array,2,0,true,Default,Cache,0,Tree,0}.

    malformed(Value, Default, _Old, Tree, _Last) ->
        array:set(1, Value, {array,2,0,true,Default,{Default},0,Tree,0}) =:=
            {array,2,0,true,Default,{Default,Value},0,Tree,0}.
    """

    path = Path.join(context.tmp_dir, "shen_array_symbolic.erl")
    File.write!(path, source)
    {:ok, _, beam, _} =
      :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors, :return_warnings])

    law = fn function ->
      %{
        name: {function, [Lynx.var(:value), Lynx.var(:default), Lynx.var(:old), Lynx.var(:tree), Lynx.var(:last)]},
        ensures: function,
        proof: "(normalize)"
      }
    end

    for function <- [:prepared, :readback, :overwrite] do
      reports = Lynx.verify(beam, [law.(function)], backend: :shen, cache: false)
      assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
             inspect(reports, pretty: true)
    end
    for function <- [:wrong, :malformed] do
      reports = Lynx.verify(beam, [law.(function)], backend: :shen, cache: false)
      assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    end
  end
end
