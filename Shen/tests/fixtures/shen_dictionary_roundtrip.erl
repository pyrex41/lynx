-module(shen_dictionary_roundtrip).
-export([put_get/2, erase_get/1, wrong_key/2, bare_get/2]).
put_get(Key, Value) -> put(Key, Value), get(Key) =:= Value.
erase_get(Key) -> erase(Key), get(Key) =:= undefined.
wrong_key(Key, Value) -> put(Key, Value), get(Value) =:= Value.
bare_get(Key, Value) -> put(Key, Value), get(Key).
