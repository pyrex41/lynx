module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace Erlang.shen_dictionary_roundtrip

section

set_option «match».ignoreUnusedAlts true

def «put_get/2» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) (_1 : Lynx.Term) :
    Lynx.Result Lynx.Term := do
  let _ ← Erlang.erlang.«put/2» lynxDispatch _0 _1
  let _2 ← Erlang.erlang.«get/1» lynxDispatch _0
  Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _2 _1)

def «erase_get/1» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) : Lynx.Result Lynx.Term := do
  let _ ← Erlang.erlang.«erase/1» lynxDispatch _0
  let _1 ← Erlang.erlang.«get/1» lynxDispatch _0
  Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _1 (Lynx.Term.atom "undefined"))

def «wrong_key/2» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) (_1 : Lynx.Term) :
    Lynx.Result Lynx.Term := do
  let _ ← Erlang.erlang.«put/2» lynxDispatch _0 _1
  let _2 ← Erlang.erlang.«get/1» lynxDispatch _1
  Lynx.Result.ofExcept (Erlang.erlang.«=:=/2» _2 _1)

def «bare_get/2» (lynxDispatch : Lynx.Dispatcher) (_0 : Lynx.Term) (_1 : Lynx.Term) :
    Lynx.Result Lynx.Term := do
  let _ ← Erlang.erlang.«put/2» lynxDispatch _0 _1
  Erlang.erlang.«get/1» lynxDispatch _0

end

end Erlang.shen_dictionary_roundtrip
