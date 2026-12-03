module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.lists
public import Lynx.Modules.Erlang.erlang

/-! Extracted from the OTP 27 (`stdlib` 6.2.2.1) `lists` translation for the original
`unzip_zip` law in `examples/otp/lists.exs`; bodies below are generated. -/

@[expose] public section

namespace Erlang.lists

section

set_option «match».ignoreUnusedAlts true

def «reverse/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | vL@Lynx.Term.nil => pure vL
  | vL@(Lynx.Term.cons _2 Lynx.Term.nil) => pure vL
  | Lynx.Term.cons vA (Lynx.Term.cons vB Lynx.Term.nil) => pure (Lynx.Term.list [vB, vA])
  | Lynx.Term.cons vA (Lynx.Term.cons vB vL) =>
    Erlang.lists.«reverse/2» vL (Lynx.Term.list [vB, vA])
  | _1 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))

def «-zip/3-lc$^0/1-/2» (_6 : Lynx.Term) (vX : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _6 with
  | Lynx.Term.cons vY _5 => do
    let _8 ← «-zip/3-lc$^0/1-/2» _5 vX
    pure (Lynx.Term.cons (Lynx.Term.tuple #[vX, vY]) _8)
  | Lynx.Term.cons _4 _5 => «-zip/3-lc$^0/1-/2» _5 vX
  | Lynx.Term.nil => pure Lynx.Term.nil
  | _7 =>
    Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "bad_generator", _7]))

def «-zip/3-lc$^1/1-/2» (_11 : Lynx.Term) (vY : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _11 with
  | Lynx.Term.cons vX _10 => do
    let _13 ← «-zip/3-lc$^1/1-/2» _10 vY
    pure (Lynx.Term.cons (Lynx.Term.tuple #[vX, vY]) _13)
  | Lynx.Term.cons _9 _10 => «-zip/3-lc$^1/1-/2» _10 vY
  | Lynx.Term.nil => pure Lynx.Term.nil
  | _12 =>
    Except.error (Lynx.Exception.error (Lynx.Term.tuple #[Lynx.Term.atom "bad_generator", _12]))

def «zip/3» (_0 : Lynx.Term) (_1 : Lynx.Term) (_2 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0, _1, _2 with
  | Lynx.Term.cons vX vXs, Lynx.Term.cons vY vYs, vHow => do
    let _3 ← «zip/3» vXs vYs vHow
    pure (Lynx.Term.cons (Lynx.Term.tuple #[vX, vY]) _3)
  | Lynx.Term.nil, Lynx.Term.nil, Lynx.Term.atom "fail" => pure Lynx.Term.nil
  | Lynx.Term.nil, Lynx.Term.nil, Lynx.Term.atom "trim" => pure Lynx.Term.nil
  | Lynx.Term.nil, Lynx.Term.nil,
    Lynx.Term.tuple ⟨[Lynx.Term.atom "pad", Lynx.Term.tuple ⟨[_17, _18]⟩]⟩ => pure Lynx.Term.nil
  | Lynx.Term.cons _19 _20, Lynx.Term.nil, Lynx.Term.atom "trim" => pure Lynx.Term.nil
  | Lynx.Term.nil, Lynx.Term.cons _21 _22, Lynx.Term.atom "trim" => pure Lynx.Term.nil
  | Lynx.Term.nil, vYs@(Lynx.Term.cons _23 _24),
    Lynx.Term.tuple ⟨[Lynx.Term.atom "pad", Lynx.Term.tuple ⟨[vX, _25]⟩]⟩ =>
    «-zip/3-lc$^0/1-/2» vYs vX
  | vXs@(Lynx.Term.cons _26 _27), Lynx.Term.nil,
    Lynx.Term.tuple ⟨[Lynx.Term.atom "pad", Lynx.Term.tuple ⟨[_28, vY]⟩]⟩ =>
    «-zip/3-lc$^1/1-/2» vXs vY
  | _16, _15, _14 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))

def «unzip/3» (_0 : Lynx.Term) (vXs : Lynx.Term) (vYs : Lynx.Term) :
    Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.cons (Lynx.Term.tuple ⟨[vX, vY]⟩) vTs =>
    «unzip/3» vTs (Lynx.Term.cons vX vXs) (Lynx.Term.cons vY vYs)
  | Lynx.Term.nil => do
    let _4 ← «reverse/1» vXs
    let _3 ← «reverse/1» vYs
    pure (Lynx.Term.tuple #[_4, _3])
  | _7 => Except.error (Lynx.Exception.error (Lynx.Term.atom "function_clause"))

def «zip/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  «zip/3» _0 _1 (Lynx.Term.atom "fail")

def «unzip/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  «unzip/3» _0 Lynx.Term.nil Lynx.Term.nil

end

end Erlang.lists

namespace Elixir.ListsProofsTest

def «proper_list/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  match _0 with
  | Lynx.Term.nil => pure (Lynx.Term.atom "true")
  | Lynx.Term.cons _2 «_v_tail@1» => «proper_list/1» «_v_tail@1»
  | _3 => pure (Lynx.Term.atom "false")

def «unzip_zip:ensures/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _2 ← Erlang.lists.«zip/2» _0 _1
  let _3 ← Erlang.lists.«unzip/1» _2
  Erlang.erlang.«=:=/2» _3 (Lynx.Term.tuple #[_0, _1])

def «unzip_zip:requires/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  Lynx.Except.andAlso (Lynx.Except.andAlso («proper_list/1» _0) («proper_list/1» _1) true)
    (do
      let _5 ← Erlang.erlang.«length/1» _0
      let _4 ← Erlang.erlang.«length/1» _1
      Erlang.erlang.«=:=/2» _5 _4)
    true

end Elixir.ListsProofsTest
