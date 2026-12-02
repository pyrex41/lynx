module
public import Lynx.Shen.GeneratedShenSyntax

/-! A structural model after the external JSON parser and Shen reader. Byte
conversion is abstract: its inverse is an explicit hypothesis, not a theorem
about Python, UTF-8 validation, or Shen/JIT. Integer payloads are lexemes;
object order and duplicate entries are preserved. -/
namespace Lynx.Shen.ReplayTransport
mutual
  public inductive Value where
    | null | true | false | text (s : String) | integer (lexeme : String)
    | array (items : Items) | object (entries : Entries)
  public inductive Items where
    | nil | cons (head : Value) (tail : Items)
  public inductive Entries where
    | nil | cons (key : String) (value : Value) (tail : Entries)
end
public inductive Wire (Bytes : Type) where
  | symbol (s : String) | bytes (b : Bytes) | nil | cons (head tail : Wire Bytes)
public inductive Decoded where
  | symbol (s : String) | text (s : String) | nil | cons (head tail : Decoded)
@[expose] public def decode (unbytes : Bytes → String) : Wire Bytes → Decoded
  | .symbol s => .symbol s
  | .bytes b => .text (unbytes b)
  | .nil => .nil
  | .cons x xs => .cons (decode unbytes x) (decode unbytes xs)
mutual
  @[expose] public def encode (bytes : String → Bytes) : Value → Wire Bytes
    | .null => .symbol "jnull"
    | .true => .symbol "jtrue"
    | .false => .symbol "jfalse"
    | .text s => .bytes (bytes s)
    | .integer s => .cons (.symbol "ji") (.cons (.bytes (bytes s)) .nil)
    | .array xs => .cons (.symbol "ja") (.cons (encodeItems bytes xs) .nil)
    | .object xs => .cons (.symbol "jo") (.cons (encodeEntries bytes xs) .nil)
  @[expose] public def encodeItems (bytes : String → Bytes) : Items → Wire Bytes
    | .nil => .nil
    | .cons x xs => .cons (encode bytes x) (encodeItems bytes xs)
  @[expose] public def encodeEntries (bytes : String → Bytes) : Entries → Wire Bytes
    | .nil => .nil
    | .cons k v xs => .cons (.cons (.bytes (bytes k)) (.cons (encode bytes v) .nil))
        (encodeEntries bytes xs)
end
mutual
  @[expose] public def expected : Value → Decoded
    | .null => .symbol "jnull"
    | .true => .symbol "jtrue"
    | .false => .symbol "jfalse"
    | .text s => .text s
    | .integer s => .cons (.symbol "ji") (.cons (.text s) .nil)
    | .array xs => .cons (.symbol "ja") (.cons (expectedItems xs) .nil)
    | .object xs => .cons (.symbol "jo") (.cons (expectedEntries xs) .nil)
  @[expose] public def expectedItems : Items → Decoded
    | .nil => .nil
    | .cons x xs => .cons (expected x) (expectedItems xs)
  @[expose] public def expectedEntries : Entries → Decoded
    | .nil => .nil
    | .cons k v xs => .cons (.cons (.text k) (.cons (expected v) .nil)) (expectedEntries xs)
end
mutual
  public theorem decode_encode (bytes : String → Bytes) (unbytes : Bytes → String)
      (roundtrip : ∀ s, unbytes (bytes s) = s) (v : Value) :
      decode unbytes (encode bytes v) = expected v := by
    cases v with
    | null => rfl
    | true => rfl
    | false => rfl
    | text s => simp [encode, decode, expected, roundtrip]
    | integer s => simp [encode, decode, expected, roundtrip]
    | array xs => simp [encode, decode, expected, decode_items bytes unbytes roundtrip xs]
    | object xs => simp [encode, decode, expected, decode_entries bytes unbytes roundtrip xs]
  public theorem decode_items (bytes : String → Bytes) (unbytes : Bytes → String)
      (roundtrip : ∀ s, unbytes (bytes s) = s) (xs : Items) :
      decode unbytes (encodeItems bytes xs) = expectedItems xs := by
    cases xs with
    | nil => rfl
    | cons x xs => simp [encodeItems, decode, expectedItems, decode_encode bytes unbytes roundtrip x,
        decode_items bytes unbytes roundtrip xs]
  public theorem decode_entries (bytes : String → Bytes) (unbytes : Bytes → String)
      (roundtrip : ∀ s, unbytes (bytes s) = s) (xs : Entries) :
      decode unbytes (encodeEntries bytes xs) = expectedEntries xs := by
    cases xs with
    | nil => rfl
    | cons k v xs => simp [encodeEntries, decode, expectedEntries, roundtrip,
        decode_encode bytes unbytes roundtrip v, decode_entries bytes unbytes roundtrip xs]
end
mutual
  public theorem expected_injective (x y : Value) (h : expected x = expected y) : x = y := by
    cases x <;> cases y <;> simp_all [expected, Decoded.cons.injEq, Decoded.symbol.injEq, Decoded.text.injEq]
    all_goals first
      | congr 1; exact expected_items_injective _ _ (by assumption)
      | congr 1; exact expected_entries_injective _ _ (by assumption)
  public theorem expected_items_injective (x y : Items) (h : expectedItems x = expectedItems y) : x = y := by
    cases x <;> cases y <;> simp_all [expectedItems, Decoded.cons.injEq]
    rename_i a as b bs
    exact ⟨expected_injective a b h.1, expected_items_injective as bs h.2⟩
  public theorem expected_entries_injective (x y : Entries) (h : expectedEntries x = expectedEntries y) : x = y := by
    cases x <;> cases y <;> simp_all [expectedEntries, Decoded.cons.injEq, Decoded.text.injEq]
    rename_i k a as l b bs
    exact ⟨expected_injective a b h.1.2, expected_entries_injective as bs h.2⟩
end
/-- If the byte boundary round-trips, equal wire encodings have equal values. -/
public theorem encode_injective (bytes : String → Bytes) (unbytes : Bytes → String)
    (roundtrip : ∀ s, unbytes (bytes s) = s) (x y : Value)
    (same : encode bytes x = encode bytes y) : x = y := by
  apply expected_injective
  rw [← decode_encode bytes unbytes roundtrip x, ← decode_encode bytes unbytes roundtrip y, same]
end Lynx.Shen.ReplayTransport
