module
public import Lynx.Shen.ReplayTransport

/-! Concrete Lean UTF-8 instance of the structural transport theorem. This
is about Lean strings and byte arrays; it does not identify these operations
with Python's encoder or Shen's byte-string implementation. -/
namespace Lynx.Shen.ReplayTransport

public theorem utf8_roundtrip (s : String) :
    String.fromUTF8Lossy s.toByteArray = s := String.fromUTF8Lossy_toByteArray

/-- Every encoded payload supplied to the lossy decoder is valid UTF-8, so the
lossy branch cannot be needed on the image of the encoder. -/
public theorem utf8_encoded_valid (s : String) : s.toByteArray.IsValidUTF8 := s.isValidUTF8

public theorem utf8_decode_encode (v : Value) :
    decode String.fromUTF8Lossy (encode String.toByteArray v) = expected v :=
  decode_encode String.toByteArray String.fromUTF8Lossy utf8_roundtrip v

public theorem utf8_encode_injective (x y : Value)
    (same : encode String.toByteArray x = encode String.toByteArray y) : x = y :=
  encode_injective String.toByteArray String.fromUTF8Lossy utf8_roundtrip x y same

end Lynx.Shen.ReplayTransport
