defmodule Lynx.ShenCodecProbeTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "OTP hexadecimal roundtrip on a closed binary and a false mutation", context do
    path = Path.join(context.tmp_dir, "shen_hex_probe.erl")
    File.write!(path, """
    -module(shen_hex_probe).
    -export([roundtrip/0, wrong/0, base64_roundtrip/0, base64_wrong/0,
             requires/1, quantified/1]).
    roundtrip() -> binary:decode_hex(binary:encode_hex(<<0, 127, 255>>)) =:= <<0, 127, 255>>.
    wrong() -> binary:decode_hex(binary:encode_hex(<<0, 127, 255>>)) =:= <<0, 127, 254>>.
    base64_roundtrip() -> base64:decode(base64:encode(<<0, 127, 255>>)) =:= <<0, 127, 255>>.
    base64_wrong() -> base64:decode(base64:encode(<<0, 127, 255>>)) =:= <<0, 127, 254>>.
    requires(B) -> is_binary(B).
    quantified(B) -> binary:decode_hex(binary:encode_hex(B)) =:= B.
    """)

    {:ok, _, beam} = :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors])
    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "evidence")]

    for {name, expected} <- [
          roundtrip: :ok,
          wrong: :error,
          base64_roundtrip: :ok,
          base64_wrong: :error
        ] do
      law = %{name: {name, []}, ensures: name, proof: "(returns (evaluate))"}
      reports = Lynx.verify(beam, [law], opts)
      assert Enum.any?(reports, &(&1.status == expected)), inspect(reports, pretty: true)
    end

    # Evaluating a closed sample is not a proof of the general binary law.
    quantified = %{
      name: {:quantified, [Lynx.var(:b)]},
      requires: :requires,
      ensures: :quantified,
      proof: "(returns (evaluate))"
    }

    reports = Lynx.verify(beam, [quantified], opts)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end
end
