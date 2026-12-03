defmodule Lynx.ShenBinaryParityTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "closed hex and Base64 round trips agree with OTP", context do
    {module, beam} =
      compile_erlang!(
        """
        -module(shen_binary_parity).
        -export([hex_encoded/0, base64_encoded/0,
                 hex_roundtrip/0, base64_roundtrip/0,
                 wrong_hex_roundtrip/0, wrong_base64_roundtrip/0]).

        hex_encoded() -> binary:encode_hex(<<1, 171, 255>>).
        base64_encoded() -> base64:encode(<<1, 171, 255>>).

        hex_roundtrip() ->
            binary:decode_hex(hex_encoded()) =:= <<1, 171, 255>>.

        base64_roundtrip() ->
            base64:decode(base64_encoded()) =:= <<1, 171, 255>>.

        wrong_hex_roundtrip() ->
            binary:decode_hex(binary:encode_hex(<<1, 171, 255>>)) =:= <<1, 171, 254>>.

        wrong_base64_roundtrip() ->
            base64:decode(base64:encode(<<1, 171, 255>>)) =:= <<1, 171, 254>>.
        """,
        context.tmp_dir
      )

    assert {:module, ^module} = :code.load_binary(module, ~c"shen_binary_parity.erl", beam)
    assert apply(module, :hex_encoded, []) == "01ABFF"
    assert apply(module, :base64_encoded, []) == "Aav/"
    assert apply(module, :hex_roundtrip, [])
    assert apply(module, :base64_roundtrip, [])
    refute apply(module, :wrong_hex_roundtrip, [])
    refute apply(module, :wrong_base64_roundtrip, [])

    opts = [backend: :shen, cache: false]

    for name <- [:hex_roundtrip, :base64_roundtrip] do
      law = %{name: {name, []}, ensures: name, proof: "(normalize)"}
      reports = Lynx.verify(beam, [law], opts)

      assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

      wrong = %{law | name: {:"wrong_#{name}", []}, ensures: :"wrong_#{name}"}
      assert Enum.any?(Lynx.verify(beam, [wrong], opts), &(&1.status == :error))
    end
  end

  defp compile_erlang!(source, directory) do
    path = Path.join(directory, "shen_binary_parity.erl")
    File.write!(path, source)

    case :compile.file(String.to_charlist(path), [
           :binary,
           :debug_info,
           :return_errors,
           :return_warnings
         ]) do
      {:ok, module, beam, _warnings} -> {module, beam}
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile binary parity fixture: #{inspect(other)}")
    end
  end
end
