defmodule Lynx.ShenCodecSymbolicTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "binary induction checks recursive Core construction against its suffix", context do
    path = Path.join(context.tmp_dir, "shen_binary_copy.erl")

    File.write!(path, """
    -module(shen_binary_copy).
    -export([witness/0, copy/1, drop/1]).
    witness() -> copy(<<>>) =:= drop(<<>>).
    copy(<<>>) -> <<>>;
    copy(<<Byte:8, Tail/binary>>) -> <<Byte:8, (copy(Tail))/binary>>.
    drop(<<>>) -> <<>>;
    drop(<<_Byte:8, Tail/binary>>) -> drop(Tail).
    """)

    {:ok, _, beam} =
      :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors])

    module = "Erlang.shen_binary_copy"
    input = ~s|(ev-var "input")|
    tail = ~s|(ev-var "tail")|
    branch = ~s|(binary-input "current")|
    guard = fn value -> ~s|(returns "Erlang.erlang" "is_binary" (#{value}) (ev-atom "true"))| end
    returns = fn value -> ~s|(returns "#{module}" "copy" (#{value}) #{value})| end

    proof = """
    (returns
      (with-aux (forall "input" (implies #{guard.(input)} #{returns.(input)}))
        (induct-binary "tail"
          (binary-branch "current"
            (intro (with-fact #{guard.(branch)} (hypothesis) (evaluate))))
          (binary-branch "current"
            (intro
              (with-fact #{guard.(branch)} (hypothesis)
                (with-fact #{returns.(tail)}
                  (apply #{guard.(tail)} (hypothesis) (evaluate))
                  (evaluate)))))
          (vacuous))
        (evaluate)))
    """

    law = %{name: {:binary_copy, []}, ensures: :witness, proof: proof}
    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports)

    for {original, replacement} <- [
          {~s|"copy"|, ~s|"drop"|},
          {branch, ~s|(binary-input "wrong")|},
          {branch, tail}
        ] do
      wrong = %{law | proof: String.replace(proof, original, replacement)}
      reports = Lynx.verify(beam, [wrong], opts)
      assert Enum.any?(reports, &(&1.status == :error)), inspect(reports)
    end
  end

  @tag :tmp_dir
  test "checked byte-range lemma uses OTP hex encoder and decoder", context do
    path = Path.join(context.tmp_dir, "shen_codec_symbolic.erl")

    File.write!(path, """
    -module(shen_codec_symbolic).
    -export([requires/1, roundtrip/1, wrong/1, wrong_last/1]).
    requires(N) -> is_integer(N) andalso N >= 0 andalso N < 256.
    roundtrip(N) ->
        B = <<N:8>>,
        U = binary:encode_hex(B, uppercase),
        L = binary:encode_hex(B, lowercase),
        binary:decode_hex(U) =:= B andalso byte_size(U) =:= 2 * byte_size(B)
            andalso binary:decode_hex(L) =:= B andalso byte_size(L) =:= 2 * byte_size(B).
    wrong(N) -> B = <<N:8>>, binary:decode_hex(binary:encode_hex(B)) =:= <<(N bxor 1):8>>.
    wrong_last(255) -> false;
    wrong_last(N) -> roundtrip(N).
    """)

    {:ok, _, beam} =
      :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors])

    module = "Erlang.shen_codec_symbolic"
    premise = ~s|(returns "#{module}" "requires" ((ev-var "n")) (ev-atom "true"))|
    conclusion = ~s|(returns "#{module}" "roundtrip" ((ev-var "n")) (ev-atom "true"))|

    scope =
      ~s|(scope (#{premise} #{conclusion}) ((integer-bound "n" "256" below) (integer-bound "n" "0" at-least) ("n" integer) ("n" bound)) (#{premise}) () #{conclusion})|

    proof = """
    (cases-integer "n"
      (cases-integer-bound "n" "0" (vacuous)
        (cases-integer-bound "n" "256"
          (returns (intro (enumerate-byte "n" #{scope})))
          (vacuous)))
      (vacuous))
    """

    law = %{
      name: {:roundtrip, [Lynx.var(:n)]},
      requires: :requires,
      ensures: :roundtrip,
      proof: proof
    }

    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "evidence")]
    reports = Lynx.verify(beam, [law], opts)
    refute Enum.empty?(reports)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    # Inspect the very same translated OTP module used by the sealed byte
    # lemma. The hex-specific recurrence checker keeps the suffix and tail
    # result symbolic, and composes that premise with OTP's ordered block step.
    {output, status} =
      System.cmd("python3", [
        "Shen/evaluation/check_hex_decoder_chunk.py",
        Path.join(context.tmp_dir, "evidence/request.json")
      ])

    assert status == 0, output

    {output, status} =
      System.cmd("python3", [
        "Shen/evaluation/check_hex_encoder_induction.py",
        Path.join(context.tmp_dir, "evidence/request.json")
      ])

    assert status == 0, output

    {output, status} =
      System.cmd("python3", [
        "Shen/evaluation/check_byte_list_invariant.py",
        Path.join(context.tmp_dir, "evidence/request.json")
      ])

    assert status == 0, output

    for name <- [:wrong, :wrong_last] do
      wrong = %{
        law
        | name: {name, [Lynx.var(:n)]},
          ensures: name,
          proof: String.replace(proof, ~s|"roundtrip"|, ~s|"#{name}"|)
      }

      reports = Lynx.verify(beam, [wrong], opts)
      assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
    end

    forged = %{law | proof: String.replace(proof, "(scope (", "(scope (forged ")}
    reports = Lynx.verify(beam, [forged], opts)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end
end
