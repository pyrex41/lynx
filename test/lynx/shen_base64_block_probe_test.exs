defmodule Lynx.ShenBase64BlockProbeTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  # This enumerates one symbolic byte; the other bytes and suffix are fixed.
  # It is not the arbitrary-tail or arbitrary-block worker recurrence.
  @tag :tmp_dir
  test "one symbolic leading byte in OTP Base64 block and padding equations", context do
    path = Path.join(context.tmp_dir, "shen_base64_block_probe.erl")

    File.write!(path, """
    -module(shen_base64_block_probe).
    -export([requires/1, block/1, wrong_padding/1]).
    requires(N) -> is_integer(N) andalso N >= 0 andalso N < 256.
    char(N) when N < 26 -> N + $A;
    char(N) when N < 52 -> N - 26 + $a;
    char(N) when N < 62 -> N - 52 + $0;
    char(62) -> $+;
    char(63) -> $/.
    block(N) ->
      A = char(N bsr 2), B = char((N band 3) bsl 4),
      base64:encode(<<>>) =:= <<>> andalso
      base64:decode(<<>>) =:= <<>> andalso
      base64:encode(<<N>>) =:= <<A,B,$=,$=>> andalso
      base64:decode(<<A,B,$=,$=>>) =:= <<N>> andalso
      base64:encode(<<N,0>>) =:= <<A,B,$A,$=>> andalso
      base64:decode(<<A,B,$A,$=>>) =:= <<N,0>> andalso
      base64:encode(<<N,0,0>>) =:= <<A,B,$A,$A>> andalso
      base64:decode(<<A,B,$A,$A>>) =:= <<N,0,0>> andalso
      base64:encode(<<N,0,0,0,0,0,0>>) =:=
        <<A,B,$A,$A,$A,$A,$A,$A,$A,$A,$=,$=>> andalso
      base64:decode(<<A,B,$A,$A,$A,$A,$A,$A,$A,$A,$=,$=>>) =:=
        <<N,0,0,0,0,0,0>>.
    wrong_padding(N) ->
      A = char(N bsr 2), B = char((N band 3) bsl 4),
      base64:encode(<<N>>) =:= <<A,B,$=,$A>>.
    """)

    {:ok, _, beam} =
      :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors])

    module = "Erlang.shen_base64_block_probe"
    premise = ~s|(returns "#{module}" "requires" ((ev-var "n")) (ev-atom "true"))|
    conclusion = ~s|(returns "#{module}" "block" ((ev-var "n")) (ev-atom "true"))|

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
      name: {:block, [Lynx.var(:n)]},
      requires: :requires,
      ensures: :block,
      proof: proof
    }

    opts = [backend: :shen, cache: false, debug_dir: Path.join(context.tmp_dir, "evidence")]
    reports = Lynx.verify(beam, [law], opts)
    refute Enum.empty?(reports)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    [request] = Path.wildcard(Path.join(opts[:debug_dir], "**/request.json"))

    {output, status} =
      System.cmd("python3", ["Shen/evaluation/check_base64_worker.py", request],
        stderr_to_stdout: true
      )

    assert status == 0, output

    wrong = %{
      law
      | name: {:wrong_padding, [Lynx.var(:n)]},
        ensures: :wrong_padding,
        proof: String.replace(proof, ~s|"block"|, ~s|"wrong_padding"|)
    }

    reports = Lynx.verify(beam, [wrong], opts)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end
end
