defmodule Lynx.ShenPooledLiteralTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "the Shen frontend evaluates large inline literals without Lean pool names", context do
    path = Path.join(context.tmp_dir, "shen_pooled_literal.erl")

    File.write!(path, """
    -module(shen_pooled_literal).
    -export([check/0, wrong/0]).
    values() -> [#{Enum.join(1..32, ",")}].
    check() -> length(values()) =:= 32.
    wrong() -> length(values()) =:= 31.
    """)

    {:ok, :shen_pooled_literal, beam} =
      :compile.file(String.to_charlist(path), [:binary, :debug_info])

    {:module, :shen_pooled_literal} =
      :code.load_binary(:shen_pooled_literal, String.to_charlist(path), beam)

    assert apply(:shen_pooled_literal, :check, [])
    refute apply(:shen_pooled_literal, :wrong, [])

    opts = [backend: :shen, cache: false]
    law = %{name: {:check_length, []}, ensures: :check, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], opts)
    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)), inspect(reports)

    wrong_law = %{law | name: {:wrong_length, []}, ensures: :wrong}
    wrong_reports = Lynx.verify(beam, [wrong_law], opts)

    assert Enum.any?(wrong_reports, fn report ->
             Enum.any?(report.diagnostics, fn diagnostic ->
               diagnostic.severity == :error and
                 String.contains?(diagnostic.message, "certificate does not prove")
             end)
           end),
           inspect(wrong_reports)
  end
end
