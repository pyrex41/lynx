defmodule Lynx.ShenEvenOddMutationTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  @tag :tmp_dir
  test "the original SV-COMP evenodd01_1 certificate rejects a mutated even base case", context do
    {module, beam} = compile_mutated_even_odd()
    {:module, ^module} = :code.load_binary(module, ~c"svbench_even_odd_mutated", beam)

    # This is a concrete native OTP counterexample to the authentic law:
    # odd?(2) follows even?(1), but the mutated base case returns 1.
    assert apply(module, :odd?, [2]) == 1
    assert rem(2, 2) == 0
    refute apply(module, :"evenodd01_1:ensures", [2])

    certificate_path =
      System.get_env(
        "LYNX_SHEN_EVEN_ODD_CERTIFICATE",
        Path.expand("../../Shen/proofs/svbench_even_odd.sexp", __DIR__)
      )

    certificate = File.read!(certificate_path)

    law = %{
      name: {:evenodd01_1, [Lynx.var(:n)]},
      requires: :"evenodd01_1:requires",
      ensures: :"evenodd01_1:ensures",
      proof: certificate
    }

    debug_root = System.get_env("LYNX_SHEN_DEBUG_ROOT", context.tmp_dir)
    debug_dir = Path.join(debug_root, "mutated-even-odd-#{System.unique_integer([:positive])}")
    on_exit(fn -> File.rm_rf!(debug_dir) end)

    reports =
      Lynx.verify(beam, [law],
        backend: :shen,
        cache: false,
        debug_dir: debug_dir
      )

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.diagnostics, fn diagnostic ->
               diagnostic.severity == :error and
                 String.contains?(diagnostic.message, "certificate does not prove") and
                 String.contains?(diagnostic.message, "evenodd01_1")
             end)
           end),
           "expected the original evenodd01_1 certificate to be rejected: " <>
             inspect(reports, pretty: true)
  end

  defp compile_mutated_even_odd do
    example = Path.expand("../../examples/svbench/recursive/even_odd.exs", __DIR__)
    source = File.read!(example)

    [definitions] =
      Regex.run(~r/(  def odd\?.*?)(?=\n  laws "EvenOdd" do)/s, source, capture: :all_but_first)

    [requires, expects] =
      Regex.run(
        ~r/law evenodd01_1\(n\),\s*requires:\s*(.*?),\s*expects:\s*(.*?),\s*proof:/s,
        source,
        capture: :all_but_first
      )

    assert String.contains?(definitions, "def even?(1), do: 0")
    mutated = String.replace(definitions, "def even?(1), do: 0", "def even?(1), do: 1")

    compiled =
      Code.compile_string("""
      defmodule Elixir.SVBench.EvenOddTest do
        @compile :debug_info
      #{mutated}
        def unquote(:"evenodd01_1:requires")(n), do: #{requires}
        def unquote(:"evenodd01_1:ensures")(n), do: #{expects}
      end
      """)

    [{module, beam}] = Enum.filter(compiled, fn {name, _beam} -> name == SVBench.EvenOddTest end)
    {module, beam}
  end
end
