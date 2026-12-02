defmodule Lynx.SumAppendFrontendTest do
  use ExUnit.Case, async: false

  test "the original sum example assembles its exact sum_append theorem through Lynx" do
    {module, beam} = Lynx.Support.SumAppendFixture.compile()
    files = Lynx.Support.SumAppendFixture.request(beam, "(normalize)")

    theorem_file = Enum.find(files, &(&1["module"] == "Elixir.#{inspect(module)}.laws"))
    assert theorem_file, "expected the generated law module for #{inspect(module)}"

    assert %{
             "kind" => "theorem",
             "name" => "sum_append",
             "params" => ["left", "right"],
             "requires" => %{"name" => "sum_append_requires"},
             "ensures" => %{"name" => "sum_append_ensures"},
             "proof" => %{"source" => "(normalize)"}
           } = Enum.find(theorem_file["contents"], &(&1["kind"] == "theorem"))

    [source_file] = Enum.filter(files, &(&1["module"] == "Elixir.#{inspect(module)}"))

    assert Enum.any?(source_file["contents"], &(&1["name"] == "sum"))
    assert Enum.any?(source_file["contents"], &(&1["name"] == "is_integer_list"))
    assert Enum.any?(source_file["contents"], &(&1["name"] == "sum_append_requires"))
    assert Enum.any?(source_file["contents"], &(&1["name"] == "sum_append_ensures"))
  end

  test "the broken sum fixture falsifies the original sum_append expectation concretely" do
    {module, _beam} = Lynx.Support.SumAppendFixture.compile(broken: true)

    assert apply(module, :sum_append_requires, [[1], [2]])
    refute apply(module, :sum_append_ensures, [[1], [2]])
  end

  @tag skip: System.get_env("LYNX_BACKEND") != "shen"
  test "the quantified certificate proves the original sum append law through Lynx" do
    {module, beam} = Lynx.Support.SumAppendFixture.compile()
    proof = sum_append_proof(module)

    law = %{
      Lynx.Support.SumAppendFixture.law(proof)
      | name: {:sum_append, [Lynx.var(:l), Lynx.var(:r)]}
    }

    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  @tag skip: System.get_env("LYNX_BACKEND") != "shen"
  test "the same certificate rejects a broken sum through Lynx" do
    {module, beam} = Lynx.Support.SumAppendFixture.compile(broken: true)
    proof = sum_append_proof(module)

    law = %{
      Lynx.Support.SumAppendFixture.law(proof)
      | name: {:sum_append, [Lynx.var(:l), Lynx.var(:r)]}
    }

    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.diagnostics, &String.contains?(&1.message, ".laws.sum_append/2"))
           end),
           inspect(reports, pretty: true)
  end

  defp sum_append_proof(module) do
    Path.expand("../../Shen/proofs/sum_append.sexp", __DIR__)
    |> File.read!()
    |> String.replace("Elixir.SumProofsTest", Atom.to_string(module))
    |> String.replace("sum_append:requires", "sum_append_requires")
    |> String.replace("sum_append:ensures", "sum_append_ensures")
  end
end
