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
end
