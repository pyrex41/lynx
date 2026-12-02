# Generate the standalone probe fixture from the existing example's actual
# module, sum implementation and law helper. The proof text is deliberately
# inert: concurrent_probe.py reports exploration data, never a proof verdict.
ExUnit.start(autorun: false)

{:ok, {:__block__, _, expressions}} =
  Code.string_to_quoted(File.read!("examples/concurrency/workers.exs"))

module_ast = Enum.find(expressions, &match?({:defmodule, _, _}, &1))
[{module, beam}] = Code.compile_quoted(module_ast)

law = %{
  name: {:sum_workers_is_three, []},
  ensures: :"sum_workers_is_three:ensures",
  proof: "(normalize)"
}

files =
  Lynx.Translation.new()
  |> Lynx.Translation.add(beam)
  |> Lynx.Translation.verify(module, [law])
  |> Lynx.Translation.assemble()

[path] = System.argv()
File.write!(path, JSON.encode!(%{version: "1.0", files: files}))
