# Exercise the original example through the live backend, not the fixture API.
ExUnit.start(autorun: false)

{:ok, {:__block__, _, expressions}} =
  Code.string_to_quoted(File.read!("examples/otp/rand.exs"))

module_ast = Enum.find(expressions, &match?({:defmodule, _, _}, &1))
[{_module, beam}] = Code.compile_quoted(module_ast, "examples/otp/rand.exs")

[proof_path, debug_dir] = System.argv()

law = %{
  name: {:shuffle_short_consumes_nothing, Enum.map([:list, :alg, :seed], &Lynx.var/1)},
  requires: :"shuffle_short_consumes_nothing:requires",
  ensures: :"shuffle_short_consumes_nothing:ensures",
  proof: File.read!(proof_path)
}

reports = Lynx.verify(beam, [law], backend: :shen, cache: false, debug_dir: debug_dir)
IO.inspect(reports, pretty: true, limit: :infinity)
unless reports != [] and Enum.all?(reports, &(&1.status == :ok)), do: System.halt(1)
