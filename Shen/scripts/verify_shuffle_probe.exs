# Exercise the original example through the live backend, not the fixture API.
ExUnit.start(autorun: false)

{:ok, {:__block__, _, expressions}} =
  Code.string_to_quoted(File.read!("examples/otp/rand.exs"))

module_ast = Enum.find(expressions, &match?({:defmodule, _, _}, &1))
[proof_path, debug_dir | flags] = System.argv()
mutated? = "--mutate-expectation" in flags

module_ast =
  if mutated? do
    {changed, count} =
      Macro.prewalk(module_ast, 0, fn
        {:def, meta, [{:shuffle_unchanged, _, _} = head, [do: body]]}, count ->
          {body, replaced} =
            Macro.prewalk(body, 0, fn
              {:===, eq_meta, args}, n -> {{:!==, eq_meta, args}, n + 1}
              node, n -> {node, n}
            end)

          {{:def, meta, [head, [do: body]]}, count + replaced}

        node, count ->
          {node, count}
      end)

    if count != 1, do: raise("expected exactly one shuffle expectation mutation, got #{count}")
    changed
  else
    module_ast
  end

[{module, beam}] = Code.compile_quoted(module_ast, "examples/otp/rand.exs")

if mutated? do
  args = [[], :default, {1, 2, 3}]
  true = apply(module, :shuffle_returns, args)
  false = apply(module, :shuffle_unchanged, args)
end

law = %{
  name: {:shuffle_short_consumes_nothing, Enum.map([:list, :alg, :seed], &Lynx.var/1)},
  requires: :"shuffle_short_consumes_nothing:requires",
  ensures: :"shuffle_short_consumes_nothing:ensures",
  proof: File.read!(proof_path)
}

reports = Lynx.verify(beam, [law], backend: :shen, cache: false, debug_dir: debug_dir)
IO.inspect(reports, pretty: true, limit: :infinity)
accepted? = reports != [] and Enum.all?(reports, &(&1.status == :ok))
if accepted? == mutated?, do: System.halt(1)

if mutated? do
  unless Enum.any?(reports, fn report ->
           Enum.any?(report.diagnostics, fn diagnostic ->
             String.contains?(
               diagnostic.message,
               "certificate does not prove the original Lynx theorem"
             ) and
               String.contains?(diagnostic.message, "shuffle_short_consumes_nothing/3")
           end)
         end),
         do: raise("mutation did not reach the expected theorem rejection")
else
  unless Enum.any?(reports, fn report ->
           Enum.any?(report.theorems, &(&1.name == "shuffle_short_consumes_nothing/3"))
         end),
         do: raise("expected original short-shuffle theorem in accepted report")
end
