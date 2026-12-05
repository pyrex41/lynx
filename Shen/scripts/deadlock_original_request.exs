# Emit the Shen verify envelope for examples/errors/deadlock.exs.
# The example source is not modified. Its registered law is translated and
# not executed, so the false Lean proof is not treated as a verdict.
defmodule DeadlockOriginalRequest do
  def emit(path) do
    ExUnit.start(autorun: false)
    Code.compile_file("examples/errors/deadlock.exs")
    {laws, translation} = embedded_law()

    files =
      translation
      |> Lynx.Translation.new()
      |> Lynx.Translation.add(Lynx.Bytecode.fetch!(DeadlockTest))
      |> Lynx.Translation.verify(DeadlockTest, laws)
      |> Lynx.Translation.assemble()
      |> inline_literals()

    request = %{
      "command" => "verify",
      "version" => "1.0",
      "options" => %{},
      "files" => files
    }

    File.write!(path, JSON.encode!(request))
  end

  defp embedded_law do
    {:ok, {_, [{:abstract_code, {_, forms}}]}} =
      :beam_lib.chunks(Lynx.Bytecode.fetch!(DeadlockTest), [:abstract_code])

    args =
      Enum.find_value(forms, fn
        {:function, _, _, _, clauses} ->
          Enum.find_value(clauses, fn
            {:clause, _, _, _,
             [{:call, _, {:remote, _, {:atom, _, Lynx.Case}, {:atom, _, :__verify__}}, args}]} ->
              args

            _ ->
              nil
          end)

        _ ->
          nil
      end)

    [_, _, laws, translation, _options] = args
    {:value, laws, _} = :erl_eval.expr(laws, [])
    {:value, translation, _} = :erl_eval.expr(translation, [])
    {laws, translation}
  end

  defp inline_literals(%{"kind" => kind} = node) when kind in ~w(cons tuple map bitstring) do
    node |> Map.delete("pooled") |> inline_fields()
  end

  defp inline_literals(node) when is_map(node), do: inline_fields(node)
  defp inline_literals(nodes) when is_list(nodes), do: Enum.map(nodes, &inline_literals/1)
  defp inline_literals(value), do: value

  defp inline_fields(node), do: Map.new(node, fn {key, value} -> {key, inline_literals(value)} end)
end

path = System.argv() |> Enum.reject(&(&1 == "--")) |> List.first()
DeadlockOriginalRequest.emit(path)
