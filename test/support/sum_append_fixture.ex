defmodule Lynx.Support.SumAppendFixture do
  @moduledoc false

  alias Lynx.Translation

  @example Path.expand("../../examples/sum.exs", __DIR__)

  def compile(opts \\ []) do
    broken? = Keyword.get(opts, :broken, false)
    source = File.read!(@example)
    {:ok, quoted} = Code.string_to_quoted(source, file: @example)

    {:defmodule, _, [_name, [do: body]]} =
      quoted
      |> block_expressions()
      |> Enum.find(&match?({:defmodule, _, _}, &1))

    definitions =
      body
      |> block_expressions()
      |> Enum.filter(fn
        {kind, _, [{name, _, _} | _]} when kind in [:def, :defp] ->
          name in [:sum, :is_integer_list]

        _ ->
          false
      end)

    definitions =
      if broken? do
        Enum.map(definitions, fn
          {:def, meta, [{:sum, head_meta, [[{:|, cons_meta, [head, tail]}]]}, [do: body]]} ->
            broken_body =
              quote do
                if unquote(tail) == [], do: unquote(body) + 1, else: unquote(body)
              end

            {:def, meta, [{:sum, head_meta, [[{:|, cons_meta, [head, tail]}]]}, [do: broken_body]]}

          definition ->
            definition
        end)
      else
        definitions
      end

    name = String.to_atom("Elixir.LynxSumAppendFixture#{System.unique_integer([:positive, :monotonic])}")

    module_ast =
      quote do
        defmodule unquote(name) do
          @compile :debug_info
          unquote_splicing(definitions)

          def sum_append_requires(left, right),
            do: is_integer_list(left) and is_integer_list(right)

          def sum_append_ensures(left, right),
            do: sum(left) + sum(right) == sum(left ++ right)
        end
      end

    [{^name, beam}] = Code.compile_quoted(module_ast, @example)
    {name, beam}
  end

  def law(proof) when is_binary(proof) do
    %{
      name: {:sum_append, [Lynx.var(:left), Lynx.var(:right)]},
      requires: :sum_append_requires,
      ensures: :sum_append_ensures,
      proof: proof
    }
  end

  def request(beam, proof) do
    Translation.new()
    |> Translation.add(beam)
    |> Translation.verify(beam_module(beam), [law(proof)])
    |> Translation.assemble()
  end

  defp beam_module(beam) do
    {:ok, {module, _}} = :beam_lib.chunks(beam, [])
    module
  end

  defp block_expressions({:__block__, _, expressions}), do: expressions
  defp block_expressions(expression), do: [expression]
end
