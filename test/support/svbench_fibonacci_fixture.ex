defmodule Lynx.Support.SVBenchFibonacciFixture do
  @moduledoc false

  def compile(opts \\ []) do
    name = String.to_atom("Elixir.SVBenchFibonacciFixture#{System.unique_integer([:positive])}")
    path = Path.expand("../../examples/svbench/recursive/fibonacci.exs", __DIR__)
    {:__block__, _, declarations} = Code.string_to_quoted!(File.read!(path), file: path)

    {:defmodule, _, [_, [do: {:__block__, _, body}]]} =
      Enum.find(declarations, &match?({:defmodule, _, _}, &1))

    fibonacci = Enum.filter(body, &match?({:def, _, _}, &1))

    [{:laws, _, [_, [do: {:__block__, _, laws}]]}] =
      Enum.filter(body, &match?({:laws, _, _}, &1))

    {:law, _, [{:fibonacci02, _, nil}, options]} =
      Enum.find(laws, &match?({:law, _, [{:fibonacci02, _, nil}, _]}, &1))

    fibonacci =
      if Keyword.get(opts, :broken, false) do
        Macro.prewalk(fibonacci, fn
          {:+, meta, [{:fibonacci, _, _}, {:fibonacci, _, _}] = operands} ->
            {:-, meta, operands}

          node ->
            node
        end)
      else
        fibonacci
      end

    module =
      quote do
        defmodule unquote(name) do
          @compile :debug_info
          unquote_splicing(fibonacci)

          def fibonacci02_ensures, do: unquote(Keyword.fetch!(options, :expects))
        end
      end

    [{^name, beam}] = Code.compile_quoted(module, path)
    {name, beam}
  end

  def law(proof) when is_binary(proof) do
    %{
      name: {:fibonacci02, []},
      ensures: :fibonacci02_ensures,
      proof: proof
    }
  end

  def verify(beam, proof) do
    Lynx.verify(beam, [law(proof)], backend: :shen, cache: false)
  end
end
