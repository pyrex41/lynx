defmodule Lynx.Support.SVBenchFibonacciFixture do
  @moduledoc false

  def compile(opts \\ []) do
    broken? = Keyword.get(opts, :broken, false)
    name = String.to_atom("Elixir.SVBenchFibonacciFixture#{System.unique_integer([:positive])}")

    fibonacci =
      if broken? do
        quote do
          def fibonacci(n) when n < 1, do: 0
          def fibonacci(1), do: 1
          def fibonacci(n), do: fibonacci(n - 1) - fibonacci(n - 2)
        end
      else
        quote do
          def fibonacci(n) when n < 1, do: 0
          def fibonacci(1), do: 1
          def fibonacci(n), do: fibonacci(n - 1) + fibonacci(n - 2)
        end
      end

    module =
      quote do
        defmodule unquote(name) do
          @compile :debug_info
          unquote(fibonacci)

          def fibonacci02_ensures, do: fibonacci(9) == 34
        end
      end

    [{^name, beam}] = Code.compile_quoted(module, __ENV__.file)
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
