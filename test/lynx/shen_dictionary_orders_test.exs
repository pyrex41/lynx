defmodule Lynx.ShenDictionaryOrdersTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  test "dictionary enumeration is unordered and agrees with OTP" do
    {module, beam} =
      compile_elixir("""
      def observe() do
        :erlang.put(:alpha, 1)
        :erlang.put(:beta, 1)
        :erlang.put(:gamma, 2)
        keys = :erlang.get_keys()
        matching = :erlang.get_keys(1)
        entries = :erlang.get()

        {
          length(keys) === 3 and :lists.member(:alpha, keys) and
            :lists.member(:beta, keys) and :lists.member(:gamma, keys),
          length(matching) === 2 and :lists.member(:alpha, matching) and
            :lists.member(:beta, matching),
          length(entries) === 3 and :lists.member({:alpha, 1}, entries) and
            :lists.member({:beta, 1}, entries) and :lists.member({:gamma, 2}, entries)
        }
      end

      def ensures(), do: observe() === {true, true, true}
      def wrong(), do: observe() === {false, false, false}
      def fixed_order() do
        :erlang.put(:alpha, 1)
        :erlang.put(:beta, 1)
        :erlang.put(:gamma, 2)
        :erlang.get_keys() === [:gamma, :beta, :alpha]
      end
      """)

    assert isolated_apply(module, :observe, []) === {true, true, true}

    opts = [backend: :shen, cache: false]
    law = %{name: {:enumeration, []}, ensures: :ensures, proof: "(all-dictionary-orders)"}
    assert [%{status: :ok} | _] = reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    assert Enum.any?(
             Lynx.verify(beam, [%{law | proof: "(normalize)"}], opts),
             &(&1.status == :error)
           )

    assert Enum.any?(
             Lynx.verify(beam, [%{law | ensures: :fixed_order}], opts),
             &(&1.status == :error)
           )

    assert Enum.any?(Lynx.verify(beam, [%{law | ensures: :wrong}], opts), &(&1.status == :error))
  end

  test "a caught exception preserves dictionary data written before it" do
    {module, beam} =
      compile_elixir("""
      def observe() do
        :erlang.put(:existing, :before)

        caught =
          try do
            :erlang.put(:new, :written)
            throw(:failure)
          catch
            :throw, :failure -> :caught
          end

        {caught, :erlang.get(:existing), :erlang.get(:new)}
      end

      def ensures(), do: observe() === {:caught, :before, :written}
      """)

    assert isolated_apply(module, :observe, []) === {:caught, :before, :written}

    law = %{name: {:exception_dictionary, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)

    assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
           inspect(reports, pretty: true)
  end

  defp isolated_apply(module, function, args) do
    parent = self()
    tag = make_ref()
    spawn(fn -> send(parent, {tag, apply(module, function, args)}) end)
    assert_receive {^tag, result}, 1_000
    result
  end

  defp compile_elixir(body) do
    name = "LynxShenDictionaryOrders#{System.unique_integer([:positive, :monotonic])}"

    [{module, beam}] =
      Code.compile_string("defmodule #{name} do\n@compile :debug_info\n#{body}\nend")

    {module, beam}
  end
end
