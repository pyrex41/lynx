defmodule Lynx.ShenStateParityTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  test "sequential dictionary operations and fresh references agree with OTP" do
    {module, beam} =
      compile_elixir("""
      def observe() do
        first = make_ref()
        previous = :erlang.put(:key, 1)
        :erlang.put(:float_key, 1.0)
        exact_integer = :erlang.get_keys(1)
        exact_float = :erlang.get_keys(1.0)
        read = :erlang.get(:key)
        removed = :erlang.erase(:key)
        missing = :erlang.get(:key)
        second = make_ref()
        {previous, exact_integer, exact_float, read, removed, missing,
         first !== second, self() === self(), is_reference(first), is_pid(self())}
      end

      def ensures() do
        {previous, exact_integer, exact_float, read, removed, missing,
         distinct_refs, stable_self, reference, pid} = observe()

        previous === :undefined and exact_integer === [:key] and
          exact_float === [:float_key] and read === 1 and removed === 1 and
          missing === :undefined and distinct_refs and stable_self and reference and pid
      end

      def wrong(), do: not ensures()
      """)

    otp = isolated_apply(module, :observe, [])

    assert otp == {
             :undefined,
             [:key],
             [:float_key],
             1,
             1,
             :undefined,
             true,
             true,
             true,
             true
           }

    law = %{name: {:state_semantics, []}, ensures: :ensures, proof: "(normalize)"}
    opts = [backend: :shen, cache: false]
    assert [%{status: :ok} | _] = reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok))
    assert Enum.any?(Lynx.verify(beam, [%{law | ensures: :wrong}], opts), &(&1.status == :error))
  end

  test "a conditional state example agrees with OTP and proves its input bound" do
    {module, beam} =
      compile_elixir("""
      def requires(value), do: is_integer(value) and value >= 0

      def ensures(value) do
        old = :erlang.put(:value, value)
        read = :erlang.get(:value)
        removed = :erlang.erase(:value)
        old === :undefined and read === value and removed === value and
          :erlang.get(:value) === :undefined
      end

      def law(value), do: value >= 0
      def wrong(value), do: value < 0
      """)

    for value <- [0, 1, 1_000_000] do
      assert isolated_apply(module, :ensures, [value])
    end

    law = %{
      name: {:dictionary_roundtrip, [Lynx.var(:value)]},
      requires: :requires,
      ensures: :law,
      proof:
        ~s|(cases-integer "value" (cases-integer-bound "value" "0" (vacuous) (normalize)) (vacuous))|
    }

    opts = [backend: :shen, cache: false]
    assert [%{status: :ok} | _] = reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok))
    assert Enum.any?(Lynx.verify(beam, [%{law | ensures: :wrong}], opts), &(&1.status == :error))

    assert Enum.any?(
             Lynx.verify(beam, [Map.delete(law, :requires)], opts),
             &(&1.status == :error)
           )
  end

  @tag :tmp_dir
  test "dictionary certificates prove the original checks for arbitrary Erlang terms",
       %{tmp_dir: directory} do
    file = Path.join(directory, "shen_dictionary_roundtrip.erl")

    File.write!(file, """
    -module(shen_dictionary_roundtrip).
    -export([put_get/2, erase_get/1, wrong_key/2, bare_get/2]).
    put_get(Key, Value) -> put(Key, Value), get(Key) =:= Value.
    erase_get(Key) -> erase(Key), get(Key) =:= undefined.
    wrong_key(Key, Value) -> put(Key, Value), get(Value) =:= Value.
    bare_get(Key, Value) -> put(Key, Value), get(Key).
    """)

    assert {:ok, module, beam} =
             :compile.file(String.to_charlist(file), [:binary, :debug_info, :return_errors])

    assert {:module, ^module} = :code.load_binary(module, String.to_charlist(file), beam)
    assert isolated_apply(module, :put_get, [{:key, 1}, false]) === true
    assert isolated_apply(module, :erase_get, [make_ref()]) === true
    assert isolated_apply(module, :wrong_key, [:key, :value]) === false
    assert isolated_apply(module, :bare_get, [:key, false]) === false

    put = %{
      name: {:put_get, [Lynx.var(:key), Lynx.var(:value)]},
      ensures: :put_get,
      proof: "(dictionary-roundtrip put_get)"
    }

    erase = %{
      name: {:erase_get, [Lynx.var(:key)]},
      ensures: :erase_get,
      proof: "(dictionary-roundtrip erase_get)"
    }

    opts = [backend: :shen, cache: false]
    assert [%{status: :ok} | _] = reports = Lynx.verify(beam, [put, erase], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for helper <- [:wrong_key, :bare_get] do
      assert Enum.any?(Lynx.verify(beam, [%{put | ensures: helper}], opts), fn report ->
               report.status == :error
             end)
    end
  end

  defp isolated_apply(module, function, args) do
    parent = self()
    tag = make_ref()
    spawn(fn -> send(parent, {tag, apply(module, function, args)}) end)
    assert_receive {^tag, result}, 1_000
    result
  end

  defp compile_elixir(body) do
    name = "LynxShenStateParity#{System.unique_integer([:positive, :monotonic])}"

    [{module, beam}] =
      Code.compile_string("defmodule #{name} do\n@compile :debug_info\n#{body}\nend\n")

    {module, beam}
  end
end
