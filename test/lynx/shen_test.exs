defmodule Lynx.ShenTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  alias Lynx.Translation

  @fixture Path.expand("../fixtures/translations/sum.erl", __DIR__)

  setup_all do
    {:ok, :sum, beam} =
      :compile.file(String.to_charlist(@fixture), [:binary, :debug_info, :return_errors])

    {:ok, {:sum, [debug_info: {:debug_info_v1, backend, data}]}} =
      :beam_lib.chunks(beam, [:debug_info])

    {:ok, core} = backend.debug_info(:core_v1, :sum, data, [])

    certificates = %{
      sum_empty: "(normalize)",
      sum_singleton: ~s|(cases-integer "x" (normalize) (vacuous))|,
      sum_empty_again: ~s|(use "Erlang.sum.laws" "sum_empty" 0)|
    }

    # Change only the proof payloads of the existing upstream source laws.
    laws =
      for %{name: {name, _}} = law <- Lynx.Support.Fixtures.laws(core) do
        %{law | proof: Map.fetch!(certificates, name)}
      end

    {:ok, beam: beam, laws: laws}
  end

  test "the original Erlang fixture and its OTP dependency verify through Shen", context do
    reports = Lynx.verify(context.beam, context.laws, backend: :shen)

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    assert Enum.all?(reports, &(&1.cached == false))
    assert Enum.any?(reports, &(&1.module == "Erlang.lists"))

    assert %{theorems: theorems} = Enum.find(reports, &(&1.module == "Erlang.sum.laws"))

    assert Enum.map(theorems, & &1.name) == [
             "sum_empty/0",
             "sum_singleton/1",
             "sum_empty_again/0"
           ]
  end

  @tag :tmp_dir
  test "the backend receives exactly upstream assembled bodies and law predicates", context do
    expected =
      Translation.new()
      |> Translation.add(context.beam)
      |> Translation.verify(:sum, context.laws)
      |> Translation.assemble()

    reports =
      Lynx.verify(context.beam, context.laws, backend: :shen, debug_dir: context.tmp_dir)

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    request = context.tmp_dir |> Path.join("request.json") |> File.read!() |> JSON.decode!()

    assert %{"command" => "verify", "version" => "1.0", "files" => ^expected} = request

    assert %{"contents" => [_empty, singleton, _again]} =
             Enum.find(request["files"], &(&1["module"] == "Erlang.sum.laws"))

    assert %{
             "requires" => %{"name" => "sum_singleton_requires"},
             "ensures" => %{"name" => "sum_singleton_ensures"},
             "params" => ["x"]
           } = singleton
  end

  test "an invalid certificate fails without changing the source theorem", context do
    [empty | _] = context.laws
    reports = Lynx.verify(context.beam, [%{empty | proof: "(vacuous)"}], backend: :shen)
    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)

    assert Enum.any?(
             reports,
             &Enum.any?(&1.diagnostics, fn diagnostic -> diagnostic.severity == :error end)
           )
  end

  @tag :tmp_dir
  test "Erlang map next verifies shared inputs and blocks conflicting list semantics", context do
    {module, beam} =
      compile_erlang!(
        """
        -module(shen_live_map_next).
        -export([shared/0, list_error/0]).

        shared() ->
            maps:next(none) =:= none andalso
            maps:next({key, value, arbitrary_tail}) =:= {key, value, arbitrary_tail}.

        list_error() ->
            try maps:next([]) of
                _ -> false
            catch
                error:badarg -> true
            end.
        """,
        context.tmp_dir
      )

    assert {:module, ^module} = :code.load_binary(module, ~c"shen_live_map_next.erl", beam)
    assert apply(module, :shared, [])
    assert apply(module, :list_error, [])

    law = %{name: {:shared, []}, ensures: :shared, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    assert Enum.any?(reports, &Enum.any?(&1.theorems, fn entry -> entry.name == "shared/0" end))

    list_law = %{law | name: {:list_error, []}, ensures: :list_error}
    reports = Lynx.verify(beam, [list_law], backend: :shen, cache: false)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.diagnostics, &String.contains?(&1.message, ".laws.list_error/0"))
           end),
           inspect(reports, pretty: true)
  end

  test "map-order verification shares the source requirement's order with its expectation" do
    {module, beam} =
      compile_elixir("""
      def input(), do: %{a: 1, b: 2}
      def ordered_keys(), do: :maps.keys(input()) === [:a, :b]
      def matching_values(), do: :maps.values(input()) === [1, 2]
      def reversed_values(), do: :maps.values(input()) === [2, 1]
      """)

    ordered = apply(module, :ordered_keys, [])
    assert apply(module, :matching_values, []) == ordered
    assert apply(module, :reversed_values, []) == not ordered

    law = %{
      name: {:matching_order, []},
      requires: :ordered_keys,
      ensures: :matching_values,
      proof: "(all-map-orders)"
    }

    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.theorems, &(&1.name == "matching_order/0"))
           end)

    wrong = %{law | name: {:wrong_order, []}, ensures: :reversed_values}
    reports = Lynx.verify(beam, [wrong], backend: :shen, cache: false)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.diagnostics, &String.contains?(&1.message, ".laws.wrong_order/0"))
           end),
           inspect(reports, pretty: true)
  end

  @tag :tmp_dir
  test "closed Erlang map folds check callback results for every order", context do
    {module, beam} =
      compile_erlang!(
        ~S"""
        -module(shen_live_map_fold).
        -export([total/0, prescribed_order/0]).

        input() -> #{a => 1, b => 2}.

        total() ->
            maps:fold(fun(_Key, Value, Acc) -> Acc + Value end, 0, input()) =:= 3.

        prescribed_order() ->
            maps:fold(fun(Key, _Value, Acc) -> [Key | Acc] end, [], input()) =:= [a, b].
        """,
        context.tmp_dir
      )

    assert {:module, ^module} = :code.load_binary(module, ~c"shen_live_map_fold.erl", beam)
    assert apply(module, :total, [])

    law = %{name: {:fold_total, []}, ensures: :total, proof: "(all-map-orders)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.theorems, &(&1.name == "fold_total/0"))
           end)

    wrong = %{law | name: {:fixed_fold_order, []}, ensures: :prescribed_order}
    reports = Lynx.verify(beam, [wrong], backend: :shen, cache: false)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.diagnostics, &String.contains?(&1.message, ".laws.fixed_fold_order/0"))
           end),
           inspect(reports, pretty: true)
  end

  @tag :tmp_dir
  test "closed Erlang map filters check result and exceptions for every order", context do
    {module, beam} =
      compile_erlang!(
        ~S"""
        -module(shen_live_map_filter).
        -export([keeps_even/0, fixed_error/0]).

        input() -> #{a => 1, b => 2, c => 3}.

        keeps_even() ->
            maps:filter(fun(_Key, Value) -> Value rem 2 =:= 0 end, input()) =:= #{b => 2}.

        fixed_error() ->
            try maps:filter(fun(Key, _Value) -> throw(Key) end, input()) of
                _ -> false
            catch
                throw:Key -> Key =:= a
            end.
        """,
        context.tmp_dir
      )

    assert {:module, ^module} = :code.load_binary(module, ~c"shen_live_map_filter.erl", beam)
    assert apply(module, :keeps_even, [])

    law = %{name: {:keeps_even, []}, ensures: :keeps_even, proof: "(all-map-orders)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.theorems, &(&1.name == "keeps_even/0"))
           end)

    wrong = %{law | name: {:fixed_filter_error, []}, ensures: :fixed_error}
    reports = Lynx.verify(beam, [wrong], backend: :shen, cache: false)

    assert Enum.any?(reports, fn report ->
             Enum.any?(
               report.diagnostics,
               &String.contains?(&1.message, ".laws.fixed_filter_error/0")
             )
           end),
           inspect(reports, pretty: true)
  end

  @tag :tmp_dir
  test "closed Erlang map intersection preserves callback argument order", context do
    {module, beam} =
      compile_erlang!(
        ~S"""
        -module(shen_live_map_intersection).
        -export([difference/0]).

        difference() ->
            Left = #{a => 3, b => 8, left_only => 4},
            Right = #{a => 1, b => 10},
            maps:intersect_with(fun(_Key, L, R) -> L - R end, Left, Right) =:=
                #{a => 2, b => -2}.
        """,
        context.tmp_dir
      )

    assert {:module, ^module} = :code.load_binary(module, ~c"shen_live_map_intersection.erl", beam)
    assert apply(module, :difference, [])

    law = %{name: {:difference, []}, ensures: :difference, proof: "(all-map-orders)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    assert Enum.any?(reports, fn report ->
             Enum.any?(report.theorems, &(&1.name == "difference/0"))
           end)
  end

  @tag :tmp_dir
  test "closed Erlang map merges keep keys from both inputs", context do
    {module, beam} =
      compile_erlang!(
        ~S"""
        -module(shen_live_map_merge).
        -export([merged/0, wide/0]).

        merged() ->
            Left = #{a => 3, b => 8, left_only => 4},
            Right = #{a => 1, b => 10, right_only => 5},
            maps:merge_with(fun(_Key, L, R) -> L - R end, Left, Right) =:=
                #{a => 2, b => -2, left_only => 4, right_only => 5}.

        wide() ->
            Left = #{shared => 9, a => 1, b => 2, c => 3, d => 4, e => 5, f => 6},
            Right = #{shared => 4, h => 8, i => 9, j => 10, k => 11, l => 12, m => 13},
            Result = maps:merge_with(fun(_Key, L, R) -> L - R end, Left, Right),
            map_size(Result) =:= 13 andalso maps:get(shared, Result) =:= 5.
        """,
        context.tmp_dir
      )

    assert {:module, ^module} = :code.load_binary(module, ~c"shen_live_map_merge.erl", beam)
    for expectation <- [:merged, :wide] do
      assert apply(module, expectation, [])

      law = %{name: {expectation, []}, ensures: expectation, proof: "(all-map-orders)"}
      reports = Lynx.verify(beam, [law], backend: :shen, cache: false)

      assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

      assert Enum.any?(reports, fn report ->
               Enum.any?(report.theorems, &(&1.name == "#{expectation}/0"))
             end)
    end
  end

  test "a sequential Core case keeps state and uses its guard" do
    {_module, beam} =
      compile_elixir("""
      def ensures() do
        previous = :erlang.put(:lynx_key, 7)
        case previous do
          value when value === :undefined -> :erlang.get(:lynx_key) === 7
          _ -> false
        end
      end
      """)

    law = %{name: {:guard_dictionary, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "sequential catch retains dictionary state from the protected computation" do
    {_module, beam} =
      compile_elixir("""
      def ensures() do
        try do
          :erlang.put(:lynx_key, 7)
          throw(:failure)
        catch
          :throw, :failure -> :erlang.get(:lynx_key) === 7
        end
      end
      """)

    law = %{name: {:catch_dictionary, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "a closed process dictionary law runs from a fresh sequential environment" do
    {_module, beam} =
      compile_elixir("""
      def ensures() do
        first = :erlang.put(:lynx_key, 1)
        previous = :erlang.put(:lynx_key, 2)
        read = :erlang.get(:lynx_key)
        keys = :erlang.get_keys()
        matching_keys = :erlang.get_keys(2)
        unmatched_keys = :erlang.get_keys("2")
        removed = :erlang.erase(:lynx_key)
        missing = :erlang.get(:lynx_key)
        {first, previous, read, keys, matching_keys, unmatched_keys, removed, missing} ===
          {:undefined, 1, 2, [:lynx_key], [:lynx_key], [], 2, :undefined}
      end
      """)

    law = %{name: {:dictionary, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  @tag :process_dictionary_exact_numeric_values
  test "process dictionary value lookup distinguishes integer and float exactly" do
    {module, beam} =
      compile_elixir("""
      def observed_keys() do
        :erlang.put(:lynx_integer_value, 1)
        :erlang.put(:lynx_float_value, 1.0)
        {:erlang.get_keys(1), :erlang.get_keys(1.0)}
      end

      def exact_value_keys(), do: observed_keys() === {[:lynx_integer_value], [:lynx_float_value]}
      """)

    law = %{name: {:exact_value_keys, []}, ensures: :exact_value_keys, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    parent = self()
    tag = make_ref()

    spawn(fn -> send(parent, {tag, apply(module, :observed_keys, [])}) end)

    assert_receive {^tag, {[:lynx_integer_value], [:lynx_float_value]}}, 1_000
  end

  test "a translated sequential law observes stable self and fresh references" do
    {_module, beam} =
      compile_elixir("""
      def ensures() do
        pid = self()
        first = make_ref()
        :erlang.put(first, pid)
        second = make_ref()
        stored = :erlang.get(first)
        is_pid(stored) and is_reference(second) and self() === stored and first !== second and
          node() === :nonode@nohost and node(stored) === node() and node(second) === node()
      end
      """)

    law = %{name: {:reference_identity, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "process dictionary enumeration checks all orders rather than insertion order" do
    {_module, beam} =
      compile_elixir("""
      def all_keys() do
        populate()
        keys = :erlang.get_keys(1)
        length(keys) === 3 and :lists.member(:alpha, keys) and
          :lists.member(:beta, keys) and :lists.member(:gamma, keys)
      end

      def fixed_order() do
        populate()
        :erlang.get_keys() === [:gamma, :beta, :alpha]
      end

      def separate_dictionary() do
        :erlang.put(:left, 2)
        :erlang.put(:right, 3)
        entries = :erlang.get()
        map_keys = :maps.keys(%{left: 2, right: 3})
        length(entries) === 2 and :lists.member({:left, 2}, entries) and
          :lists.member({:right, 3}, entries) and length(map_keys) === 2 and
          :lists.member(:left, map_keys) and :lists.member(:right, map_keys)
      end

      def fixed_map_order() do
        :erlang.put(:left, 2)
        :maps.keys(%{left: 2, right: 3}) === [:left, :right]
      end

      defp populate() do
        :erlang.put(:alpha, 1)
        :erlang.put(:beta, 1)
        :erlang.put(:gamma, 1)
      end
      """)

    law = %{name: {:dictionary_orders, []}, ensures: :all_keys, proof: "(all-dictionary-orders)"}
    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    conditional = %{law | ensures: :separate_dictionary} |> Map.put(:requires, :fixed_order)
    reports = Lynx.verify(beam, [conditional], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [
          %{law | proof: "(normalize)"},
          %{law | ensures: :fixed_order},
          %{conditional | ensures: :fixed_map_order}
        ] do
      assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
    end
  end

  test "explicit set version options survive live translation" do
    {module, beam} =
      compile_elixir("""
      def ensures() do
        options = [:unused, {:version, 2}, {:version, 1}]
        empty = :sets.new(options)
        elements = :sets.from_list([1, 1.0, 1], options)
        :sets.size(empty) === 0 and :sets.size(elements) === 2 and
          :sets.is_element(1, elements) and :sets.is_element(1.0, elements)
      end

      def collapsed(), do: not ensures()
      """)

    assert apply(module, :ensures, []) == true
    assert apply(module, :collapsed, []) == false

    law = %{name: {:explicit_set_version, []}, ensures: :ensures, proof: "(normalize)"}
    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    invalid = %{law | ensures: :collapsed}
    assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
  end

  test "closed pure callbacks preserve the surrounding sequential dictionary" do
    {module, beam} =
      compile_elixir("""
      def ensures() do
        :erlang.put(:counter, 7)
        value = :erlang.get(:counter)
        callback = fn current -> current + 1 end
        outer = fn current -> invoke(callback, current) end
        invoke(callback, value) === 8 and apply_once(callback, value) === 8 and
          invoke(outer, value) === 8 and :erlang.get(:counter) === 7
      end

      defp invoke(callback, value), do: callback.(value)
      defp apply_once(callback, value), do: :erlang.apply(callback, [value])
      """)

    assert Task.await(Task.async(fn -> apply(module, :ensures, []) end)) == true

    law = %{name: {:sequential_callback, []}, ensures: :ensures, proof: "(apply-normalize)"}
    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    assert Enum.any?(Lynx.verify(beam, [%{law | proof: "(normalize)"}], opts), &(&1.status == :error))
  end

  test "closed sequential callbacks share the dictionary with their caller" do
    {module, beam} =
      compile_elixir("""
      def ensures() do
        :erlang.put(:counter, 1)
        callback = fn value -> :erlang.put(:counter, value) end
        raises = fn ->
          :erlang.put(:counter, 4)
          throw(:callback_done)
        end

        invoke(callback, 2) === 1 and apply_once(callback, 3) === 2 and
          :erlang.get(:counter) === 3 and catches(raises) and
          apply_once(callback, 5) === 4 and invoke_named(__MODULE__, :store, [6]) === 5 and
          apply_once(capture(__MODULE__, :store, 1), 7) === 6 and :erlang.get(:counter) === 7
      end

      def store(value), do: :erlang.put(:counter, value)
      def requires_writer(), do: invoke_named(__MODULE__, :store, [8]) === :undefined
      def requires_false(), do: not requires_writer()
      def requires_missing(), do: invoke_named(__MODULE__, :not_in_table, [8]) === :undefined
      def fresh_dictionary(), do: :erlang.get(:counter) === :undefined
      def false_expectation(), do: false

      def nested_callbacks() do
        :erlang.put(:counter, 1)
        inner = fn value -> :erlang.put(:counter, value) end
        outer = fn value ->
          :erlang.put(:outer, value)
          invoke(inner, value + 1)
        end
        relay = fn value -> invoke(outer, value) end

        invoke(relay, 2) === 1 and :erlang.get(:outer) === 2 and
          :erlang.get(:counter) === 3
      end

      def wrong_nested_callback_result(), do: not nested_callbacks()

      def order_independent_keys() do
        keys = call_once(&write_and_read_keys/0)
        length(keys) === 2 and :lists.member(:counter, keys) and :lists.member(:other, keys)
      end

      def fixed_keys_order(), do: call_once(&write_and_read_keys/0) === [:other, :counter]

      defp write_and_read_keys() do
        :erlang.put(:counter, 9)
        :erlang.put(:other, 10)
        :erlang.get_keys()
      end

      defp call_once(callback), do: callback.()
      defp invoke(callback, value), do: callback.(value)
      defp apply_once(callback, value), do: :erlang.apply(callback, [value])
      defp invoke_named(module, name, args), do: :erlang.apply(module, name, args)
      defp capture(module, name, arity), do: :erlang.make_fun(module, name, arity)

      defp catches(callback) do
        try do
          callback.()
          false
        catch
          :throw, :callback_done -> true
        end
      end
      """)

    assert Task.await(Task.async(fn -> apply(module, :nested_callbacks, []) end)) == true
    assert Task.await(Task.async(fn -> apply(module, :wrong_nested_callback_result, []) end)) == false

    law = %{name: {:effectful_callback, []}, ensures: :ensures, proof: "(apply-normalize)"}
    opts = [backend: :shen, cache: false, dynamic: [{module, :store, 1}]]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    assert Enum.any?(Lynx.verify(beam, [%{law | proof: "(normalize)"}], opts), &(&1.status == :error))

    conditional = %{law | ensures: :fresh_dictionary} |> Map.put(:requires, :requires_writer)
    vacuous = %{conditional | requires: :requires_false, ensures: :false_expectation}
    for checked <- [%{law | ensures: :nested_callbacks}, conditional, vacuous] do
      reports = Lynx.verify(beam, [checked], opts)
      assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    end

    invalid_nested = %{law | ensures: :wrong_nested_callback_result}
    assert Enum.any?(Lynx.verify(beam, [invalid_nested], opts), &(&1.status == :error))

    for requires <- [:requires_writer, :requires_missing] do
      invalid = %{vacuous | requires: requires}
      assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
    end

    orders = %{conditional | ensures: :order_independent_keys, proof: "(all-dictionary-orders)"}
    reports = Lynx.verify(beam, [orders], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [%{orders | ensures: :fixed_keys_order}, %{orders | proof: "(apply-normalize)"}] do
      assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
    end
  end

  test "integer bounds normalize reversed, inclusive, and weaker comparisons" do
    {module, beam} =
      compile_elixir("""
      def requires(number), do: is_integer(number) and number >= 0 and number <= 0x10FFFF
      def ensures(number), do: 0x110000 > number and 0 <= number and number < 0x110100
      def wrong(number), do: number > 0
      """)

    assert apply(module, :requires, [0])
    assert apply(module, :ensures, [0])
    assert apply(module, :ensures, [0x10FFFF])
    refute apply(module, :wrong, [0])

    law = %{
      name: {:integer_bounds, [Lynx.var(:number)]},
      requires: :requires,
      ensures: :ensures,
      proof: ~S|(cases-integer "number" (cases-integer-bound "number" "0" (vacuous) (cases-integer-bound "number" "1114112" (normalize) (vacuous))) (vacuous))|
    }
    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [%{law | ensures: :wrong}, Map.delete(law, :requires)] do
      assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
    end
  end

  test "integer unit divisors normalize over the original argument domain" do
    {module, beam} =
      compile_elixir("""
      def requires(number), do: is_integer(number)
      def ensures(number), do: div(number, 1) === number and rem(number, 1) === 0 and
        rem(number, -1) === 0
      def wrong(number), do: rem(number, -1) === 1
      """)

    for value <- [-123_456_789_012_345_678_901, 0, 123_456_789_012_345_678_901] do
      assert apply(module, :ensures, [value])
      refute apply(module, :wrong, [value])
    end

    law = %{
      name: {:integer_unit_divisor, [Lynx.var(:number)]},
      requires: :requires,
      ensures: :ensures,
      proof: ~S|(cases-integer "number" (normalize) (vacuous))|
    }

    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [%{law | ensures: :wrong}, Map.delete(law, :requires)] do
      assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
    end
  end

  test "integer parity is complementary for both signs through live Lynx translation" do
    {module, beam} =
      compile_example_unary_law("integer.exs", :parity_is_complementary, """
      require Integer
      def wrong(integer), do: Integer.is_even(integer) === Integer.is_odd(integer)
      """)

    for sample <- [-7, -6, 0, 1, 2] do
      assert apply(module, :ensures, [sample])
      refute apply(module, :wrong, [sample])
    end

    parity = ~s|(cases-integer-parity "integer" (normalize) (normalize))|

    law = %{
      name: {:parity_is_complementary, [Lynx.var(:integer)]},
      requires: :requires,
      ensures: :ensures,
      proof: ~s|(cases-integer "integer" #{parity} (vacuous))|
    }

    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [%{law | ensures: :wrong}, %{law | proof: parity}, Map.delete(law, :requires)] do
      assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
    end
  end

  test "finite float extrema bound every float through live Lynx translation" do
    {module, beam} =
      compile_example_unary_law("float.exs", :finite_extrema_bound_every_float, """
      def strict(number) do
        Float.min_finite() < number and number < Float.max_finite()
      end
      """)

    assert apply(module, :ensures, [Float.min_finite()])
    assert apply(module, :ensures, [Float.max_finite()])
    refute apply(module, :strict, [Float.max_finite()])

    law = %{
      name: {:finite_extrema_bound_every_float, [Lynx.var(:number)]},
      requires: :requires,
      ensures: :ensures,
      proof: File.read!(Path.expand("../../Shen/proofs/float_finite_bounds.sexp", __DIR__))
    }

    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [%{law | ensures: :strict}, Map.delete(law, :requires)] do
      assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
    end
  end

  test "effectful map folds thread dictionary state in every map order" do
    {module, beam} =
      compile_elixir("""
      def ensures() do
        :erlang.put(:total, 10)
        folded = :maps.fold(&accumulate/3, 10, %{left: 2, right: 3})
        folded === 15 and :erlang.get(:total) === 15
      end

      def fixed_order() do
        :maps.fold(fn key, _, _ -> :erlang.put(:last_key, key) end, :undefined, %{left: 2, right: 3})
        :erlang.get(:last_key) === :right
      end

      defp accumulate(_, value, previous) do
        current = :erlang.get(:total) + value
        ^previous = :erlang.put(:total, current)
        current
      end
      """)

    assert Task.await(Task.async(fn -> apply(module, :ensures, []) end)) == true
    law = %{name: {:effectful_fold, []}, ensures: :ensures, proof: "(all-dictionary-orders)"}
    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [%{law | ensures: :fixed_order}, %{law | proof: "(apply-normalize)"}] do
      assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
    end
  end

  test "effectful map filters retain dictionary writes on success and error" do
    {module, beam} =
      compile_elixir("""
      def ensures() do
        :erlang.put(:count, 0)
        filtered = :maps.filter(&keep/2, %{left: 2, right: 3})
        :erlang.get(:count) === 2 and filtered === %{right: 3}
      end

      def caught() do
        try do
          :maps.filter(fn _, _ ->
            :erlang.put(:filter_error, :recorded)
            invalid_filter_result()
          end, %{only: 1})
          false
        catch
          :error, {:case_clause, :invalid} -> :erlang.get(:filter_error) === :recorded
        end
      end

      def wrong(), do: not caught()
      defp invalid_filter_result(), do: :invalid

      defp keep(_, value) do
        :erlang.put(:count, :erlang.get(:count) + 1)
        value === 3
      end
      """)

    opts = [backend: :shen, cache: false]

    for {expectation, certificate} <- [
          {:ensures, "(all-dictionary-orders)"},
          {:caught, "(apply-normalize)"}
        ] do
      assert Task.await(Task.async(fn -> apply(module, expectation, []) end)) == true
      law = %{name: {expectation, []}, ensures: expectation, proof: certificate}
      reports = Lynx.verify(beam, [law], opts)
      assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    end

    wrong = %{name: {:wrong, []}, ensures: :wrong, proof: "(apply-normalize)"}
    assert Enum.any?(Lynx.verify(beam, [wrong], opts), &(&1.status == :error))
  end

  test "effectful map combiners receive left and right values in every order" do
    {module, beam} =
      compile_elixir("""
      def intersection() do
        :erlang.put(:calls, 0)
        result = :maps.intersect_with(&combine/3, %{a: 9, b: 8, left: 1}, %{a: 3, b: 2})
        result === %{a: 6, b: 6} and :erlang.get(:calls) === 2
      end

      def union() do
        :erlang.put(:calls, 0)
        result = :maps.merge_with(&combine/3, %{a: 9, b: 8}, %{a: 3, b: 2, right: 1})
        result === %{a: 6, b: 6, right: 1} and :erlang.get(:calls) === 2
      end

      def wide() do
        :erlang.put(:calls, 0)
        left = %{shared: 9, a: 1, b: 2, c: 3, d: 4, e: 5, f: 6}
        right = %{shared: 4, h: 8, i: 9, j: 10, k: 11, l: 12, m: 13}
        folded = :maps.merge_with(&combine/3, left, right)
        map_size(folded) === 13 and :maps.get(:shared, folded) === 5 and
          :erlang.get(:calls) === 1
      end

      def wrong(), do: not union()

      defp combine(_, left, right) do
        :erlang.put(:calls, :erlang.get(:calls) + 1)
        left - right
      end
      """)

    opts = [backend: :shen, cache: false]

    for {expectation, proof} <- [
          {:intersection, "(all-dictionary-orders)"},
          {:union, "(all-dictionary-orders)"},
          {:wide, "(apply-normalize)"}
        ] do
      assert Task.await(Task.async(fn -> apply(module, expectation, []) end)) == true
      law = %{name: {expectation, []}, ensures: expectation, proof: proof}
      reports = Lynx.verify(beam, [law], opts)
      assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    end

    wrong = %{name: {:wrong, []}, ensures: :wrong, proof: "(all-dictionary-orders)"}
    assert Enum.any?(Lynx.verify(beam, [wrong], opts), &(&1.status == :error))
  end

  test "a sequential match uses the runtime value of a scoped binary size" do
    {_module, beam} =
      compile_elixir("""
      def split_prefix(binary, count) do
        :erlang.put(:prefix_count, count)
        size = :erlang.get(:prefix_count)

        case binary do
          <<prefix::binary-size(size), tail::binary>> -> {prefix, tail}
          _ -> :no_match
        end
      end

      def ensures() do
        split_prefix("abcd", 2) === {"ab", "cd"} and split_prefix("abcd", 5) === :no_match
      end
      """)

    law = %{name: {:sequential_binary_prefix, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "translated Unicode segments and scoped splits verify through Shen" do
    {_module, beam} =
      compile_elixir("""
      def encode(scalar), do: <<scalar::utf8>>
      def split(subject, separator) do
        :binary.split(subject, separator, [{:scope, {0, 1}}, {:scope, {5, -3}}, :global])
      end

      def ensures() do
        encode(8364) === <<226, 130, 172>> and split("ababa", "a") === ["ab", "b", ""]
      end
      """)

    law = %{name: {:binary_semantics, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "translated integer min, max, and rounding preserve large values" do
    {_module, beam} =
      compile_elixir("""
      def bounds(x, y), do: {min(x, y), max(x, y)}
      def rounding(x), do: {floor(x), ceil(x), round(x), trunc(x)}

      def ensures() do
        big = 1_000_000_000_000_000_000_000_000_000_000
        bounds(big, -big) === {-big, big} and rounding(-big) === {-big, -big, -big, -big}
      end
      """)

    law = %{name: {:integer_bounds, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "translated OTP list primitives preserve exact membership and arbitrary reverse tails" do
    {_module, beam} =
      compile_elixir("""
      def reversed(list, tail), do: :lists.reverse(list, tail)
      def member(item, list), do: :lists.member(item, list)
      def keyfind(key, pos, list), do: :lists.keyfind(key, pos, list)
      def keymember(key, pos, list), do: :lists.keymember(key, pos, list)

      def ensures() do
        reversed([1, 2], :tail) === [2, 1 | :tail] and
          member(1, [1 | :tail]) and not member(:"1", [1]) and
          keyfind(:k, 2, [:skip, {1, :k}, {2, :k}]) === {1, :k} and
          keymember(:k, 2, [:skip, {1, :k}]) and not keymember(:k, 3, [{1, :k}])
      end
      """)

    law = %{name: {:list_primitives, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "bitstring case analysis distinguishes alignment over arbitrary input" do
    {module, beam} =
      compile_elixir("""
      def ensures(value), do: not is_binary(value) or <<value::binary>> === value
      def requires(value), do: is_bitstring(value) and not is_binary(value)
      def unaligned(value), do: <<value::bitstring>> === value
      def false_alignment(value), do: not is_bitstring(value) or is_binary(value)
      """)

    assert apply(module, :ensures, [<<0::1>>])
    assert apply(module, :unaligned, [<<0::1>>])
    refute apply(module, :false_alignment, [<<0::1>>])

    law = %{
      name: {:copy_binary, [Lynx.var(:value)]},
      ensures: :ensures,
      proof: ~S|(cases-bitstring "value" (normalize) (normalize) (normalize))|
    }
    unaligned = %{
      name: {:unaligned, [Lynx.var(:value)]},
      requires: :requires,
      ensures: :unaligned,
      proof: ~S|(cases-bitstring "value" (vacuous) (normalize) (vacuous))|
    }

    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law, unaligned], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    for invalid <- [%{law | ensures: :false_alignment}, Map.delete(unaligned, :requires)] do
      assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
    end
  end

  test "the String example scalar predicate classifies all Unicode ranges" do
    path = Path.expand("../../examples/elixir/string.exs", __DIR__)
    source = Code.string_to_quoted!(File.read!(path), file: path)

    {_, scalar} =
      Macro.prewalk(source, nil, fn
        {:def, _, [{:scalar?, _, [_]}, _]} = node, _acc -> {node, node}
        node, acc -> {node, acc}
      end)

    {module, beam} =
      compile_elixir(Macro.to_string(scalar) <> """

      def ensures(value) do
        expected = is_integer(value) and
          ((0 <= value and value < 0xD800) or (0xE000 <= value and value < 0x110000))
        scalar?(value) === expected
      end

      def accepts_surrogates(value) do
        expected = is_integer(value) and 0 <= value and value < 0x110000
        scalar?(value) === expected
      end
      """)

    for value <- [0, 0xD7FF, 0xD800, 0xDFFF, 0xE000, 0x10FFFF, 0x110000, -1, 1.0, :other] do
      assert apply(module, :ensures, [value])
    end

    law = %{
      name: {:unicode_scalar_ranges, [Lynx.var(:value)]},
      ensures: :ensures,
      proof: ~S"""
      (cases-integer "value"
        (cases-integer-bound "value" "0"
          (normalize)
          (cases-integer-bound "value" "55296"
            (normalize)
            (cases-integer-bound "value" "57344"
              (normalize)
              (cases-integer-bound "value" "1114112" (normalize) (normalize)))))
        (normalize))
      """
    }

    opts = [backend: :shen, cache: false]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    refute apply(module, :accepts_surrogates, [0xD800])
    invalid = %{law | ensures: :accepts_surrogates}
    assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))
  end

  test "live String codepoint matching preserves the original binary tail" do
    {module, beam} =
      compile_elixir("""
      def ensures() do
        tail = <<255, 0, 1>>
        roundtrip(0, tail) and roundtrip(127, tail) and roundtrip(128, tail) and
          roundtrip(0xD7FF, tail) and roundtrip(0xE000, tail) and
          roundtrip(0x10000, tail) and roundtrip(0x10FFFF, tail)
      end

      def wrong(), do: String.next_codepoint(<<0x1F600::utf8, 255>>) === {<<0x1F600::utf8>>, <<>>}

      def requires_tail(codepoint, tail) do
        is_integer(codepoint) and codepoint >= 0 and codepoint <= 0x10FFFF and
          (codepoint < 0xD800 or codepoint > 0xDFFF) and is_binary(tail)
      end

      def drops_tail(codepoint, tail) do
        String.next_codepoint(<<codepoint::utf8, tail::binary>>) === {<<codepoint::utf8>>, <<>>}
      end

      def binary_tail(tail), do: is_binary(tail)
      def concrete_prefix(tail), do: roundtrip(0x1F600, tail)

      defp roundtrip(codepoint, tail) do
        String.next_codepoint(<<codepoint::utf8, tail::binary>>) === {<<codepoint::utf8>>, tail}
      end
      """)

    assert apply(module, :ensures, [])
    refute apply(module, :wrong, [])

    opts = [backend: :shen, cache: false]
    law = %{name: {:unicode_prefix, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    assert Enum.any?(Lynx.verify(beam, [%{law | ensures: :wrong}], opts), &(&1.status == :error))
    refute apply(module, :drops_tail, [0x1F600, <<255, 0, 1>>])
    invalid = %{
      name: {:drops_tail, [Lynx.var(:codepoint), Lynx.var(:tail)]},
      requires: :requires_tail,
      ensures: :drops_tail,
      proof: File.read!(Path.expand("../../Shen/proofs/string_next_codepoint.sexp", __DIR__))
    }

    assert Enum.any?(Lynx.verify(beam, [invalid], opts), &(&1.status == :error))

    mixed = %{
      name: {:concrete_prefix, [Lynx.var(:tail)]},
      requires: :binary_tail,
      ensures: :concrete_prefix,
      proof: ~S|(cases-bitstring "tail" (normalize) (vacuous) (vacuous))|
    }

    assert apply(module, :concrete_prefix, [<<255, 0, 1>>])
    reports = Lynx.verify(beam, [mixed], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "symbolic UTF-8 prefix adds its known bit and byte widths" do
    {module, beam} =
      compile_elixir("""
      def requires(codepoint), do: is_integer(codepoint) and codepoint >= 128 and codepoint < 2048
      def ensures(codepoint) do
        binary = prepend(0x1F600, prepend(codepoint, prepend(codepoint, <<0, 255>>)))
        byte_size(binary) === 10 and bit_size(binary) === 80 and :erlang.size(binary) === 10
      end

      def wrong(codepoint), do: :erlang.size(prepend(0x1F600, prepend(codepoint, <<0, 255>>))) === 7
      def requires_growth(codepoint, tail) do
        is_binary(tail) and is_integer(codepoint) and codepoint >= 0 and codepoint < 0x110000 and
          (codepoint < 0xD800 or codepoint >= 0xE000)
      end

      def grows(codepoint, tail) do
        bytes = cond do
          codepoint < 128 -> 1
          codepoint < 2048 -> 2
          codepoint < 65536 -> 3
          true -> 4
        end
        binary = prepend(codepoint, tail)
        byte_size(binary) === byte_size(tail) + bytes and
          bit_size(binary) === bit_size(tail) + bytes * 8 and
          :erlang.size(binary) === :erlang.size(tail) + bytes
      end

      def wrong_growth(codepoint, tail),
        do: byte_size(prepend(codepoint, tail)) === byte_size(tail) + 3

      defp prepend(codepoint, tail), do: <<codepoint::utf8, tail::binary>>
      """)

    law = %{
      name: {:utf8_width, [Lynx.var(:codepoint)]},
      requires: :requires,
      ensures: :ensures,
      proof: ~S"""
      (cases-integer "codepoint"
        (cases-integer-bound "codepoint" "128" (vacuous)
          (cases-integer-bound "codepoint" "2048" (normalize) (vacuous)))
        (vacuous))
      """
    }

    for codepoint <- [128, 1024, 2047], do: assert(apply(module, :ensures, [codepoint]))
    opts = [backend: :shen, cache: false]
    assert Enum.all?(Lynx.verify(beam, [law], opts), &(&1.status == :ok))
    assert Enum.any?(Lynx.verify(beam, [%{law | ensures: :wrong}], opts), &(&1.status == :error))

    growth = %{
      name: {:utf8_growth, [Lynx.var(:codepoint), Lynx.var(:tail)]},
      requires: :requires_growth,
      ensures: :grows,
      proof: ~S"""
      (cases-bitstring "tail"
        (cases-integer "codepoint"
          (cases-integer-bound "codepoint" "0" (vacuous)
            (cases-integer-bound "codepoint" "128" (normalize)
              (cases-integer-bound "codepoint" "2048" (normalize)
                (cases-integer-bound "codepoint" "55296" (normalize)
                  (cases-integer-bound "codepoint" "57344" (vacuous)
                    (cases-integer-bound "codepoint" "65536" (normalize)
                      (cases-integer-bound "codepoint" "1114112" (normalize) (vacuous))))))))
          (vacuous))
        (vacuous) (vacuous))
      """
    }

    for scalar <- [0, 127, 128, 2047, 2048, 0xD7FF, 0xE000, 65535, 65536, 0x10FFFF] do
      assert apply(module, :grows, [scalar, <<>>])
      assert apply(module, :grows, [scalar, <<255, 0, 1>>])
    end

    refute apply(module, :wrong_growth, [0x1F600, <<255, 0, 1>>])
    assert Enum.all?(Lynx.verify(beam, [growth], opts), &(&1.status == :ok))
    assert Enum.any?(Lynx.verify(beam, [%{growth | ensures: :wrong_growth}], opts), &(&1.status == :error))
  end

  test "translated OTP hex checks both modes for every byte and a longer binary" do
    {module, beam} =
      compile_elixir("""
      def requires(mode), do: mode === :uppercase or mode === :lowercase
      def requires_byte(byte, mode), do: requires(mode) and is_integer(byte) and byte >= 0 and byte < 256
      def ensures(mode), do: hex_contract(<<0, 171, 255>>, mode)
      def every_byte(byte, mode), do: hex_contract(<<byte>>, mode)

      defp hex_contract(bytes, mode) do
        encoded = :binary.encode_hex(bytes, mode)
        :binary.decode_hex(encoded) === bytes and byte_size(encoded) === 2 * byte_size(bytes)
      end

      def incomplete(mode), do: ensures(mode) and mode === :uppercase
      """)

    law = %{
      name: {:hex_mode, [Lynx.var(:mode)]},
      requires: :requires,
      ensures: :ensures,
      proof: hex_mode_cases("(normalize)")
    }

    byte_cases = integer_range_cases("byte", 0, 256)

    checked_byte = """
    (cases-integer "byte"
      (cases-integer-bound "byte" "0" (vacuous)
        (cases-integer-bound "byte" "256" #{byte_cases} (vacuous)))
      (vacuous))
    """

    every_byte = %{
      name: {:hex_byte, [Lynx.var(:byte), Lynx.var(:mode)]},
      requires: :requires_byte,
      ensures: :every_byte,
      proof: hex_mode_cases(checked_byte)
    }

    opts = [backend: :shen, cache: false]

    for byte <- 0..255, mode <- [:uppercase, :lowercase] do
      assert apply(module, :every_byte, [byte, mode])
    end

    assert Enum.all?(Lynx.verify(beam, [law, every_byte], opts), &(&1.status == :ok))
    assert Enum.any?(Lynx.verify(beam, [%{law | ensures: :incomplete}], opts), &(&1.status == :error))
  end

  test "translated finite floats preserve comparisons and literal patterns" do
    {_module, beam} =
      compile_elixir("""
      def match_float(1.5), do: :matched
      def match_float(_), do: :other
      def loose(x, y), do: x == y
      def ordered(x, y), do: {x > y, y <= x, min(x, y), max(y, x)}
      def rounded(x), do: {floor(x), ceil(x), trunc(x), round(x), abs(x)}
      def math_rounded(x), do: {:math.floor(x), :math.ceil(x)}
      def as_float(x), do: :erlang.float(x)
      def parse_float(text), do: :erlang.binary_to_float(text)
      def encode_float(x), do: <<x::float-little>>
      def decode_float(<<x::float-little>>), do: x
      def encode_narrow(x), do: <<x::float-size(16), x::float-little-size(32)>>
      def decode_narrow(<<half::float-size(16), single::float-little-size(32)>>), do: {half, single}
      def arithmetic(x, y), do: {x + y, x - y, x * y, x / y}
      def keyfind(key, field), do: :lists.keyfind(key, 1, [{field}])

      def ensures() do
        limit = 9_007_199_254_740_992.0
        integer = 9_007_199_254_740_993

        match_float(1.5) === :matched and match_float(1) === :other and
          is_float(limit) and is_number(limit) and not loose(integer, limit) and
          keyfind(integer, limit) === {limit} and keyfind(limit, integer) === false and
          ordered(integer, limit) === {true, true, limit, integer} and
          ordered(1.0, 1) === {false, true, 1.0, 1} and
          rounded(-2.5) === {-3, -2, -2, -3, 2.5} and
          math_rounded(-0.25) === {-1.0, -0.0} and math_rounded(integer) === {limit, limit} and
          as_float(integer) === limit and as_float(integer + 2) === 9_007_199_254_740_996.0 and
          arithmetic(1.5, 2) === {3.5, -0.5, 3.0, 0.75} and
          parse_float("9007199254740993.0") === limit and parse_float("-1.0e-1000") === -0.0 and
          encode_float(-0.0) === <<0, 0, 0, 0, 0, 0, 0, 128>> and decode_float(encode_float(1.5)) === 1.5 and
          encode_narrow(1.5) === <<62, 0, 0, 0, 192, 63>> and
          decode_narrow(encode_narrow(-0.0)) === {-0.0, -0.0}
      end
      """)

    law = %{name: {:finite_float, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "translated structural comparisons preserve exact map keys and tuple arity" do
    {_module, beam} =
      compile_elixir("""
      def less(left, right), do: left < right

      def ensures() do
        less(%{2 => :x}, %{1.0 => :x}) and less({2}, {1, 2}) and
          less([:x | :a], [:x | :b]) and less(<<97>>, <<97, 0::1>>)
      end
      """)

    law = %{name: {:structural_order, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "the installed Float.ratio implementation verifies for signed zero and subnormals" do
    {_module, beam} =
      compile_elixir("""
      def ratio_from_encoding(<<value::float>>), do: Float.ratio(value)

      def ensures() do
        Float.ratio(-2.5) === {-5, 2} and Float.ratio(-0.0) === {0, 1} and
          ratio_from_encoding(<<1::64>>) === {1, :erlang.bsl(1, 1074)}
      end
      """)

    law = %{name: {:float_ratio, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    assert Enum.any?(reports, &(&1.module == "Elixir.Float"))
  end

  test "translated functions expose MFA and preserve explicit exception classes" do
    {_module, beam} =
      compile_elixir("""
      def identity(value), do: value
      def mfa(fun), do: :erlang.fun_info_mfa(fun)

      def caught(kind, trace) do
        try do
          :erlang.raise(kind, :failure, trace)
        catch
          class, reason -> {class, reason}
        end
      end

      def error_reason(reason, arguments, options) do
        try do
          :erlang.error(reason, arguments, options)
        catch
          :error, message -> message
        end
      end

      def ensures() do
        mfa(&__MODULE__.identity/1) === {__MODULE__, :identity, 1} and
          caught(:throw, [{:m, :f, 1}]) === {:throw, :failure} and
          caught(:exit, [{:m, :f, 1, :invalid}]) === :badarg and
          error_reason(:failure, :ignored, :ignored) === :failure
      end
      """)

    law = %{name: {:runtime_metadata, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "registered erlang throw/1 and exit/1 preserve caught exception classes" do
    {_module, beam} =
      compile_elixir("""
      def caught_throw(reason) do
        try do
          :erlang.throw(reason)
        catch
          class, value -> {class, value}
        end
      end

      def caught_exit(reason) do
        try do
          :erlang.exit(reason)
        catch
          class, value -> {class, value}
        end
      end

      def ensures() do
        caught_throw(:sentinel) === {:throw, :sentinel} and
          caught_exit(:sentinel) === {:exit, :sentinel}
      end
      """)

    law = %{name: {:ensures, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    assert Enum.any?(reports, &String.starts_with?(&1.module, "Elixir.LynxShenLive"))
  end

  test "translated phash2 calls match the pinned OTP portable hash" do
    {_module, beam} =
      compile_elixir("""
      def hash(value), do: :erlang.phash2(value, 4_294_967_296)

      def ensures() do
        hash(%{1 => :a, 1.0 => :b}) === 2_632_281_952 and
          hash(<<1::1>>) === 3_994_547_237 and hash([1, 2, 3, 4, 5 | :tail]) === 2_024_414_587
      end
      """)

    law = %{name: {:portable_hash, []}, ensures: :ensures, proof: "(normalize)"}
    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "float case analysis proves double negation for every finite float" do
    {_module, beam} =
      compile_elixir("""
      def negate(x), do: -x
      def requires(x), do: is_float(x)
      def ensures(x), do: negate(negate(x)) === x
      def false_ensures(x), do: negate(x) === x
      """)

    law = %{
      name: {:double_negation, [Lynx.var(:x)]},
      requires: :requires,
      ensures: :ensures,
      proof: ~s|(cases-float "x" (normalize) (vacuous))|
    }

    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    false_reports = Lynx.verify(beam, [%{law | ensures: :false_ensures}], backend: :shen, cache: false)
    assert Enum.any?(false_reports, &(&1.status == :error)), inspect(false_reports, pretty: true)
  end

  test "ordinary Elixir functions verify with their original requires predicate" do
    {module, beam} =
      compile_elixir("""
      def sum([]), do: 0
      def sum([head | tail]), do: head + sum(tail)
      def requires(x), do: is_integer(x)
      def ensures(x), do: sum([x]) == x
      """)

    assert apply(module, :requires, ["not an integer"]) == false
    assert apply(module, :requires, [123_456_789_012_345_678_901_234_567_890]) == true

    law = %{
      name: {:singleton, [Lynx.var(:x)]},
      requires: :requires,
      ensures: :ensures,
      proof: ~s|(cases-integer "x" (normalize) (vacuous))|
    }

    reports = Lynx.verify(beam, [law], backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
  end

  test "changing an Elixir expectation to a false one invalidates the same certificate" do
    {_module, beam} =
      compile_elixir("""
      def sum([]), do: 0
      def sum([head | tail]), do: head + sum(tail)
      def requires(x), do: is_integer(x)
      def ensures(x), do: sum([x]) == x + 1
      """)

    reports =
      Lynx.verify(
        beam,
        [
          %{
            name: {:singleton, [Lynx.var(:x)]},
            requires: :requires,
            ensures: :ensures,
            proof: ~s|(cases-integer "x" (normalize) (vacuous))|
          }
        ],
        backend: :shen
      )

    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end

  @tag :tmp_dir
  test "closed pure callbacks verify at the finite apply depth through Lynx.verify", context do
    {module, beam} =
      compile_erlang!("""
      -module(shen_higher_order_closed).
      -export([map/2, ensures/0]).

      map([], _Function) -> [];
      map([Head | Tail], Function) -> [Function(Head) | map(Tail, Function)].
      increment(Value) -> Value + 1.
      invoke(Function, Value) -> Function(Value).

      ensures() ->
          Identity = map([1, 2], fun(X) -> X end),
          Wrapped = map([1, 2], fun(X) -> {X} end),
          Incremented = map([1, 2], fun(X) -> increment(X) end),
          Inner = fun(X) -> increment(X) end,
          Nested = map([1, 2], fun(X) -> invoke(Inner, X) end),
          SameCallback = fun(X) -> X end,
          DifferentCallback = fun(X) -> {X} end,
          SameCallback =:= SameCallback andalso SameCallback =/= DifferentCallback andalso
              is_list(Identity) andalso is_list(Wrapped) andalso
              Incremented == [2, 3] andalso Nested == [2, 3].
      """, context.tmp_dir)

    {:module, ^module} = :code.load_binary(module, String.to_charlist("fixture"), beam)
    assert apply(module, :ensures, [])

    reports =
      Lynx.verify(
        beam,
        [%{name: {:closed_callbacks, []}, ensures: :ensures, proof: "(apply-normalize)"}],
        backend: :shen,
        cache: false
      )

    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    assert Enum.any?(reports, &(&1.module == "Erlang.program"))

    direct_reports =
      Lynx.verify(
        beam,
        [%{name: {:closed_callbacks, []}, ensures: :ensures, proof: "(normalize)"}],
        backend: :shen,
        cache: false
      )

    assert Enum.any?(direct_reports, &(&1.status == :error)), inspect(direct_reports, pretty: true)
  end

  test "ported arithmetic, maps, tuples and catches verify from live Elixir Core" do
    {module, beam} =
      compile_elixir("""
      def calculate(x), do: x * 7 - 3
      def arithmetic_law(), do: calculate(13) == 88
      def store_lookup(x), do: :maps.get(:a, :maps.put(:a, x, %{}))
      def map_law(), do: store_lookup(17) == 17
      def rotate(t), do: {elem(t, 1), elem(t, 0)}
      def tuple_law(), do: rotate({:a, :b}) == {:b, :a}
      def caught(x) do
        try do
          x + 1
        catch
          :error, :badarith -> :caught
        end
      end
      def exception_law(), do: caught(:bad) == :caught
      """)

    helpers = [:arithmetic_law, :map_law, :tuple_law, :exception_law]
    assert Enum.all?(helpers, &apply(module, &1, []))

    laws =
      for helper <- helpers do
        %{name: {helper, []}, ensures: helper, proof: "(normalize)"}
      end

    reports = Lynx.verify(beam, laws, backend: :shen, cache: false)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)
    assert Enum.sum(Enum.map(reports, &length(&1.theorems))) == 4
  end

  test "the original precondition cannot be omitted silently" do
    {_module, beam} =
      compile_elixir("""
      def sum([]), do: 0
      def sum([head | tail]), do: head + sum(tail)
      def ensures(x), do: sum([x]) == x
      """)

    reports =
      Lynx.verify(
        beam,
        [
          %{
            name: {:singleton, [Lynx.var(:x)]},
            ensures: :ensures,
            proof: ~s|(cases-integer "x" (normalize) (vacuous))|
          }
        ],
        backend: :shen
      )

    assert Enum.any?(reports, &(&1.status == :error)), inspect(reports, pretty: true)
  end

  test "unsupported backend options fail before any runner is invoked", context do
    for opts <- [
          [cache: true],
          [cache: "/tmp/untrusted-cache"],
          [options: [maxRecDepth: 100]],
          [prelude: "/tmp/prelude"],
          [termination_suffixes: %{placeholder: "by decide"}]
        ] do
      assert_raise ArgumentError, fn ->
        Lynx.verify(context.beam, context.laws, [backend: :shen] ++ opts)
      end
    end

    assert_raise ArgumentError, ~r/backend must be/, fn ->
      Lynx.verify(context.beam, context.laws, backend: :unknown)
    end
  end

  @tag :tmp_dir
  test "closed explicit apply and make_fun use only the translated dispatcher", context do
    {module, beam} =
      compile_erlang!("""
      -module(shen_explicit_apply).
      -export([inc/1, ensures/0, missing/0]).

      inc(X) -> X + 1.
      invoke(Module, Name, Args) -> erlang:apply(Module, Name, Args).
      invoke_fun(Fun, Args) -> erlang:apply(Fun, Args).
      capture(Module, Name, Arity) -> erlang:make_fun(Module, Name, Arity).
      bad_arguments(Fun, Args) ->
          try invoke_fun(Fun, Args) of _ -> false catch error:badarg -> true end.
      missing() -> invoke(?MODULE, absent, [2]) =:= 3.

      ensures() ->
          Fun = capture(?MODULE, inc, 1),
          invoke(?MODULE, inc, [2]) =:= 3 andalso invoke_fun(Fun, [4]) =:= 5 andalso
              erlang:fun_info_mfa(Fun) =:= {?MODULE, inc, 1} andalso
              bad_arguments(Fun, [4 | improper]).
      """, context.tmp_dir)

    {:module, ^module} = :code.load_binary(module, ~c"fixture", beam)
    assert apply(module, :ensures, [])

    law = %{name: {:explicit_calls, []}, ensures: :ensures, proof: "(apply-normalize)"}
    opts = [backend: :shen, cache: false, dynamic: [{module, :inc, 1}]]
    reports = Lynx.verify(beam, [law], opts)
    assert Enum.all?(reports, &(&1.status == :ok)), inspect(reports, pretty: true)

    rejected = Lynx.verify(beam, [%{law | proof: "(normalize)"}], opts)
    assert Enum.any?(rejected, &(&1.status == :error)), inspect(rejected, pretty: true)

    missing = Lynx.verify(beam, [%{law | ensures: :missing}], opts)
    assert Enum.any?(missing, &(&1.status == :error)), inspect(missing, pretty: true)
  end

  @tag skip: not function_exported?(Integer, :ceil_div, 2)
  test "the original Elixir Integer zero-divisor law verifies in both sign cases" do
    example = Path.expand("../../examples/elixir/integer.exs", __DIR__)
    {:__block__, _, expressions} = Code.string_to_quoted!(File.read!(example), file: example)

    {:defmodule, _, [_, [do: {:__block__, _, body}]]} =
      Enum.find(expressions, fn expression ->
        match?(
          {:defmodule, _, [{:__aliases__, _, [:IntegerZeroDivisionProofsTest]}, _]},
          expression
        )
      end)

    names = [:zero_divisor_raises, :mod_zero_raises, :floor_zero_raises, :ceil_zero_raises]

    definitions =
      for {kind, _, [{name, _, _} | _]} = definition <- body,
          kind in [:def, :defp] and name in names,
          do: definition

    {_, {dividend, opts}} =
      Macro.prewalk(body, nil, fn
        {:law, _, [{:zero_divisor_raises_badarith, _, [dividend]}, opts]} = node, _acc ->
          {node, {dividend, opts}}

        node, acc ->
          {node, acc}
      end)

    helpers =
      quote do
        unquote_splicing(definitions)
        def requires(unquote(dividend)), do: unquote(Keyword.fetch!(opts, :requires))
        def ensures(unquote(dividend)), do: unquote(Keyword.fetch!(opts, :expects))
        def false_for_negative(value), do: value >= 0
      end

    {_module, beam} = compile_elixir(Macro.to_string(helpers))

    law = %{
      name: {:zero_divisor_raises_badarith, [Lynx.var(:dividend)]},
      requires: :requires,
      ensures: :ensures,
      proof: File.read!(Path.expand("../../Shen/proofs/integer_zero_division.sexp", __DIR__))
    }

    assert Enum.all?(Lynx.verify(beam, [law], backend: :shen, cache: false), &(&1.status == :ok))

    for invalid <- [
          %{law | ensures: :false_for_negative},
          %{law | proof: ~S|(cases-integer-sign "dividend" (normalize) (normalize))|}
        ] do
      assert Enum.any?(
               Lynx.verify(beam, [invalid], backend: :shen, cache: false),
               &(&1.status == :error)
             )
    end
  end

  defp compile_example_unary_law(example, law, support) do
    path = Path.expand("../../examples/elixir/#{example}", __DIR__)
    source = Code.string_to_quoted!(File.read!(path), file: path)

    {_, {argument, opts}} =
      Macro.prewalk(source, nil, fn
        {:law, _, [{name, _, [argument]}, opts]} = node, _acc when name == law ->
          {node, {argument, opts}}

        node, acc ->
          {node, acc}
      end)

    predicates =
      quote do
        def requires(unquote(argument)), do: unquote(Keyword.fetch!(opts, :requires))
        def ensures(unquote(argument)), do: unquote(Keyword.fetch!(opts, :expects))
      end

    compile_elixir(support <> "\n" <> Macro.to_string(predicates))
  end

  defp hex_mode_cases(proof) do
    """
    (cases-atom "mode" "uppercase" #{proof}
      (cases-atom "mode" "lowercase" #{proof} (vacuous)))
    """
  end

  defp integer_range_cases(_variable, lower, upper) when upper == lower + 1, do: "(normalize)"

  defp integer_range_cases(variable, lower, upper) do
    cut = div(lower + upper, 2)
    below = integer_range_cases(variable, lower, cut)
    at_least = integer_range_cases(variable, cut, upper)
    ~s|(cases-integer-bound "#{variable}" "#{cut}" #{below} #{at_least})|
  end

  defp compile_elixir(body) do
    name = "LynxShenLive#{System.unique_integer([:positive, :monotonic])}"
    # Mix's test compiler may disable debug information globally. Lynx needs
    # it for the original Elixir backend's Core extraction, as Lynx.Case does.
    [{module, beam}] =
      Code.compile_string("defmodule #{name} do\n@compile :debug_info\n#{body}\nend\n")

    {module, beam}
  end

  defp compile_erlang!(source, directory) do
    path = Path.join(directory, "shen_higher_order_closed.erl")
    File.write!(path, source)

    case :compile.file(String.to_charlist(path), [:binary, :debug_info, :return_errors]) do
      {:ok, module, beam} -> {module, beam}
      other -> flunk("could not compile Erlang fixture: #{inspect(other)}")
    end
  end
end

defmodule Lynx.ShenCaseIntegrationTest do
  use ExUnit.Case, async: false
  use Lynx.Case, backend: :shen

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  def sum([]), do: 0
  def sum([head | tail]), do: head + sum(tail)

  laws "the original law DSL with Shen certificates" do
    law empty,
      expects: sum([]) == 0,
      proof: "(normalize)"

    law singleton(x),
      requires: is_integer(x),
      expects: sum([x]) == x,
      proof: ~s|(cases-integer "x" (normalize) (vacuous))|
  end
end
