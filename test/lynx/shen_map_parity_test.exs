defmodule Lynx.ShenMapParityTest do
  use ExUnit.Case, async: false

  if System.get_env("LYNX_BACKEND") != "shen" do
    @moduletag skip: "set LYNX_BACKEND=shen to run the optional Shen backend tests"
  end

  test "closed map update and conversion cases agree with OTP and record the Shen proof gap" do
    source = """
    def update_existing() do
      Map.update!(%{a: 1, b: 2}, :a, &(&1 + 4)) === %{a: 5, b: 2}
    end

    def put_new() do
      Map.put_new(%{a: 1}, :a, 9) === %{a: 1} and
        Map.put_new(%{a: 1}, :b, 2) === %{a: 1, b: 2}
    end

    # Use the Erlang entry point: translating Elixir Map.new/1 currently closes
    # over Enum and hits a cyclic Enum -> Enumerable.File.Stream dependency.
    def from_pairs() do
      :maps.from_list([{:a, 1}, {:b, 2}, {:a, 3}]) === %{a: 3, b: 2}
    end

    def closed_size() do
      :maps.size(%{a: 1, b: 2}) === 2
    end
    """

    module = Module.concat(__MODULE__, "Live")

    [{^module, beam}] =
      Code.compile_string("defmodule #{inspect(module)} do\n@compile :debug_info\n#{source}\nend")

    for name <- [:update_existing, :put_new, :from_pairs, :closed_size] do
      assert apply(module, name, [])
    end

    positive_law = %{
      name: {:closed_size, []},
      ensures: :closed_size,
      proof: "(normalize)"
    }

    positive_reports = Lynx.verify(beam, [positive_law], backend: :shen, cache: false)

    assert Enum.all?(positive_reports, &(&1.status == :ok)),
           inspect(positive_reports, pretty: true)

    assert Enum.any?(positive_reports, fn report ->
             Enum.any?(report.theorems, &(&1.name == "closed_size/0"))
           end)

    # Keep each negative proof check independent: a different unsupported law
    # must not make from_pairs appear to be the one that failed. In particular,
    # from_pairs checks extensional map equality after the duplicate :a key has
    # taken its exact last value (3).
    for {name, expected_status} <- [
          update_existing: :unproved,
          put_new: :ok,
          from_pairs: :ok
        ] do
      law = %{name: {name, []}, ensures: name, proof: "(normalize)"}
      reports = Lynx.verify(beam, [law], backend: :shen, cache: false)

      case expected_status do
        :ok ->
          assert reports != [] and Enum.all?(reports, &(&1.status == :ok)),
                 "expected #{name}/0 to verify independently: " <> inspect(reports, pretty: true)

        :unproved ->
          assert Enum.any?(reports, fn report ->
                   Enum.any?(report.diagnostics, fn diagnostic ->
                     diagnostic.severity == :error and
                       String.contains?(diagnostic.message, "certificate does not prove") and
                       String.contains?(diagnostic.message, "#{name}/0")
                   end)
                 end),
                 "expected #{name}/0 to remain unproved independently: " <>
                   inspect(reports, pretty: true)
      end
    end
  end
end
