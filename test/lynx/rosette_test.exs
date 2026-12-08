defmodule Lynx.RosetteTest do
  use ExUnit.Case, async: true

  @rosette_dir Path.expand("../../rosette", __DIR__)
  @fixtures_dir Path.expand("../fixtures/translations", __DIR__)

  test "passes sum.json with zero false alarms" do
    data =
      @fixtures_dir
      |> Path.join("sum.json")
      |> File.read!()
      |> JSON.decode!()

    assert :ok = Lynx.Rosette.falsify!(@rosette_dir, data["files"])
  end

  test "catches a deliberately false law with a concrete counterexample" do
    files = [
      %{
        "module" => "Elixir.BadMath",
        "contents" => [
          %{
            "kind" => "def",
            "name" => "broken_ensures",
            "params" => [%{"kind" => "var", "name" => 0}],
            "body" => %{
              "kind" => "remote_call",
              "module" => "Erlang.erlang",
              "name" => "=:=",
              "args" => [
                %{"kind" => "var", "name" => 0},
                %{
                  "kind" => "remote_call",
                  "module" => "Erlang.erlang",
                  "name" => "+",
                  "args" => [%{"kind" => "var", "name" => 0}, %{"kind" => "integer", "value" => 1}]
                }
              ]
            }
          }
        ]
      },
      %{
        "module" => "Elixir.BadMath._laws",
        "contents" => [
          %{
            "kind" => "theorem",
            "name" => "x_equals_x_plus_1",
            "params" => [%{"kind" => "var", "name" => 0}],
            "ensures" => %{"name" => "broken_ensures"}
          }
        ]
      }
    ]

    assert_raise RuntimeError, ~r/\[FAIL \(counterexample\)\]/, fn ->
      Lynx.Rosette.falsify!(@rosette_dir, files)
    end
  end
end
