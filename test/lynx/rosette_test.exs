defmodule Lynx.RosetteTest do
  use ExUnit.Case, async: true

  # These need Racket and Rosette, so `mix test` excludes them by default.
  @moduletag :rosette

  @fixtures Path.expand("../fixtures/translations", __DIR__)

  defp var(name), do: %{"kind" => "var", "name" => name}
  defp integer(value), do: %{"kind" => "integer", "value" => value}

  defp call(name, args) do
    %{
      "kind" => "remote_call",
      "module" => "Erlang.erlang",
      "name" => name,
      "args" => args,
      "purity" => "pure"
    }
  end

  defp bind(name, computation, body) do
    %{"kind" => "bind", "vars" => [var(name)], "computation" => computation, "body" => body}
  end

  # A law over one integer `x`, bound to variable 0, that ensures `body`.
  defp law(name, body) do
    helper = fn suffix, body ->
      %{
        "kind" => "def",
        "name" => "#{name}_#{suffix}",
        "params" => [var(0)],
        "purity" => "pure",
        "body" => body
      }
    end

    [
      %{
        "module" => "Erlang.sample",
        "contents" => [
          helper.("requires", call("is_integer", [var(0)])),
          helper.("ensures", body)
        ]
      },
      %{
        "module" => "Erlang.sample._laws",
        "contents" => [
          %{
            "kind" => "theorem",
            "name" => name,
            "params" => ["x"],
            "requires" => %{"name" => "#{name}_requires", "purity" => "pure"},
            "ensures" => %{"name" => "#{name}_ensures", "purity" => "pure"}
          }
        ]
      }
    ]
  end

  test "finds no counterexample of the laws Lean proves" do
    for path <- Path.wildcard(Path.join(@fixtures, "*.json")) do
      files = path |> File.read!() |> JSON.decode!() |> Map.fetch!("files")
      failures = for {:fail, description} <- Lynx.Rosette.check(files), do: description
      assert failures == [], "false counterexample in #{Path.basename(path)}"
    end
  end

  test "checks every law of sum.json within its bounds" do
    files = @fixtures |> Path.join("sum.json") |> File.read!() |> JSON.decode!()
    report = Lynx.Rosette.check(files["files"])
    assert Enum.map(report, &elem(&1, 0)) == [:pass, :pass, :pass]
  end

  test "finds a counterexample of a false law" do
    # x + 1 =:= x
    sum = call("+", [var(0), integer(1)])
    files = law("successor", bind(1, sum, call("=:=", [var(1), var(0)])))

    assert [{:fail, description}] = Lynx.Rosette.check(files)
    assert description =~ "Erlang.sample._laws.successor: x = "

    assert_raise RuntimeError, ~r/Rosette found a counterexample/, fn ->
      Lynx.Rosette.falsify!(files)
    end
  end

  test "finds the one integer that breaks a law" do
    # x =/= 123456
    files = law("needle", call("=/=", [var(0), integer(123_456)]))

    assert [{:fail, description}] = Lynx.Rosette.check(files)
    assert description =~ "x = 123456"
  end

  test "leaves what it does not model to Lean" do
    files = law("process", call("self", []))

    assert [{status, description}] = Lynx.Rosette.check(files)
    assert status in [:partial, :skip]
    assert description =~ "not modelled"
  end
end
