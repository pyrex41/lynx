# Read the reference tree without evaluating example code or its proof scripts.
defmodule OriginalLaws do
  @reference "c17d7f8dffcd1dba5baf62c1262352f0383d1796"
  @pins [%{otp: "27.3.4.1", elixir: "1.18.4"}, %{otp: "29.1.2", elixir: "1.20.4"}]
  @dependencies [:cutoff, :dynamic, :termination_suffix, :prelude, :postlude]
  @negative_examples %{
    {"examples/errors/deadlock.exs", :receives_reply} => "deadlock_rejected",
    {"examples/errors/failed_proof.exs", :false_is_true} => "false_law_rejected",
    {"examples/errors/failed_translation.exs", :load_nif_succeeds} => "translation_rejected",
    {"examples/errors/invalid_proof.exs", :true_is_true} => "invalid_certificate_rejected"
  }

  def run do
    laws =
      git(["ls-tree", "-rz", "--name-only", @reference, "examples"])
      |> String.split(<<0>>, trim: true)
      |> Enum.filter(&String.ends_with?(&1, ".exs"))
      |> Enum.flat_map(fn path ->
        source = git(["show", "#{@reference}:#{path}"])
        digest = Base.encode16(:crypto.hash(:sha256, source), case: :lower)

        source
        |> Code.string_to_quoted!(file: path)
        |> scan(path, nil, nil, [])
        |> Enum.map(&Map.put(&1, :source_sha256, digest))
      end)

    ids = Enum.map(laws, &{&1.module, &1.group, &1.name, &1.arity})

    if laws == [] or length(ids) != length(Enum.uniq(ids)),
      do: raise("reference law inventory is empty or contains duplicate identities")

    IO.puts(
      JSON.encode!(%{reference: @reference, pins: @pins, laws: laws, law_count: length(laws)})
    )
  end

  defp scan({:defmodule, _, [{:__aliases__, _, parts}, [do: body]]}, path, parent, _, _) do
    prefix = if parent, do: [parent], else: ["Elixir"]
    scan(body, path, Enum.join(prefix ++ parts, "."), nil, [])
  end

  defp scan({:laws, _, [group | args]}, path, module, _, _) when is_binary(group) do
    [do: body] = List.last(args)

    dependencies =
      Enum.flat_map(block(body), fn
        {kind, _, args} = declaration when kind in @dependencies and is_list(args) ->
          [Macro.to_string(declaration)]

        _ ->
          []
      end)

    laws = scan(body, path, module, group, dependencies)
    if laws == [], do: raise("#{path}: empty original law group #{group}")
    laws
  end

  defp scan({kind, meta, [{name, _, params}, options]}, path, module, group, dependencies)
       when kind in [:law, :server_law] and is_atom(name) and is_list(options) and
              is_binary(module) and is_binary(group) do
    [{mode, claim}] = Keyword.take(options, [:expects, :reaches])

    [
      %{
        file: path,
        line: meta[:line],
        module: module,
        group: group,
        name: name,
        arity: length(params || []),
        mode: mode,
        expected: Map.get(@negative_examples, {path, name}, "verified"),
        parameters: Enum.map(params || [], &Macro.to_string/1),
        requires: source(options, :requires),
        claim: Macro.to_string(claim),
        proof_dependencies: dependencies,
        proof: source(options, :proof)
      }
    ]
  end

  defp scan({kind, meta, _}, path, _, _, _) when kind in [:law, :server_law, :laws],
    do: raise("#{path}:#{meta[:line]}: unrecognized Lynx declaration")

  defp scan({form, _, args}, path, module, group, deps) when is_list(args) do
    if form in [:def, :defp, :defmacro, :defmacrop, :quote] do
      []
    else
      scan(args, path, module, group, deps)
    end
  end

  defp scan(nodes, path, module, group, deps) when is_list(nodes),
    do: Enum.flat_map(nodes, &scan(&1, path, module, group, deps))

  defp scan({_, node}, path, module, group, deps), do: scan(node, path, module, group, deps)
  defp scan(_, _, _, _, _), do: []

  defp block({:__block__, _, rows}), do: rows
  defp block(row), do: [row]

  defp source(options, key) do
    case Keyword.fetch(options, key) do
      {:ok, value} -> Macro.to_string(value)
      :error -> nil
    end
  end

  defp git(args) do
    {output, 0} = System.cmd("git", args)
    output
  end
end

OriginalLaws.run()
