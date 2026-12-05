# Translate the unchanged sort contract and one false mutation. OTP 29 only.
code = File.read!("examples/otp/lists.exs")
unless String.contains?(code, "expects: sort_contract(list, value) and enum_sort_contract(list, value)") do
  IO.puts("original expects text is missing")
  System.halt(1)
end
unless String.contains?(code, "proof: ~LEAN") do
  IO.puts("original Lean proof was removed")
  System.halt(1)
end

wanted =
  Regex.run(~r/defp proper_list\(\[\]\).*?def enum_sort_contract\(list, value\) do.*?end\n/s, code)
  |> hd()

orig_src = """
defmodule Lynx.OriginalSortLaw do
  @compile :debug_info
  #{wanted}
  def unquote(:"sort_contract_holds:requires")(list, _value), do: proper_list(list)
  def unquote(:"sort_contract_holds:ensures")(list, value),
    do: sort_contract(list, value) and enum_sort_contract(list, value)
end
"""

mut_src = """
defmodule Lynx.MutatedSortLaw do
  @compile :debug_info
  #{wanted}
  def unquote(:"sort_contract_holds:requires")(list, _value), do: proper_list(list)
  def unquote(:"sort_contract_holds:ensures")(list, value) do
    result = :lists.sort(list)
    sorted(result) and multiplicity(result, value) === 1 and :lists.sort(result) === result
  end
end
"""

[{orig_mod, orig_beam}] = Code.compile_string(orig_src)
[{mut_mod, mut_beam}] = Code.compile_string(mut_src)
input = [3, 1, 3, 2]
orig = apply(orig_mod, :sort_contract, [input, 3])
enum = apply(orig_mod, :enum_sort_contract, [input, 3])
mut = apply(mut_mod, :"sort_contract_holds:ensures", [input, 3])
IO.puts("otp orig=#{orig} enum=#{enum} mut=#{mut}")
unless orig and enum and mut == false do
  IO.puts("OTP did not confirm the original law and the false mutation")
  System.halt(1)
end

proof = "(returns (follow-split-merge))"

write = fn mod, beam, path ->
  law = %{
    name: {:sort_contract_holds, [Lynx.var(:list), Lynx.var(:value)]},
    requires: :"sort_contract_holds:requires",
    ensures: :"sort_contract_holds:ensures",
    proof: proof
  }
  files =
    Lynx.Translation.new(cutoffs: [{Enum, :sort, 2}])
    |> Lynx.Translation.add(beam)
    |> Lynx.Translation.verify(mod, [law])
    |> Lynx.Translation.assemble()
  File.write!(path, JSON.encode!(%{
    "version" => "1.0",
    "command" => "verify",
    "options" => %{},
    "files" => files
  }))
end

write.(orig_mod, orig_beam, "/tmp/sort-accept-orig.json")
write.(mut_mod, mut_beam, "/tmp/sort-accept-mut.json")
IO.puts("translated")
