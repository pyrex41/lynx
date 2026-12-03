# Verify the unchanged original law against a fresh pinned OTP translation.
# ZIP_MUTATE=1 changes only the scratch expectation to its false negation.
source = "examples/otp/lists.exs"
original = File.read!(source)
[prefix, rest] = String.split(original, ~s(  laws "sort preserves multiplicities and is idempotent" do), parts: 2)
[_, group] = String.split(rest, ~s(  laws "zip and unzip round trip" do), parts: 2)

isolated =
  (prefix <> ~s(  laws "zip and unzip round trip" do) <> group)
  |> String.replace("ExUnit.start()", "ExUnit.start(autorun: false)")
  |> String.replace("use Lynx.Case", "use Lynx.Case, backend: :shen")
  |> then(&Regex.replace(~r/proof:\s*~LEAN\"\"\".*?\"\"\"/s, &1, "proof: \"(capture-only)\""))

scratch =
  case System.get_env("ZIP_MUTATE") do
    nil -> isolated
    "1" ->
      needle = "expects: :lists.unzip(:lists.zip(xs, ys)) === {xs, ys}"
      unless String.contains?(isolated, needle), do: raise("original unzip_zip law changed")
      String.replace(isolated, needle, "expects: :lists.unzip(:lists.zip(xs, ys)) !== {xs, ys}")
    other -> raise "unknown ZIP_MUTATE #{inspect(other)}"
  end

Code.eval_string(scratch, [], file: source)

law = %{
  name: {:unzip_zip, [Lynx.var(:xs), Lynx.var(:ys)]},
  requires: :"unzip_zip:requires",
  ensures: :"unzip_zip:ensures",
  proof: File.read!("Shen/proofs/otp29_unzip_zip.sexp")
}

files =
  Lynx.Translation.new()
  |> Lynx.Translation.add(Lynx.Bytecode.fetch!(ListsProofsTest))
  |> Lynx.Translation.verify(ListsProofsTest, [law])
  |> Lynx.Translation.assemble()

reports = Lynx.Shen.verify!(Path.expand("Shen"), files,
  cache: false, debug_dir: "tmp/unzip-zip-paired-induction")

if Enum.all?(reports, &(&1.status == :ok)) do
  IO.puts("Verified original unzip_zip/2 under its unchanged guard")
else
  IO.inspect(reports, label: "Verification failed")
  System.halt(1)
end
