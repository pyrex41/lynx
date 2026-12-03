# Verify the unchanged original law against a fresh OTP translation, while
# explicitly including the private helper used by the proof certificate.
# Run from the repository root with the pinned toolchain:
#   mix run Shen/scripts/verify_original_zip_unzip.exs
source = "examples/otp/lists.exs"
original = File.read!(source)
[prefix, rest] = String.split(original, ~s(  laws "sort preserves multiplicities and is idempotent" do), parts: 2)
[_, group] = String.split(rest, ~s(  laws "zip and unzip round trip" do), parts: 2)

source_for_run =
  case System.get_env("ZIP_MUTATE") do
    nil -> prefix
    "1" ->
      needle = ":lists.zip(xs, ys) === pairs"
      unless String.contains?(prefix, needle), do: raise("original zip_unzip contract changed")
      String.replace(prefix, needle, ":lists.zip(xs, ys) !== pairs")
    other -> raise "unknown ZIP_MUTATE #{inspect(other)}"
  end

isolated =
  (source_for_run <> ~s(  laws "zip and unzip round trip" do) <> group)
  |> String.replace("ExUnit.start()", "ExUnit.start(autorun: false)")
  |> String.replace("use Lynx.Case", "use Lynx.Case, backend: :shen")
  |> then(&Regex.replace(~r/proof:\s*~LEAN\"\"\".*?\"\"\"/s, &1, "proof: \"(capture-only)\""))

Code.eval_string(isolated, [], file: source)

law = %{
  name: {:zip_unzip, [Lynx.var(:pairs)]},
  requires: :"zip_unzip:requires",
  ensures: :"zip_unzip:ensures",
  proof: File.read!("Shen/proofs/otp29_zip_unzip.sexp")
}

files =
  Lynx.Translation.new()
  |> Lynx.Translation.add(Lynx.Bytecode.fetch!(ListsProofsTest))
  |> Lynx.Translation.translate(ListsProofsTest, [proper_list: 1])
  |> Lynx.Translation.verify(ListsProofsTest, [law])
  |> Lynx.Translation.assemble()

reports = Lynx.Shen.verify!(Path.expand("Shen"), files,
  cache: false, debug_dir: "tmp/zip-unzip-explicit-dependency")

if reports != [] and Enum.all?(reports, &(&1.status == :ok)) do
  IO.puts("Verified original zip_unzip/1 with explicit proof dependency proper_list/1")
else
  IO.inspect(reports, label: "Verification failed")
  System.halt(1)
end
