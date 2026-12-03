# Capture only the original zip/unzip group with unchanged law predicates.
# Run with the pinned toolchain: mix run Shen/scripts/capture_otp_zip_original.exs
source = "examples/otp/lists.exs"
original = File.read!(source)
[prefix, rest] = String.split(original, ~s(  laws "sort preserves multiplicities and is idempotent" do), parts: 2)
[_, group] = String.split(rest, ~s(  laws "zip and unzip round trip" do), parts: 2)

isolated =
  (prefix <> ~s(  laws "zip and unzip round trip" do) <> group)
  |> String.replace("use Lynx.Case", "use Lynx.Case, backend: :shen")
  |> then(&Regex.replace(~r/proof:\s*~LEAN\"\"\".*?\"\"\"/s, &1, "proof: \"(capture-only)\""))

selected =
  case System.get_env("ZIP_LAW") do
    nil -> isolated
    "unzip_zip" -> Regex.replace(~r/    law zip_unzip\(pairs\),.*?proof: "\(capture-only\)"/s, isolated, "")
    "zip_unzip" -> Regex.replace(~r/    law unzip_zip\(xs, ys\),.*?proof: "\(capture-only\)"/s, isolated, "")
    other -> raise "unknown ZIP_LAW #{inspect(other)}"
  end

Code.eval_string(selected, [], file: source)
