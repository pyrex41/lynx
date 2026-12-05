# Check the unchanged Integer digits_round_trip/2 law, including negatives.
# The example keeps its requires and expects text. This probe supplies the
# quotient-induction certificate, rejects a false ensures mutation, and rejects
# a certificate whose recursive digits call is digits(Q, Q, ...).

original = Path.expand("examples/elixir/integer.exs")
certificate_path = Path.expand("Shen/proofs/integer_digits_round_trip.sexp")
shen_dir = Path.expand("Shen")
certificate = File.read!(certificate_path)

expects = "expects: Integer.undigits(Integer.digits(integer, base), base) === integer,"
requires = "requires: is_integer(integer) and is_integer(base) and base >= 2,"
source = File.read!(original)

unless source =~ expects and source =~ requires do
  raise "original digits_round_trip law text changed"
end

samples = [{-10, 10}, {-1, 2}, {-23, 7}, {0, 2}, {15, 10}, {-100, 16}]

for {integer, base} <- samples do
  digits = Integer.digits(integer, base)
  restored = Integer.undigits(digits, base)

  unless restored === integer do
    raise "OTP rejected the original law at #{integer}, #{base}: #{inspect(digits)} -> #{inspect(restored)}"
  end

  if restored === integer + 1 do
    raise "false mutation held on OTP at #{integer}, #{base}"
  end
end

IO.puts("OTP: original digits_round_trip holds on #{length(samples)} samples, including negatives; mutation === integer + 1 is false")

cutoffs = MapSet.new([{ArgumentError, :exception, 1}, {String.Chars, :to_string, 1}])

law = fn proof ->
  %{
    name: {:digits_round_trip, [Lynx.var(:integer), Lynx.var(:base)]},
    requires: :"digits_round_trip:requires",
    ensures: :"digits_round_trip:ensures",
    proof: proof,
    trust: :kernel
  }
end

translation = [
  cutoffs: cutoffs,
  dynamic: MapSet.new(),
  prelude: false,
  postlude: false
]

integer_beam = File.read!(to_string(:code.which(Integer)))

verify = fn source_path, proof ->
  Code.compile_file(source_path)

  files =
    translation
    |> Lynx.Translation.new()
    |> Lynx.Translation.add(Lynx.Bytecode.fetch!(IntegerDigitsProofsTest))
    |> Lynx.Translation.add(integer_beam)
    |> Lynx.Translation.verify(IntegerDigitsProofsTest, [law.(proof)])
    |> Lynx.Translation.assemble()

  Lynx.Shen.verify!(shen_dir, files, timeout: 180_000)
end

rejected? = fn reports ->
  messages = for report <- reports, diagnostic <- report.diagnostics, do: diagnostic.message

  Enum.any?(messages, &String.contains?(&1, "certificate does not prove the original Lynx theorem"))
end

original_reports = verify.(original, certificate)

unless Enum.all?(original_reports, &(&1.status == :ok)) do
  raise "original law was rejected: #{inspect(original_reports)}"
end

IO.puts("original digits_round_trip/2 accepted")

mutation = "expects: Integer.undigits(Integer.digits(integer, base), base) === integer + 1,"
scratch = Path.join(Path.dirname(original), ".digits-round-trip-mutation.exs")

try do
  File.write!(scratch, String.replace(source, expects, mutation, global: false))
  mutated = verify.(scratch, certificate)

  unless rejected?.(mutated) do
    raise "false mutation was not rejected: #{inspect(mutated)}"
  end

  IO.puts("false mutation rejected")
after
  File.rm(scratch)
end

bad =
  String.replace(
    certificate,
    "(digits (ev-var (integer-tdiv (ev-var \"integer\") (ev-var \"base\"))) (ev-var \"base\"))",
    "(digits (ev-var \"Q\") (ev-var \"Q\"))",
    global: false
  )

unless bad != certificate and bad =~ "digits (ev-var \"Q\") (ev-var \"Q\")" do
  raise "failed to build the digits(Q, Q) certificate"
end

bad_reports = verify.(original, bad)

if Enum.all?(bad_reports, &(&1.status == :ok)) do
  raise "digits(Q, Q) certificate was accepted"
end

unless rejected?.(bad_reports) do
  raise "digits(Q, Q) certificate was not rejected by the theorem check: #{inspect(bad_reports)}"
end

IO.puts("digits(Q, Q) certificate rejected")
