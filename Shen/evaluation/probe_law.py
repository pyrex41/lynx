#!/usr/bin/env python3
"""Probe one Lynx law with the pinned Shen checker in the OTP 29 container."""

import argparse
import json
from pathlib import Path
import subprocess
import sys


ROOT = Path(__file__).resolve().parents[2]
CONTAINER = "lynx-shen-otp29"
CONTAINER_ROOT = "/tmp/lynx-w7-probe"
SHEN_HOST = "/tmp/lynx-otp29-build/Shen/.tools/shen-jit/build/shen-jit"


ELIXIR_PROBE = r'''
ExUnit.start()
source_path = __SOURCE_PATH__
target_name = __TARGET_NAME__
target_module = __TARGET_MODULE__
cert_path = __CERT_PATH__

law_name = fn
  {name, _, _} when is_atom(name) -> Atom.to_string(name)
  name when is_atom(name) -> Atom.to_string(name)
end

law_head = fn
  {kind, _, [head, _opts]} when kind in [:law, :server_law] -> law_name.(head)
  _ -> nil
end

replace_case = fn ast ->
  Macro.prewalk(ast, fn
    {:use, meta, [{:__aliases__, _, [:Lynx, :Case]}]} ->
      {:use, meta, [{:__aliases__, [], [:Lynx, :Case]}, [backend: :shen]]}

    {:use, meta, [{:__aliases__, _, [:Lynx, :Case]}, opts]} when is_list(opts) ->
      {:use, meta, [{:__aliases__, [], [:Lynx, :Case]}, Keyword.put(opts, :backend, :shen)]}

    {:@, _, [{:moduletag, _, _}]} ->
      nil

    {kind, _, _} when kind in [:prelude, :postlude, :termination_suffix] ->
      nil

    {:laws, meta, args} ->
      {group, group_body} =
        case args do
          [group, [do: body]] -> {group, body}
          [group, _opts, [do: body]] -> {group, body}
        end

      group_forms =
        case group_body do
          {:__block__, _, items} -> items
          form -> [form]
        end

      selected =
        Enum.filter(group_forms, fn form ->
          case law_head.(form) do
            nil -> not match?({kind, _, _} when kind in [:prelude, :postlude, :termination_suffix], form)
            name -> name == target_name
          end
        end)

      if Enum.any?(selected, &(law_head.(&1) == target_name)) do
        {:laws, meta, [group, [do: {:__block__, [], selected}]]}
      else
        nil
      end

    {kind, meta, [head, opts]} when kind in [:law, :server_law] and is_list(opts) ->
      if law_name.(head) == target_name do
        proof_ast = {:@, [], [{:w7_probe_certificate, [], nil}]}
        {kind, meta, [head, Keyword.put(opts, :proof, proof_ast)]}
      else
        nil
      end

    node ->
      node
  end)
end

transform_module = fn
  {:defmodule, meta, [name, [do: _body]]} = module_ast ->
    module_name =
      case name do
        {:__aliases__, _, parts} -> Enum.join(parts, ".")
        atom when is_atom(atom) -> Atom.to_string(atom)
      end

    if target_module != nil and module_name != target_module do
      nil
    else
      {_ast, names} =
        Macro.prewalk(module_ast, [], fn node, acc ->
          case law_head.(node) do
            nil -> {node, acc}
            found -> {node, [found | acc]}
          end
        end)

      if target_name in names do
        Process.put(:w7_target_count, Process.get(:w7_target_count, 0) + 1)
      end

      transformed = replace_case.(module_ast)

      if target_name in names do
        cert_attr =
          Code.string_to_quoted!(
            "@w7_probe_certificate File.read!(#{inspect(cert_path)})"
          )

        {:defmodule, ^meta, [^name, [do: transformed_body]]} = transformed

        body_forms =
          case transformed_body do
            {:__block__, _, items} -> items
            form -> [form]
          end

        {:defmodule, meta, [name, [do: {:__block__, [], [cert_attr | body_forms]}]]}
      else
        transformed
      end
    end

  _ ->
    raise "source must contain a defmodule"
end

ast = Code.string_to_quoted!(File.read!(source_path), file: source_path)
forms =
  case ast do
    {:__block__, _, items} -> items
    form -> [form]
  end

Process.put(:w7_target_count, 0)
prelude_forms = Enum.reject(forms, &match?({:defmodule, _, _}, &1))

if prelude_forms != [] do
  Code.eval_quoted({:__block__, [], prelude_forms}, [], file: source_path)
end

Enum.each(forms, fn
  {:defmodule, _, _} = module_ast ->
    case transform_module.(module_ast) do
      nil -> :ok
      transformed -> Code.eval_quoted(transformed, [], file: source_path)
    end

  _ ->
    :ok
end)

case Process.get(:w7_target_count) do
  1 ->
    :ok

  0 ->
    raise "law #{target_name} not found in module #{inspect(target_module)}"

  count ->
    raise "law #{target_name} is ambiguous across #{count} modules; pass --module"
end
'''


def docker(args, *, input_data=None, text=True, check=True):
    return subprocess.run(
        ["docker", *args],
        input=input_data,
        text=text,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=check,
    )


def make_archive():
    archive = subprocess.run(
        ["git", "archive", "--format=tar", "HEAD"],
        cwd=ROOT,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        check=True,
    ).stdout
    docker(["exec", CONTAINER, "mkdir", "-p", CONTAINER_ROOT])
    docker(
        ["exec", "-i", CONTAINER, "tar", "-xf", "-", "-C", CONTAINER_ROOT],
        input_data=archive,
        text=False,
    )


def write_container_file(path, contents):
    docker(["exec", CONTAINER, "mkdir", "-p", str(Path(path).parent)])
    docker(
        ["exec", "-i", CONTAINER, "sh", "-c", f"cat > {path}"],
        input_data=contents,
    )


def build_probe(source_path, target_name, target_module, cert_path):
    text = ELIXIR_PROBE.replace("__SOURCE_PATH__", json.dumps(source_path))
    text = text.replace("__TARGET_NAME__", json.dumps(target_name))
    text = text.replace(
        "__TARGET_MODULE__",
        "nil" if target_module is None else json.dumps(target_module.removeprefix("Elixir.")),
    )
    text = text.replace("__CERT_PATH__", json.dumps(cert_path))
    return text


def parse_args():
    parser = argparse.ArgumentParser(
        description=(
            "Run one original law through Lynx.Case's Shen backend in "
            "lynx-shen-otp29. The source must be a complete example module "
            "containing exactly the selected law identity; unrelated laws "
            "are omitted from the temporary probe."
        )
    )
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--example", type=Path, help="example .exs containing the original law")
    source.add_argument(
        "--law-source",
        type=Path,
        help="complete .exs source module containing one law (or the selected law)",
    )
    parser.add_argument("--name", required=True, help="law name, without arity")
    parser.add_argument(
        "--module",
        help="module containing the law (needed only when names repeat in the example)",
    )
    cert = parser.add_mutually_exclusive_group(required=True)
    cert.add_argument("--certificate", type=Path, help="certificate file on the host")
    cert.add_argument("--certificate-text", help="literal certificate text")
    return parser.parse_args()


def main():
    args = parse_args()
    source = args.example or args.law_source
    if not source.is_absolute():
        source = (ROOT / source).resolve()
    if not source.is_file():
        raise SystemExit(f"law source not found: {source}")

    if args.certificate is not None:
        cert_text = args.certificate.read_text()
    else:
        cert_text = args.certificate_text
    if not cert_text.strip():
        raise SystemExit("certificate is empty")

    source_container = f"{CONTAINER_ROOT}/{source.relative_to(ROOT).as_posix()}"
    cert_container = f"{CONTAINER_ROOT}/candidate.sexp"
    probe_container = f"{CONTAINER_ROOT}/probe.exs"

    try:
        make_archive()
        write_container_file(source_container, source.read_text())
        write_container_file(cert_container, cert_text)
        write_container_file(
            probe_container,
            build_probe(source_container, args.name, args.module, cert_container),
        )
        # Lynx.Case writes traces beneath the probe checkout's tmp/ directory.
        # Clear only that generated directory so old traces cannot be mistaken
        # for evidence from this invocation.
        docker(["exec", CONTAINER, "rm", "-rf", f"{CONTAINER_ROOT}/tmp"])
        runner = (
            ["elixir", probe_container]
            if source.relative_to(ROOT).parts[:2] == ("examples", "deps")
            else ["mix", "run", probe_container]
        )
        result = docker(
            [
                "exec",
                "-w",
                CONTAINER_ROOT,
                "-e",
                f"LYNX_SHEN_HOST={SHEN_HOST}",
                "-e",
                "LYNX_BACKEND=shen",
                "-e",
                "LYNX_CACHE=0",
                "-e",
                "LYNX_DEBUG=shen",
                "-e",
                "LYNX_SHEN_EXPLAIN=1",
                CONTAINER,
                *runner,
            ],
            check=False,
        )
        logs = docker(
            [
                "exec",
                CONTAINER,
                "sh",
                "-c",
                f"if [ -d {CONTAINER_ROOT}/tmp ]; then find {CONTAINER_ROOT}/tmp -name checker.log -exec grep -l -F '{args.name}' {{}} + | xargs -r cat; fi",
            ],
            check=False,
        )
    except subprocess.CalledProcessError as error:
        print("rejected")
        print(error.stdout or error.stderr or str(error), file=sys.stderr)
        return 1

    accepted = result.returncode == 0
    print("accepted" if accepted else "rejected")
    if logs.stdout:
        print(logs.stdout.rstrip())
    # Keep compiler and checker diagnostics available when a probe fails for
    # a reason other than the law verdict.
    if not accepted:
        print(result.stdout[-6000:], file=sys.stderr)
    return 0 if accepted else 1


if __name__ == "__main__":
    raise SystemExit(main())
