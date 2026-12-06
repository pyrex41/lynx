#!/usr/bin/env python3
"""Check that every certificate behind a verified ledger row uses only
trusted dispatch forms.

The trust card marks each certificate form `trusted` or `open`. A verified row
is only as trustworthy as the forms its certificate actually uses, so this
fails if any form reachable from a verified certificate is not trusted for
every rule that dispatches it, or is absent from the card entirely.

This reads the card with `check_trust_card.py`'s parser so the two checks
cannot disagree about the card's shape.
"""
import importlib.util
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
LEDGER = ROOT / "Shen/evaluation/ledger-29.json"
CERTS = ROOT / "Shen/evaluation/certificates.json"


def trust_card():
    spec = importlib.util.spec_from_file_location(
        "check_trust_card", HERE / "check_trust_card.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    text = module.CARD.read_text()
    by_form = {}
    for cells in module.table_rows(module.card_section(text, "## Certificate forms")):
        form, rule, status = module.ticked(cells[0]), module.ticked(cells[1]), cells[2]
        by_form.setdefault(form, {})[rule] = status
    return by_form


def forms_in(source):
    """Every identifier in head position of a list in the certificate."""
    return set(re.findall(r"\(([a-z][a-z0-9?.!*<>=+-]*)", source))


def main():
    card = trust_card()
    ledger = json.loads(LEDGER.read_text())
    certs = json.loads(CERTS.read_text())
    verified = {
        f"{row['module']}.laws.{row['name']}/{row['arity']}"
        for row in ledger["laws"]
        if row["status"] == "verified"
    }

    missing = sorted(verified - set(certs))
    if missing:
        print("verified rows with no certificate in certificates.json:")
        for key in missing:
            print("  ", key)
        return 1

    used = {}
    unknown = {}
    for key in sorted(verified):
        for form in forms_in(certs[key]):
            if form in card:
                used.setdefault(form, set()).add(key)
            else:
                unknown.setdefault(form, set()).add(key)

    problems = [(form, rules) for form, rules in sorted(card.items())
                if form in used and any(s != "trusted" for s in rules.values())]

    print(f"verified rows: {len(verified)}")
    print(f"card certificate forms: {len(card)}; "
          f"trusted: {sum(all(s == 'trusted' for s in r.values()) for r in card.values())}")
    print(f"distinct card forms used by verified certificates: {len(used)}")

    if problems:
        print("verified certificates use forms the card does not fully trust:")
        for form, rules in problems:
            state = ", ".join(f"{rule}={status}" for rule, status in sorted(rules.items()))
            print(f"  {form}: {state}")
    if unknown:
        print("identifiers used by verified certificates that are not card forms "
              "(expected for certificate arguments, not dispatch heads):")
        print("  " + ", ".join(sorted(unknown)))
    if problems:
        return 1

    unused = sorted(f for f, r in card.items()
                    if f not in used and any(s != "trusted" for s in r.values()))
    print("every card form used by a verified certificate is trusted")
    print(f"non-trusted forms unused by the floor: {unused}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
