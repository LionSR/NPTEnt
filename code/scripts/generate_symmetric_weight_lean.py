#!/usr/bin/env python3
"""Export kernel-decide tables from exact full-weight Gram witnesses.

These theorems prove positivity of the stored matrices only, not their
identification with occupation formulas or completeness of the weights.
"""
import argparse
import json
from pathlib import Path

from generate_symmetric_weight_gram import accept


def array(xs):
    values = list(map(str, xs))
    lines = [", ".join(values[i:i+4]) for i in range(0,len(values),4)]
    return "#[" + ",\n     ".join(lines) + "]"


def declarations(data, max_order, namespace):
    parts = ["module",
             "public import NPTEnt.SymmetricWeight.Block",
             "/-! Exact positivity checks for stored full-weight blocks.\nNo occupation-entry identification or coverage claim is made here. -/",
             "@[expose] public section",
             "open scoped ComplexOrder",
             "namespace NPTEnt.SymmetricWeight." + namespace,
             "set_option maxRecDepth 100000",
             "set_option linter.style.longLine false in\nsection"]
    records = [r for r in data["blocks"] if len(r["matrix"]) <= max_order]
    for i, r in enumerate(records):
        a, b = r["matrix"], r["gram"]
        margin = accept(a, b, data["scale"], data["bits"])
        if margin is None or margin != r["margin"]:
            raise ValueError("Invalid exact witness or margin")
        weight = "[" + ", ".join(map(str, r["weight"])) + "]"
        parts.append("def block%d : Block :=\n  ⟨%s, %d, %d, %d, %d,\n   %s,\n   %s⟩" %
                     (i, weight, r["form"], len(a), data["scale"], data["bits"],
                      array(x for row in a for x in row), array(x for row in b for x in row)))
        parts.append("set_option maxHeartbeats 0 in\n-- The finite integer witness is reduced by the kernel.\ntheorem block%d_checked : block%d.checked = true := by decide +kernel" % (i,i))
        parts.append("theorem block%d_positive : (complexify block%d.matrix).PosSemidef :=\n  block%d.posSemidef block%d_checked" % (i,i,i,i))
    parts.append("end\n\nend NPTEnt.SymmetricWeight." + namespace)
    return "\n\n".join(parts) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--max-order", type=int, default=13)
    parser.add_argument("--namespace", default="FiveSmall")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    content = declarations(json.loads(args.source.read_text()), args.max_order, args.namespace)
    if args.check:
        if args.output.read_text() != content:
            raise SystemExit("Generated Lean tables differ")
    else:
        args.output.write_text(content)
    print("Exact witnesses accepted; Lean table " + ("matches" if args.check else "written"))


if __name__ == "__main__":
    main()
