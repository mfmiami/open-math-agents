"""Regenerate the Lean certificates for binary exponents forcing repeated odd primes."""
import json
from math import prod
from pathlib import Path
import re

from build_finite_axis_certificates import list_lit, nesting

ROOT = Path(__file__).resolve().parent
GROUPS = range(3, 9)


def write_module(path, lines):
    content = "\n".join(lines) + "\n"
    if not path.exists() or path.read_text() != content:
        path.write_text(content)


def build():
    record = json.loads((ROOT / "repeated_prime_traces.json").read_text())
    entries = {int(d): row for d, row in record["entries"].items()}
    graph = {int(p): proof for p, proof in record["lucas"].items()}
    known = {}
    for module in ["FiniteAxisPrimes", "HighOddComponentPrimes"]:
        for p in re.findall(r"theorem prime(\d+) ", (ROOT / (module + ".lean")).read_text()):
            known[int(p)] = module
    required = {p for row in entries.values() for path in row["traces"] for p in path}
    for _, factors in graph.values():
        required.update(q for q, _ in factors)
    primes = ["import HighOddComponentPrimes", "", "/-! Primality proofs for the repeated-prime traces. -/",
              "namespace RepeatedTracePrimes", "open FinitePrimeCertificates", ""]
    for p in sorted(required):
        head = f"theorem prime{p} : Nat.Prime {p} :="
        if p in known:
            primes.append(f"{head} {known[p]}.prime{p}")
        elif p <= 20000:
            primes.append(f"{head} CoreRows.checkPrime_sound (by decide +kernel)")
        else:
            g, factors = graph[p]
            assert prod(q**e for q, e in factors) == p-1
            assert pow(g, p-1, p) == 1
            assert all(pow(g, (p-1)//q, p) != 1 for q, _ in factors)
            factors_lit = list_lit(f"({q},{e})" for q, e in factors)
            prime_proof = nesting([f"prime{q}" for q, _ in factors])
            primes += [head, f"  certify {p} {g} {p.bit_length()} {factors_lit} {prime_proof} (by decide +kernel)"]
    primes += ["", "end RepeatedTracePrimes", f"#print axioms RepeatedTracePrimes.prime{max(required)}"]
    write_module(ROOT / "RepeatedTracePrimes.lean", primes)

    for k in GROUPS:
        module = f"RepeatedTraces{k}"
        lines = ["import RepeatedTracePrimes", "import RepeatedPrimeTraces", "",
                 f"/-! Binary exponent progressions forcing {k} squared odd primes. -/",
                 f"namespace {module}", "open RepeatedPrimeTraces RepeatedTracePrimes",
                 "set_option exponentiation.threshold 1024", "set_option maxRecDepth 65536", "set_option maxHeartbeats 12000000", ""]
        ds = sorted(d for d, entry in entries.items() if entry["squares"] == k)
        for d in ds:
            paths = entries[d]["traces"]
            lines += [f"def rows{d} : List (List ℕ) := " + list_lit(list_lit(path) for path in paths),
                      f"theorem valid{d} : Valid {d} rows{d} := by"]
            for path in paths:
                pr = nesting([f"prime{p}" for p in path])
                lines.append(f"  apply valid_cons (row:={list_lit(path)}) {pr} (by decide +kernel)")
            lines += ["  simp [Valid]", f"theorem bound{d} : Holds ({d},{k}) := by",
                      f"  intro n h rem", f"  exact lower h (by decide : 2≤{d}) rfl rem rows{d} valid{d} (by decide +kernel : cover {k-1} rows{d} []=true)", ""]
        lines += ["def entries : List Entry := " + list_lit(f"({d},{k})" for d in ds),
                  "theorem checked : Verified entries :=", "  " + nesting([f"bound{d}" for d in ds]),
                  f"end {module}", f"#print axioms {module}.checked"]
        write_module(ROOT / (module + ".lean"), lines)


if __name__ == "__main__":
    build()
