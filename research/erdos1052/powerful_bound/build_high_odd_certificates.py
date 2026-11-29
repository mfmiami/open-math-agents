"""Reproduce the binary exponent 41–128 certificates using only the standard library."""
import json
from math import prod
from pathlib import Path
import re

import build_odd_component_certificates as base
from build_finite_axis_certificates import nesting, list_lit

ROOT = Path(__file__).resolve().parent
BATCHES = ((41, 50), (51, 60), (61, 70), (71, 80), (81, 90),
           (91, 100), (101, 110), (111, 120), (121, 128))
MODULE = "HighOddComponentPrimes"


def generate():
    record = json.loads((ROOT / "high_odd_factors.json").read_text())
    hints = {int(n): p for n, p in record["composite_divisors"].items()}
    primes = record["large_primes"]
    graph = {int(p): proof for p, proof in record["lucas"].items()}
    prior = set(map(int, re.findall(r"theorem prime(\d+) ", (ROOT / "FiniteAxisPrimes.lean").read_text())))
    required = set(primes)
    for _, factors in graph.values():
        required.update(q for q, _ in factors)
    lines = ["import FiniteAxisPrimes", "import PrimePowerDecision", "",
             "/-! Certified primes used in the decision trees for binary exponents 41 to 128. -/",
             "namespace " + MODULE,
             "open FinitePrimeCertificates PrimePowerDecision", "set_option maxRecDepth 32768", ""]
    for p in sorted(required):
        name = f"theorem prime{p} : Nat.Prime {p} :="
        if p in prior:
            lines.append(f"{name} FiniteAxisPrimes.prime{p}")
        elif p <= 20000:
            lines.append(f"{name} CoreRows.checkPrime_sound (by decide +kernel)")
        else:
            g, factors = graph[p]
            assert all(2 <= q < p and e > 0 for q, e in factors)
            assert prod(q**e for q, e in factors) == p - 1
            assert pow(g, p-1, p) == 1 and all(pow(g, (p-1)//q, p) != 1 for q, _ in factors)
            vals = list_lit(f"({q},{e})" for q, e in factors)
            bases = nesting([f"prime{q}" for q, _ in factors])
            lines += [name, f"  certify {p} {g} {p.bit_length()} {vals} {bases} (by decide +kernel)"]
    lines += ["", f"def table : List ℕ := {list_lit(primes)}",
              "private theorem entries : AxisCollisionCertificates.primePath table :=",
              "  " + nesting([f"prime{p}" for p in primes]),
              "def test := trialOrList table",
              "theorem valid {p : ℕ} (ok : test p=true) : Nat.Prime p := trialOrList_sound entries ok",
              "", f"end {MODULE}", f"#print axioms {MODULE}.valid"]
    (ROOT / (MODULE + ".lean")).write_text("\n".join(lines) + "\n")

    def factor(n):
        if n < 20000:
            return base.least_factor(n)
        p = hints.get(n, n)
        assert n % p == 0 and (p in required or p <= 20000)
        return p

    for lo, hi in BATCHES:
        base.batch(lo, hi, factor, MODULE)


if __name__ == "__main__":
    generate()
