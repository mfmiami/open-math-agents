"""Regenerate the conditional exponent tables and their exact counting certificate."""
import ast
import re
from fractions import Fraction
from math import lcm
from pathlib import Path

import build_sieve as sieve

MAX_PRIME = 3_000_000
MAX_ODD_TRIGGER = 1009
MAX_SEED_DEGREE = 5000


def published():
    profiles = {z: [[] for _ in range(8)] for z in (2, 5)}
    pattern = r"private def row([25])_(\d+)_\d+ : Row := (\[.*\])"
    for z, level, entries in re.findall(pattern, Path("SieveTable.lean").read_text()):
        profiles[int(z)][int(level)].extend(ast.literal_eval(entries))
    assert [sum(map(len, r)) for r in profiles.values()] == [126, 156]
    return profiles


def discover(z, scale, other_degree, primes, factors, previous):
    other = 5 if z == 2 else 2
    multiplier = 1 + other**other_degree if other_degree else 1
    other_primes = factors[other][other_degree] if other_degree else []
    added = []
    covered = {q for q, _ in previous}
    for q in primes:
        degree = scale*q
        if degree > MAX_SEED_DEGREE:
            break
        if q in covered:
            continue
        seed = (1+z**degree)*multiplier
        starts = set(factors[z][degree]+other_primes)
        trace = sieve.collision_trace(seed, starts)
        if trace is not None:
            assert sieve.replays(seed, trace)
            added.append((q, trace))
    return added


def additions(lines, name, entries, test):
    groups = []
    for j in range(0, len(entries), 3):
        group = f"{name}_{j//3}"
        rows = ",".join(f"({q},{str(trace).replace(' ', '')})" for q, trace in entries[j:j+3])
        lines += [f"private def {group} : Row := [{rows}]",
                  f"private theorem {group}_ok : {test} {group}=true := by decide +kernel"]
        groups.append(group)
    expr, proof = "[]", "rfl"
    for group in reversed(groups):
        expr = f"{group}++({expr})"
        proof = f"join_{test.split()[0]} {group}_ok ({proof})"
    lines += [f"def {name} : Row := {expr}",
              f"theorem {name}_ok : {test} {name}=true := {proof}", ""]


def main():
    baseline = published()
    sieve.MAX_DEGREE = MAX_SEED_DEGREE
    sieve.PRIMES = sieve.primes_through(MAX_PRIME)
    factors = {z: sieve.seeds(z) for z in (2, 5)}
    triggers = [p for p in sieve.PRIMES if 2 < p <= MAX_ODD_TRIGGER]
    extras = {z: [[] for _ in range(8)] for z in (2, 5)}
    for z, levels in ((2, [1, 7]), (5, [1, 2, 6])):
        for level in levels:
            extras[z][level] = discover(z, 2**level, 0, triggers, factors, baseline[z][level])
    full = {z: [a+b for a,b in zip(extras[z], baseline[z])] for z in (2, 5)}
    special = {f: discover(2, 2, f, triggers, factors, full[2][1]) for f in (2, 64)}
    period = int(re.search(r"def period : ℕ := (\d+)", Path("SieveTable.lean").read_text()).group(1))
    for row in [*extras[2], *extras[5], *special.values()]:
        for q, _ in row:
            period = lcm(period, 256*q)
    def units(level, row):
        mass = sieve.row_fraction(row)*period/2**(level+1)
        assert mass.denominator == 1
        return int(mass)
    def axis(z):
        return sum(units(i, row) for i, row in enumerate(full[z]) if i) + period//256
    a, b = axis(2), axis(5)
    bins = {f: units(f.bit_length()-1, full[5][f.bit_length()-1]) for f in special}
    amount = {}
    for f in special:
        amount[f] = a-units(1,full[2][1])+units(1,special[f]+full[2][1])
    numerator = (b-sum(bins.values()))*a+sum(bins[f]*amount[f] for f in special)
    print("additional single-axis rules", sum(map(len,extras[2]))+sum(map(len,extras[5])))
    print("mixed rules", {f:len(r) for f,r in special.items()})
    print("survivor coefficient", float(Fraction(numerator,period**2)))
    lines = ['''import CoupledRows
import JointBands

/-! Extra certificates for even exponents and for two ranges of the exponent of five.
Regenerate with build_coupled_sieve.py. Each prime and trace is checked in the kernel. -/

namespace CoupledTable
open SieveProfiles CoupledRows JointBands

private theorem join_testRow {z s : ℕ} {r t : Row}
    (a : testRow z s r=true) (b : testRow z s t=true) : testRow z s (r++t)=true := by
  simpa only [testRow,List.all_append,Bool.and_eq_true] using And.intro a b

private theorem join_crossCheck {f : ℕ} {r t : Row}
    (a : crossCheck f r=true) (b : crossCheck f t=true) : crossCheck f (r++t)=true := by
  simpa only [crossCheck,List.all_append,Bool.and_eq_true] using And.intro a b

private theorem joinRows {z s : ℕ} {r : Row} {rs : List Row}
    (a : testRow z s r=true) (b : certified z (2*s) rs=true) :
    certified z s (r::rs)=true := by simp [certified,a,b]
''']
    for z in (2,5):
        names = []
        proof = 'rfl'
        for i, row in enumerate(extras[z]):
            name = f"row{z}_{i}"
            if row:
                additions(lines, name, row, f"testRow {z} {2**i}")
            names.append(name if row else '[]')
        for name in reversed(names):
            proof = f"joinRows {name+'_ok' if name!='[]' else 'rfl'} ({proof})"
        name = 'two' if z==2 else 'five'
        lines += [f"private def extra_{name} : List Row := [{','.join(names)}]",
                  f"private theorem ok_{name} : certified {z} 1 extra_{name}=true := {proof}",
                  f"def {name} := extend extra_{name} SieveTable.{name}",
                  f"theorem {name}_ok : certified {z} 1 {name}=true := extend_ok _ _ ok_{name} SieveTable.{name}_ok",""]
    for f,row in special.items():
        additions(lines, f"cross{f}", row, f"crossCheck {f}")
    lines += [f"def period : ℕ := {period}",
              "def evenLevels (i : ℕ) := decide (i≠0)",
              "def otherLevels (i : ℕ) := decide (i≠0 ∧ i≠1 ∧ i≠6)",
              "def aBase := bandFor two evenLevels",
              "def aTwo := bandFor (conditional cross2 two) evenLevels",
              "def aSixtyFour := bandFor (conditional cross64 two) evenLevels",
              "def bOther := bandFor five otherLevels",
              "def bTwo := bandFor five (fun i ↦ i==1)",
              "def bSixtyFour := bandFor five (fun i ↦ i==6)",""]
    for name, count in [('aBase',a),('aTwo',amount[2]),('aSixtyFour',amount[64]),
                        ('bOther',b-sum(bins.values())),('bTwo',bins[2]),('bSixtyFour',bins[64])]:
        lines += [f"theorem {name}_aligned : aligned {name}.rows period=true := by decide +kernel",
                  f"theorem {name}_count : mass {name} period={count} := by decide +kernel"]
    lines += ["end CoupledTable","#print axioms CoupledTable.two_ok","#print axioms CoupledTable.five_ok",
              "#print axioms CoupledTable.cross2_ok","#print axioms CoupledTable.cross64_ok"]
    Path("CoupledTable.lean").write_text("\n".join(lines)+"\n")


if __name__ == "__main__":
    main()
