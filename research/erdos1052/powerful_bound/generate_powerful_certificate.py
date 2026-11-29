"""Print the Lean certificate table for a bound on the powerful part.

Run python3 generate_powerful_certificate.py 200000000 --directory . to rebuild
the data modules and final theorem. PeelingTheory.lean contains the verifier.
The Lean verifier independently checks the table's contents and coverage.
"""
import argparse
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path
import re
import sys


KNOWN = [
    (1, 6, [2, 3]),
    (4, 60, [2, 2, 3, 5]),
    (9, 90, [2, 3, 3, 5]),
    (64, 87360, [2] * 6 + [3, 5, 7, 13]),
    (163840000, 146361946186458562560000,
     [2] * 18 + [3] + [5] * 4 + [7, 11, 13, 19, 37, 79, 109, 157, 313]),
]


def smallest_prime(n):
    if n % 2 == 0:
        return 2
    for candidate in range(3, isqrt(n) + 1, 2):
        if n % candidate == 0:
            return candidate
    return n


def core_factors(n):
    factors = []
    local_sum = 1
    while n > 1:
        p = smallest_prime(n)
        power = 1
        while n % p == 0:
            factors.append(p)
            power *= p
            n //= p
        local_sum *= 1 + power
    return factors, local_sum


def peeling_steps(core, sigma):
    numerator, denominator = 2 * core, sigma
    current = core
    steps = []
    while True:
        common = gcd(numerator, denominator)
        numerator //= common
        denominator //= common
        if denominator == 1:
            return steps, current if numerator == 1 else None
        shared = gcd(current, denominator)
        p = smallest_prime(shared if shared > 1 else denominator)
        steps.append(p)
        if current % p == 0:
            return steps, None
        current *= p
        numerator *= p
        denominator *= 1 + p


def pack(factors, steps):
    width = max(2, *factors, *steps).bit_length()
    if max(width, len(factors), len(steps)) >= 64:
        raise ValueError("certificate exceeds a six-bit header field")
    payload = 0
    for p in reversed(factors + steps):
        payload = (payload << width) + p
    header = width + (len(factors) << 6) + (len(steps) << 12)
    return 2 + 2 * (header + (payload << 18))


def combine(names, operation):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"({operation} {combine(names[:mid], operation)} {combine(names[mid:], operation)})"


def names_list(values):
    return "[" + ",".join(map(str, values)) + "]"


def generate(bound, block_size):
    known = [(c, n, factors) for c, n, factors in KNOWN if c <= bound]
    if bound < 9:
        raise ValueError("the small-exponent lemma requires the first three known cases")
    allowed = {(c, n) for c, n, _ in known}
    whitelist = names_list([n for _, n, _ in known])

    @lru_cache(maxsize=65536)
    def certificate(core):
        if core % 32:
            return 0
        factors, sigma = core_factors(core)
        steps, result = peeling_steps(core, sigma)
        if result is not None and (core, result) not in allowed:
            raise ArithmeticError(f"unexpected completion for {core}: {result}")
        return pack(factors, steps)

    lines = [f"namespace CoreBound{bound}", "open CoreRows PrimeCoordinates",
             f"def known : List ℕ := {whitelist}", "set_option maxRecDepth 20000",
             "set_option maxHeartbeats 12000000", ""]
    b = 1
    bands = []
    while b**3 <= bound:
        max_a = isqrt(bound // b**3)
        segments = []
        for start in range(1, max_a + 1, block_size):
            stop = min(start + block_size, max_a + 1)
            data = [str(certificate(a*a*b**3)) for a in range(start, stop)]
            numerals = ",\n    ".join(",".join(data[i:i+4]) for i in range(0, len(data), 4))
            name = f"line{b}_{start}"
            segments.append(name)
            lines.extend([f"private theorem {name} : Segment known {b} {start} {stop} :=",
                          f"  segment_certificate known {b} {start} [{numerals}] (by decide +kernel)", ""])
        name = f"band{b}"
        bands.append(name)
        lines.extend([f"private theorem {name} : Band known {bound} {b} {b+1} :=",
                      f"  one_band (stop:={max_a+1}) (by decide) " + combine(segments, "join_segments"), ""])
        b += 1

    lines.extend([f"theorem only_list {{n : ℕ}} (h : Erdos1052.IsUnitaryPerfect n) (bounded : core n≤{bound}) : n∈known :=",
                  f"  of_bands (stop:={b}) (by decide) " + combine(bands, "join_bands") + " h bounded", "",
                  f"theorem classification (n : ℕ) : Erdos1052.IsUnitaryPerfect n ∧ core n≤{bound} ↔ n∈({whitelist} : List ℕ) := by",
                  "  constructor", "  · exact fun ⟨u,cap⟩ ↦ only_list u cap", "  · intro mem",
                  "    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem",
                  "    rcases mem with " + "|".join("rfl" for _ in known)])
    for _, _, factors in known:
        lines.append("    · exact CoreRows.witness " + names_list(factors) + " (by decide)" * 5)
    lines.extend(["", "/-- A unitary perfect number outside the five known examples has a larger powerful part. -/",
                  "theorem further {n : ℕ} (u : Erdos1052.IsUnitaryPerfect n) (other : n∉known) :",
                  f"    {bound}<core n := by", "  by_contra! low", "  exact other (only_list u low)",
                  "", f"end CoreBound{bound}"])
    end = lines.pop()
    lines.extend(["/-- Evaluate the powerful part using a supplied complete prime factorization. -/",
                  "private theorem core_of_factors (l : List ℕ) {n A : ℕ} (prod : l.prod=n)",
                  "    (primes : l.all (fun p ↦ decide (Nat.Prime p))=true)",
                  "    (value : (∏ p∈l.toFinset.filter (fun p ↦ l.count p≠1),p^(l.count p))=A) : core n=A := by",
                  "  have perm := Nat.primeFactorsList_unique prod (fun p hp ↦ of_decide_eq_true (List.all_eq_true.mp primes p hp))",
                  "  have supp : l.toFinset=n.primeFactors := by",
                  "    ext p",
                  "    simpa only [Nat.primeFactors,List.mem_toFinset] using (perm.mem_iff (a:=p))",
                  "  have cnt (p : ℕ) : l.count p=n.factorization p :=",
                  "    (perm.count_eq p).trans Nat.primeFactorsList_count_eq",
                  "  simp only [cnt,supp] at value",
                  "  exact value", "",
                  "/-- The powerful parts in the same order as the classified numbers. -/",
                  "theorem powerful_parts : known.map core=" + names_list([c for c, _, _ in known]) + " := by"])
    for index, (c, n, factors) in enumerate(known):
        lines.extend([f"  have value{index} : core {n}={c} :=",
                      "    core_of_factors " + names_list(factors) + " (by decide)" * 3])
    lines.extend(["  change " + names_list([f"core {n}" for _, n, _ in known]) +
                  "=" + names_list([c for c, _, _ in known]),
                  "  rw [" + ",".join(f"value{i}" for i in range(len(known))) + "]", "", end])
    return "\n".join(lines) + "\n"



def write_modules(bound, block_size, destination):
    """Keep each kernel check small enough for an ordinary workstation."""
    destination.mkdir(parents=True, exist_ok=True)
    namespace = f"CoreBound{bound}"
    prefix = f"Powerful{bound}"
    paragraphs = generate(bound, block_size).strip().split("\n\n")
    initial, *body = paragraphs
    header = (f"namespace {namespace}\nopen CoreRows PrimeCoordinates\n"
              "set_option maxRecDepth 20000\nset_option maxHeartbeats 12000000\n\n")
    modules = []

    def emit(name, imports, contents):
        text = "".join(f"import {item}\n" for item in imports)
        if name == f"PowerfulPart{bound}":
            text += ("\n/-!\n# Unitary perfect numbers with bounded powerful part\n\n"
                     f"`classification` gives the full list through powerful part {bound:,}. "
                     "`powerful_parts` computes the corresponding values in order. "
                     "The imported modules verify every candidate row.\n-/\n")
        text += "\n" + contents.rstrip() + "\n"
        (destination / (name + ".lean")).write_text(text)
        modules.append(name)

    defs = prefix + "Defs"
    emit(defs, ["PeelingTheory"], initial + f"\nend {namespace}")
    rows = []
    bands = []
    tail = []
    row_modules = []
    band_modules = []
    cells = 0

    def flush_rows():
        name = prefix + f"Rows{len(row_modules)+1:02}"
        emit(name, [defs], header + "\n\n".join(rows) + f"\nend {namespace}")
        row_modules.append(name)
        rows.clear()

    for paragraph in body:
        if paragraph.startswith("private theorem line"):
            match = re.search(r"Segment known [0-9]+ ([0-9]+) ([0-9]+)", paragraph)
            start, stop = map(int, match.groups())
            if rows and (cells + stop - start > 2048 or len(rows) >= 100):
                flush_rows()
                cells = 0
            rows.append(paragraph.removeprefix("private "))
            cells += stop - start
        elif paragraph.startswith("private theorem band"):
            bands.append(paragraph.removeprefix("private "))
        else:
            tail.append(paragraph)
    if rows:
        flush_rows()
    for offset in range(0, len(bands), 100):
        name = prefix + f"Bands{len(band_modules)+1:02}"
        batch = "\n\n".join(bands[offset:offset+100])
        emit(name, row_modules, header + batch + f"\nend {namespace}")
        band_modules.append(name)
    audit = (f"\n\n#print axioms {namespace}.classification"
             f"\n#print axioms {namespace}.further"
             f"\n#print axioms {namespace}.powerful_parts")
    emit(f"PowerfulPart{bound}", band_modules, header + "\n\n".join(tail) + audit)
    return modules


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    parser.add_argument("--block-size", type=int, default=64)
    parser.add_argument("--directory", type=Path)
    args = parser.parse_args()
    if args.block_size < 1:
        parser.error("block size must be positive")
    if args.directory:
        print("\n".join(write_modules(args.bound, args.block_size, args.directory)))
    else:
        sys.stdout.write(generate(args.bound, args.block_size))
