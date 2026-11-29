"""Recompute the finite sieve counts, modular divisors, and density coefficient."""
import ast
from fractions import Fraction
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def source(name):
    return (ROOT / (name + ".lean")).read_text()


def verify_five():
    groups = re.findall(r"private def group\d+ : List Row := (\[.*\])", source("FiveResidueSieve"))
    witnesses = [tuple(row) for group in groups for row in ast.literal_eval(group)]
    assert len(witnesses) == len({d for d, _ in witnesses}) == 185
    for degree, modulus in witnesses:
        assert 0 < degree <= 10000 and degree % 2 == 0
        assert modulus % 12 == 5 and pow(5, degree, modulus) == modulus - 1

    record = json.loads((ROOT / "finite_axis_certificates.json").read_text())
    old = {degree for degree, _ in record["axes"]["5"]["entries"]}
    for name in ["SieveTable", "CoupledTable"]:
        groups = re.findall(r"private def row5_(\d+)_\d+ : Row := (\[.*\])", source(name))
        for level, rows in groups:
            old.update((1 << int(level)) * q for q, _ in ast.literal_eval(rows))
    assert len(old) == 241
    sieve = set(range(2, 10001, 2))
    for degree in old:
        sieve.difference_update(range(degree, 10001, 2 * degree))
    before = len(sieve)
    for degree, _ in witnesses:
        assert degree in sieve
        sieve.difference_update(range(degree, 10001, 2 * degree))
    assert (before, len(sieve)) == (915, 721)
    return before, len(sieve)


def verify_fermat():
    pattern = (r"private theorem row(\d+) .*?\(factor \(q:=(\d+)\).*?\n"
               r"    (\[[\d,]+\])")
    rows = re.findall(pattern, source("HigherFermatLayers"), flags=re.S)
    expected = set(range(13, 33)) - {20, 24}
    assert len(rows) == len(expected) and {int(j) for j, _, _ in rows} == expected
    for j, modulus, path in rows:
        j, modulus = int(j), int(modulus)
        assert pow(2, 1 << j, modulus) == modulus - 1
        seen = set()
        value = modulus
        for q in ast.literal_eval(path):
            assert q > 1 and 10 % q and value % q == 0
            if q in seen:
                break
            seen.add(q)
            value = (value // q) * (1 + q)
        else:
            raise AssertionError(f"No collision for Fermat index {j}")
    return len(rows)


def coefficient():
    binary = sum(Fraction(1, 1 << k) for k in (21, 25, 33))
    period = int(re.search(r"def period : ℕ := (\d+)", source("CoupledTable"))[1])
    mass = int(re.search(r"theorem five_count : mass fiveBand period=(\d+)", source("BinarySieveDensity"))[1])
    value = binary * Fraction(mass, period)
    assert value < Fraction(6196735, 10**14)
    return value


if __name__ == "__main__":
    before, after = verify_five()
    print(f"Even five-exponents through 10,000: {before} before, {after} after.")
    print(f"Additional Fermat indices checked: {verify_fermat()}.")
    print(f"Upper-density coefficient: {float(coefficient()):.16g}.")
