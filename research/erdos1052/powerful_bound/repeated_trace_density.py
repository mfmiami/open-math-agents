"""Compute the exact density of the certified odd-multiple progressions."""
from fractions import Fraction
from functools import lru_cache
from math import gcd, lcm, prod
from pathlib import Path
import json


def minimal(values):
    survivors = []
    for d in sorted(set(values)):
        if not any(d % j == 0 for j in survivors):
            survivors.append(d)
    return tuple(survivors)


@lru_cache(None)
def avoiding(moduli):
    if not moduli:
        return Fraction(1)
    if moduli[0] == 1:
        return Fraction(0)
    # Choose the event with the most common factors with the other events.
    d = max(moduli, key=lambda d: sum(gcd(d, e) > 1 for e in moduli))
    rest = tuple(e for e in moduli if e != d)
    induced = minimal(e // gcd(e, d) for e in rest)
    return avoiding(rest) - avoiding(induced) / d


@lru_cache(None)
def by_prime(moduli):
    if not moduli:
        return Fraction(1)
    if moduli[0] == 1:
        return Fraction(0)
    m = moduli[0]
    p = next(i for i in range(2, m + 1) if m % i == 0)
    parts = []
    for d in moduli:
        e = 0
        while d % p == 0:
            e += 1
            d //= p
        parts.append((e, d))
    maximum = max(e for e, _ in parts)
    total = Fraction()
    for j in range(maximum + 1):
        probability = Fraction(p-1,p**(j+1)) if j < maximum else Fraction(1,p**j)
        total += probability * by_prime(minimal(d for e,d in parts if e <= j))
    return total


def layer_moduli(entries, threshold):
    layers = {}
    for d, strength in entries:
        if strength >= threshold:
            two = d & -d
            layers.setdefault(two, []).append(d // two)
    return {two: minimal(row) for two, row in layers.items()}


def fractions(entries, threshold):
    layers = layer_moduli(entries, threshold)
    first = sum((1-avoiding(row)) / (2*two) for two,row in layers.items())
    second = sum((1-by_prime(row)) / (2*two) for two,row in layers.items())
    assert first == second
    return first


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("repeated_prime_traces.json").read_text())
    entries = [(int(d), row["squares"]) for d,row in data["entries"].items()]
    for k in range(3,9):
        share = fractions(entries, k)
        print(k, str(share), f"{float(100*share):.9f}%")
    print('states',avoiding.cache_info(),by_prime.cache_info())
