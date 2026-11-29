"""Check the outputs of verify_smallest_factor.cpp and verify_cubic_parts.cpp."""
import argparse
import json
from math import gcd, isqrt, prod
from pathlib import Path


def factorization(value):
    factors = {}
    p = 2
    while p*p <= value:
        while value % p == 0:
            value //= p
            factors[p] = factors.get(p, 0) + 1
        p = 3 if p == 2 else p + 2
    if value > 1:
        factors[value] = 1
    return factors


def powerful_count(bound):
    ceiling = 1
    while (ceiling + 1)**3 <= bound:
        ceiling += 1
    squarefree = bytearray([1])*(ceiling+1)
    for k in range(2, isqrt(ceiling)+1):
        step = k*k
        squarefree[step::step] = bytes(ceiling//step)
    return sum(isqrt(bound//(m**3)) for m in range(1, ceiling+1) if squarefree[m])


def validate(first, other):
    bound = first["core_bound"]
    if not 1 <= bound == other["core_bound"] <= 10**16:
        raise ValueError("bounds disagree or are outside the supported range")
    count = powerful_count(bound)
    if count != first["cores_checked"] or count != other["cores_checked"]:
        raise ValueError("enumerations disagree with the exact powerful-part count")

    recovered = []
    for item in other["witnesses"]:
        core = item["core"]
        simple = item["simple_primes"]
        if not 1 <= core <= bound:
            raise ValueError("core outside recorded bound")
        factors = factorization(core)
        if any(e < 2 for e in factors.values()):
            raise ValueError("recorded core is not powerful")
        if len(set(simple)) != len(simple) or any(
            p < 2 or factorization(p) != {p: 1} or gcd(p,core) != 1 for p in simple
        ):
            raise ValueError("invalid squarefree tail")
        sigma = prod(1+p**e for p,e in factors.items())
        n = core*prod(simple)
        if sigma != item["sigma_core"] or sigma*prod(p+1 for p in simple) != 2*n:
            raise ValueError("unitary divisor sum identity failed")
        recovered.append([core,n])
    if sorted(recovered) != sorted(first["solutions"]) or len({n for _,n in recovered}) != len(recovered):
        raise ValueError("solution lists disagree or contain duplicates")
    return {"core_bound": bound, "cores_checked": count, "solutions": sorted(recovered)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("smallest_output", type=Path)
    parser.add_argument("cubic_output", type=Path)
    args = parser.parse_args()
    first = json.loads(args.smallest_output.read_text())
    other = json.loads(args.cubic_output.read_text())
    print(json.dumps(validate(first, other), indent=2))
