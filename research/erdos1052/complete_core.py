"""Find unitary perfect numbers by their powerful part.

Every positive integer has a unique factorization n = A*s where A contains
the complete prime powers of exponent at least two, and s is squarefree and
coprime to A. For each A this program recovers the only possible s from
sigma*(s)/s = 2*A/sigma*(A). All factorizations use integer trial division.
"""
from functools import lru_cache
from math import gcd, isqrt, prod
import argparse
import json


def primes_through(bound):
    flags = bytearray([1]) * (bound + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(bound) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((bound - p*p)//p + 1)
    return [p for p in range(2, bound + 1) if flags[p]]


def factor_table(limit):
    primes = primes_through(isqrt(limit) + 1)

    @lru_cache(maxsize=65536)
    def factors(n):
        if not 1 <= n <= limit:
            raise ValueError("integer outside the factorization table's range")
        result = []
        for p in primes:
            if p*p > n:
                break
            if n % p == 0:
                count = 0
                while n % p == 0:
                    n //= p
                    count += 1
                result.append((p, count))
        if n > 1:
            result.append((n, 1))
        return tuple(result)
    return factors


def decode(valuations, excluded, factors):
    """Recover distinct primes whose ratios (p+1)/p have these valuations."""
    work = {p: e for p, e in valuations.items() if e}
    answer = []
    while work:
        p = max(work)
        if p <= 3:
            break
        # No smaller prime ratio contains p. Its own column has p-valuation -1.
        if work.pop(p) != -1 or p in excluded:
            return None
        answer.append(p)
        for q, e in factors(p + 1):
            work[q] = work.get(q, 0) - e
            if work[q] == 0:
                del work[q]
    v2, v3 = work.get(2, 0), work.get(3, 0)
    for p, coefficient in ((2, v2 + 2*v3), (3, v2 + v3)):
        if coefficient == 1 and p not in excluded:
            answer.append(p)
        elif coefficient != 0:
            return None
    return sorted(answer)


def powerful_parts(bound, factors):
    # The decomposition a^2 b^3 with squarefree b is unique, prime by prime.
    b = 1
    while b**3 <= bound:
        fb = factors(b)
        if all(e == 1 for _, e in fb):
            cube = b**3
            for a in range(1, isqrt(bound // cube) + 1):
                powers = {p: 2*e for p, e in factors(a)}
                for p, _ in fb:
                    powers[p] = powers.get(p, 0) + 3
                yield cube*a*a, powers
        b += 1


def search(bound):
    # Every factorization request is at most bound+2. A shifted input p+1
    # may be bound+2 when p first arose in a factor of a core component.
    factors = factor_table(bound + 2)
    count = 0
    found = []
    for core, powers in powerful_parts(bound, factors):
        count += 1
        sigma = prod(1 + p**e for p, e in powers.items())
        if sigma > 2*core:
            continue
        vals = powers.copy()
        vals[2] = vals.get(2, 0) + 1
        for p, e in powers.items():
            for q, v in factors(1 + p**e):
                vals[q] = vals.get(q, 0) - v
        simple = decode(vals, powers, factors)
        if simple is None:
            continue
        squarefree = prod(simple)
        n = core * squarefree
        if gcd(core, squarefree) != 1 or sigma * prod(p + 1 for p in simple) != 2*n:
            raise ArithmeticError("completion failed the unitary divisor sum check")
        found.append((core, n))
    return {"core_bound": bound, "cores_checked": count, "solutions": sorted(found)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    args = parser.parse_args()
    if args.bound < 1:
        parser.error("the bound must be positive")
    print(json.dumps(search(args.bound)))
