"""Cross-check a powerful-part search independently with exact fractions.

Generate products of distinct prime powers recursively. At each powerful part
attempt to recover the squarefree factor by peeling the largest prime of the
reduced denominator. Only the prime sieve is shared with complete_core.py.
"""
from fractions import Fraction
from itertools import product
from math import gcd, isqrt
import argparse
import json

from complete_core import primes_through


def verify(bound):
    primes = primes_through(2 * isqrt(bound) + 100)

    def largest_factor(n):
        last = 1
        for p in primes:
            if p * p > n:
                break
            if n % p == 0:
                last = p
                while n % p == 0:
                    n //= p
        if n > primes[-1]**2:
            raise ArithmeticError("insufficient trial-division table")
        return max(last, n)

    def visit(start, core, sigma):
        yield core, sigma
        for index in range(start, len(primes)):
            p = primes[index]
            power = p * p
            if core * power > bound:
                break
            while core * power <= bound:
                yield from visit(index + 1, core * power, sigma * (power + 1))
                power *= p

    count = 0
    answers = []
    for core, sigma in visit(0, 1, 1):
        count += 1
        ratio = Fraction(2 * core, sigma)
        if ratio < 1 or gcd(ratio.denominator, core) > 1:
            continue
        previous = None
        squarefree = 1
        while True:
            p = largest_factor(ratio.denominator)
            if p < 5:
                for a, b in product(range(2), repeat=2):
                    tail = 2**a * 3**b
                    if gcd(tail, core) == 1 and ratio == Fraction(3**a * 4**b, tail):
                        answers.append((core, core * squarefree * tail))
                break
            if (previous is not None and p >= previous) or core % p == 0:
                break
            squarefree *= p
            ratio *= Fraction(p, p + 1)
            previous = p
    return {"core_bound": bound, "cores_checked": count, "solutions": sorted(answers)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    args = parser.parse_args()
    if args.bound < 1:
        parser.error("the bound must be positive")
    print(json.dumps(verify(args.bound)))
