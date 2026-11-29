"""Enumerate unitary perfect numbers with all prime factors at most a given bound.

Run "python3 support_enumeration.py 8192" using Python 3.10 or later.
SmallPrimeClassification.lean proves the primitive-divisor bound used below
and independently classifies all solutions through the prime 313.
"""
from collections import deque
import argparse
import json
import math


def primes_through(bound):
    sieve = bytearray([1]) * (bound + 1)
    sieve[:2] = bytes(2)
    for p in range(2, math.isqrt(bound) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes((bound - p * p) // p + 1)
    return [p for p in range(2, bound + 1) if sieve[p]]


def prime_factors(n):
    factors = []
    divisor = 2
    while divisor * divisor <= n:
        if n % divisor == 0:
            factors.append(divisor)
            while n % divisor == 0:
                n //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if n > 1:
        factors.append(n)
    return factors


def half_order(p, q, factors):
    """Return half the multiplicative order when the order exists and is even."""
    residue = p % q
    if not residue:
        return 0
    order = q - 1
    for factor in factors:
        while order % factor == 0 and pow(residue, order // factor, q) == 1:
            order //= factor
    return order // 2 if order % 2 == 0 else 0


def local_states(p, primes, factors_of_q_minus_one):
    groups = {}
    for i in range(1, len(primes)):
        q = primes[i]
        d = half_order(p, q, factors_of_q_minus_one[i])
        if not d:
            continue
        # The order already guarantees divisibility by q. Test higher powers directly.
        multiplicity = 1
        modulus = q * q
        while pow(p, d, modulus) == modulus - 1:
            multiplicity += 1
            modulus *= q
        groups.setdefault(d, []).append((i, q, multiplicity))

    # Every nonexceptional exponent e >= 2 occurs as one of these half-orders.
    exponents = set(groups) | {1}
    if p == 2:
        exponents.add(3)
    maximum = max(exponents)
    terms = {e: {} for e in exponents}
    if p != 2:
        twos = ((p + 1) & -(p + 1)).bit_length() - 1
        for e in exponents:
            terms[e][0] = twos if e % 2 else 1

    for d, factors in groups.items():
        for e in range(d, maximum + 1, 2 * d):
            if e not in terms:
                continue
            # For odd q and odd k, v_q((p^d)^k + 1) = v_q(p^d + 1) + v_q(k).
            for i, q, base in factors:
                k = e // d
                value = base
                while k % q == 0:
                    k //= q
                    value += 1
                terms[e][i] = value

    options = [(0, {})]
    for e in sorted(exponents):
        smooth_part = math.prod(primes[i] ** v for i, v in terms[e].items())
        if smooth_part.bit_length() <= e * (p.bit_length() - 1):
            continue
        if smooth_part == p**e + 1:
            options.append((e, terms[e]))
    return options


def shifted_union(bits, shifts):
    result = 0
    for shift in shifts:
        result |= bits << shift
    return result


class Search:
    def __init__(self, bound, progress=None):
        self.primes = primes_through(bound)
        factors = [prime_factors(q - 1) for q in self.primes]
        self.exponents = []
        self.constraints = [[] for _ in self.primes]
        for source, p in enumerate(self.primes):
            states = local_states(p, self.primes, factors)
            self.exponents.append([exponent for exponent, _ in states])
            for exponent, valuations in states:
                if exponent:
                    valuations[source] = -exponent
            # Each variable contributes v_q(p^e+1) - v_q(p^e) to the q constraint.
            for target in {index for _, terms in states for index in terms}:
                by_value = {}
                for choice, (_, valuations) in enumerate(states):
                    value = valuations.get(target, 0)
                    by_value[value] = by_value.get(value, 0) | (1 << choice)
                self.constraints[target].append((source, sorted(by_value.items())))

            if progress is not None:
                progress(source + 1, len(self.primes))
        self.domains = [(1 << len(row)) - 1 for row in self.exponents]
        self.touched = [[] for _ in self.primes]
        for target, entries in enumerate(self.constraints):
            for source, _ in entries:
                self.touched[source].append(target)

    def propagate(self, domains, changed_source=None):
        # A child differs from its already consistent parent at one source.
        # Revisit a constraint each time a domain used in it gets smaller.
        affected = range(len(self.constraints)) if changed_source is None else self.touched[changed_source]
        queue = deque(affected)
        queued = set(queue)
        while queue:
            target = queue.popleft()
            queued.remove(target)
            entries = self.constraints[target]
            demand = int(target == 0)  # The prime 2 has valuation 1 in sigma*(n)/n.
            variables = []
            for source, table in entries:
                active = [(v, mask & domains[source]) for v, mask in table if mask & domains[source]]
                low = active[0][0]
                demand -= low
                if len(active) > 1:
                    variables.append((source, [(v - low, mask) for v, mask in active]))
            if demand < 0 or demand > sum(opts[-1][0] for _, opts in variables):
                return False

            # Bit k is set precisely when the prefix can contribute k.
            prefixes = [1]
            for _, opts in variables:
                prefixes.append(shifted_union(prefixes[-1], (v for v, _ in opts)))
            if not (prefixes[-1] >> demand) & 1:
                return False

            # For the suffix, bit k denotes max_suffix - k. A bitwise
            # intersection tests whether any prefix and suffix complete v.
            reverse_suffix = 1
            max_suffix = 0
            for i in range(len(variables) - 1, -1, -1):
                source, opts = variables[i]
                allowed = 0
                for v, mask in opts:
                    shift = demand - v - max_suffix
                    if shift >= 0:
                        supported = (prefixes[i] >> shift) & reverse_suffix
                    else:
                        supported = prefixes[i] & (reverse_suffix >> -shift)
                    if supported:
                        allowed |= mask
                if not allowed:
                    return False
                if allowed != domains[source]:
                    domains[source] = allowed
                    for affected in self.touched[source]:
                        if affected not in queued:
                            queued.add(affected)
                            queue.append(affected)
                maximum = opts[-1][0]
                reverse_suffix = shifted_union(reverse_suffix, (maximum - v for v, _ in opts))
                max_suffix += maximum
        return True

    def step(self, stack):
        """Advance one disjoint branch of the search and return any solution."""
        entry = stack.pop()
        if isinstance(entry, dict):
            domains = entry["domains"]
            changed_source = entry["source"]
        else:
            domains = entry
            changed_source = None
        if not self.propagate(domains, changed_source):
            return None
        open_variables = [i for i, mask in enumerate(domains) if mask.bit_count() > 1]
        if not open_variables:
            powers = [
                p ** exponents[mask.bit_length() - 1]
                for p, exponents, mask in zip(self.primes, self.exponents, domains)
            ]
            n = math.prod(powers)
            if math.prod(v + 1 for v in powers if v != 1) != 2 * n:
                raise ArithmeticError("leaf failed the unitary divisor sum identity")
            return n
        index = min(open_variables, key=lambda i: (domains[i].bit_count(), -i))
        options = domains[index]
        while options:
            choice = options & -options
            child = domains.copy()
            child[index] = choice
            stack.append({"domains": child, "source": index})
            options ^= choice
        return None

    def solutions(self):
        if self.primes:
            stack = [self.domains.copy()]
            while stack:
                result = self.step(stack)
                if result is not None:
                    yield result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bound", type=int)
    args = parser.parse_args()
    if args.bound < 0:
        parser.error("the prime bound must be nonnegative")
    print(json.dumps({"bound": args.bound, "solutions": sorted(Search(args.bound).solutions())}))
