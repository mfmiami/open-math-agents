"""Generate Lean certificates and exact counts for the two-and-five exponent sieve."""
from fractions import Fraction
from functools import lru_cache
from heapq import heapify, heappop, heappush
from math import gcd, isqrt, prod
from pathlib import Path
import json

PRIME_LIMIT = 1_000_000
MAX_DEGREE = 4096
MAX_TRIGGER = 509
LEVELS = 8


def primes_through(bound):
    flags = bytearray([1]) * (bound + 1)
    flags[:2] = bytes(2)
    for q in range(2, isqrt(bound) + 1):
        if flags[q]:
            flags[q*q::q] = bytes((bound - q*q)//q + 1)
    return [q for q, flag in enumerate(flags) if flag]


PRIMES = primes_through(PRIME_LIMIT)


@lru_cache(maxsize=None)
def prime_divisors(number):
    result = []
    for q in PRIMES:
        if q*q > number:
            break
        if number % q == 0:
            result.append(q)
            while number % q == 0:
                number //= q
    if number > 1:
        result.append(number)
    return tuple(result)


def seeds(base):
    divisors = [[] for _ in range(MAX_DEGREE + 1)]
    for p in PRIMES:
        if p in (2, 5):
            continue
        order = p - 1
        for q in prime_divisors(p - 1):
            while order % q == 0 and pow(base, order//q, p) == 1:
                order //= q
        if order % 2 == 0:
            for degree in range(order//2, MAX_DEGREE+1, order):
                divisors[degree].append(p)
    return divisors


def replays(value, trace):
    used = set()
    for p in trace:
        if value % p:
            return False
        if p in used:
            return True
        value = value//p * (p+1)
        used.add(p)
    return False


def collision_trace(initial, starting_primes):
    value = initial
    queue = list(starting_primes)
    heapify(queue)
    used = set()
    trace = []
    while queue:
        p = heappop(queue)
        if value % p:
            continue
        trace.append(p)
        if p in used:
            break
        value = value//p * (p+1)
        used.add(p)
        if value % p == 0:
            heappush(queue, p)
        for child in prime_divisors(p+1):
            if child not in (2, 5):
                heappush(queue, child)
    else:
        return None
    for index in reversed(range(len(trace))):
        shorter = trace[:index] + trace[index+1:]
        if replays(initial, shorter):
            trace = shorter
    assert replays(initial, trace)
    return trace


def certificate(base, degree, starting_primes):
    return collision_trace(1 + base**degree, starting_primes)


def profile(base):
    initial = seeds(base)
    rows = []
    for level in range(LEVELS):
        scale = 2**level
        row = []
        for q in [1] + [p for p in PRIMES if 2 < p <= MAX_TRIGGER]:
            degree = scale*q
            if degree > MAX_DEGREE:
                break
            trace = certificate(base, degree, initial[degree])
            if trace is not None:
                row.append((q, trace))
                if q == 1:
                    break
        rows.append(row)
    return rows


def row_fraction(row):
    if any(q == 1 for q, _ in row):
        return Fraction(0)
    return prod((Fraction(q-1, q) for q, _ in row), start=Fraction(1))


def lean_table(profiles):
    lines = ['''import SieveCounts

/-! Prime collision certificates for exact 2-adic valuations of exponents.
Rebuild this module with build_sieve.py. Checks use the Lean kernel. -/

namespace SieveTable
open SieveProfiles

private theorem joinRow {z s : ℕ} {r t : Row}
    (left : testRow z s r=true) (right : testRow z s t=true) : testRow z s (r++t)=true := by
  unfold testRow at *
  rw [List.all_append,left,right]; rfl

private theorem joinChecks {z s : ℕ} {r : Row} {rs : List Row}
    (first : testRow z s r=true) (rest : certified z (2*s) rs=true) :
    certified z s (r::rs)=true := by simp [certified,first,rest]
''']
    for base, rows in profiles.items():
        row_names = []
        for level, row in enumerate(rows):
            name = f'row{base}_{level}'
            row_names.append(name)
            groups = [row[i:i+4] for i in range(0, len(row), 4)] or [[]]
            names = []
            for j, entries in enumerate(groups):
                part = f'{name}_{j}'
                names.append(part)
                data = ','.join(f'({q},{str(trace).replace(" ", "")})' for q, trace in entries)
                lines.append(f'private def {part} : Row := [{data}]')
                lines.append(f'private theorem {part}_ok : testRow {base} {2**level} {part}=true := by decide +kernel')
            combined = names[-1]
            proof = combined + '_ok'
            for part in reversed(names[:-1]):
                combined = f'{part}++({combined})'
                proof = f'joinRow {part}_ok ({proof})'
            lines.append(f'private def {name} : Row := {combined}')
            lines.append(f'private theorem {name}_ok : testRow {base} {2**level} {name}=true := {proof}\n')
        name = 'two' if base == 2 else 'five'
        lines.append(f'def {name} : List Row := [{",".join(row_names)}]')
        proof = 'rfl'
        for row_name in reversed(row_names):
            proof = f'joinChecks {row_name}_ok ({proof})'
        lines.append(f'theorem {name}_ok : certified {base} 1 {name}=true := {proof}\n')
    period = 2**LEVELS * prod({q for rows in profiles.values() for row in rows for q, _ in row if q != 1})
    lines.append(f'def period : ℕ := {period}')
    counts = {}
    for base, rows in profiles.items():
        name = 'two' if base == 2 else 'five'
        odd = row_fraction(rows[0]) * period/2
        total = sum(row_fraction(row)*period/2**(i+1) for i, row in enumerate(rows)) + period//2**LEVELS
        assert odd.denominator == total.denominator == 1
        assert int(odd) % 2 == 0
        counts[name] = {'survive':int(total), 'odd':int(odd), 'rules':sum(map(len, rows))}
        lines += [f'theorem {name}_aligned : aligned {name} period=true := by decide +kernel',
                  f'theorem {name}_count : quota {name} period={int(total)} := by decide +kernel',
                  f'theorem {name}_odd : oddQuota ({name}.head!) period={int(odd)} := by decide +kernel']
    lines += ['end SieveTable', '#print axioms SieveTable.two_ok', '#print axioms SieveTable.five_ok']
    return '\n'.join(lines)+'\n', period, counts


if __name__ == '__main__':
    source, period, counts = lean_table({z:profile(z) for z in (2,5)})
    Path('SieveTable.lean').write_text(source)
    a,b = counts['two'],counts['five']
    survivors=(a['survive']-a['odd']//2)*(b['survive']-b['odd']//2) - (a['odd']//2)*(b['odd']//2)
    record={'period':period,'profiles':counts,'joint_survivors':survivors,'joint_total':period**2}
    Path('sieve_counts.json').write_text(json.dumps(record,indent=2)+'\n')
    print('Rules',a['rules']+b['rules'],'excluded fraction',float(1-Fraction(survivors,period**2)))
