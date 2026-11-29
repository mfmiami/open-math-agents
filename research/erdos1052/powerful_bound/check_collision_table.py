"""Check the published Lean rows by independent trial division and exact counting."""
import ast
import json
import math
import re
from fractions import Fraction
from pathlib import Path

records = {base: [[] for _ in range(8)] for base in (2, 5)}
pattern = r"^private def row([25])_(\d+)_(\d+) : Row := (\[.*\])$"
for base, level, chunk, literal in re.findall(pattern, Path("SieveTable.lean").read_text(), re.MULTILINE):
    records[int(base)][int(level)].extend(ast.literal_eval(literal))

def prime(n):
    return n >= 2 and all(n%d for d in range(2, math.isqrt(n)+1))

def clears(base, exponent):
    for level,row in enumerate(records[base]):
        if exponent % (2**(level+1)) != 2**level:
            continue
        return all(exponent % (q*2**level) for q,_ in row)
    return True

data = json.loads(Path("sieve_counts.json").read_text())
even_odd = {}
for base, name in ((2, "two"), (5, "five")):
    rows = records[base]
    assert sum(map(len, rows)) == data["profiles"][name]["rules"]
    for level, row in enumerate(rows):
        seen = set()
        for trigger, trace in row:
            assert trigger not in seen
            assert trigger == 1 or (trigger % 2 and prime(trigger))
            seen.add(trigger)
            required = 1 + base**(2**level*trigger)
            spent = set()
            for idx,p in enumerate(trace):
                assert prime(p) and p not in (2,5)
                assert required % p == 0
                if idx+1 == len(trace):
                    assert p in spent
                else:
                    assert p not in spent
                    spent.add(p)
                    required = required//p*(p+1)
    length = data["period"]
    even = length//256
    odd = 0
    for t, row in enumerate(rows):
        triggers = [q for q,_ in row]
        if 1 in triggers:
            continue
        cycle = math.prod(triggers)
        segment, rem = divmod(length, cycle*2**(t+1))
        assert rem == 0
        live = segment*math.prod(q-1 for q in triggers)
        if t:
            even += live
        else:
            odd = live
    assert even+odd == data["profiles"][name]["survive"]
    assert odd == data["profiles"][name]["odd"] and odd%2 == 0
    even_odd[base] = even,odd//2
    for e in range(4096):
        assert clears(base,e) == clears(base,e+length)
    for known_e in ((0,2,6,18) if base==2 else (0,4)):
        assert clears(base,known_e)
(e2,o2),(e5,o5) = even_odd.values()
assert e2*e5 + e2*o5 + o2*e5 == data["joint_survivors"]
assert data["joint_total"] == data["period"]**2
print("282 traces validated, 8192 period-shift tests, exact pair cardinality agrees.")
print("Exact fraction excluded", 1-Fraction(data["joint_survivors"],data["joint_total"]))
