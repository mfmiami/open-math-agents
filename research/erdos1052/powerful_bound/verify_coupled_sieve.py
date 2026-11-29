"""Replay the published tables and recompute both exponent-region weights independently."""
import ast
import re
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path


@lru_cache(maxsize=None)
def prime(p):
    return p >= 2 and all(p % k for k in range(2, isqrt(p)+1))


def replay(value, path):
    used = set()
    for i,p in enumerate(path):
        assert prime(p) and 10 % p and value % p == 0
        if p in used:
            assert i == len(path)-1
            return
        used.add(p)
        value = value//p*(p+1)
    raise AssertionError("collision trace has no repeated prime")


def read_rows(text):
    result = {z: [[] for _ in range(8)] for z in (2,5)}
    for z,level,data in re.findall(r"private def row([25])_(\d+)_\d+ : Row := (\[.*\])", text):
        row = result[int(z)][int(level)]
        for q,path in ast.literal_eval(data):
            assert q == 1 or prime(q) and q%2 == 1
            replay(1+int(z)**(2**int(level)*q), path)
            row.append(q)
    return result


def run():
    old = read_rows(Path("SieveTable.lean").read_text())
    text = Path("CoupledTable.lean").read_text()
    new = read_rows(text)
    rows = {z:[a+b for a,b in zip(old[z],new[z])] for z in (2,5)}
    cross = {2:[],64:[]}
    for f,data in re.findall(r"private def cross(2|64)_\d+ : Row := (\[.*\])",text):
        f = int(f)
        for q,path in ast.literal_eval(data):
            assert prime(q) and q%2 and q not in rows[2][1]
            replay((1+2**(2*q))*(1+5**f),path)
            cross[f].append(q)
    P = int(re.search(r"def period : ℕ := (\d+)", text).group(1))
    def weight(row,level):
        assert len(row) == len(set(row))
        m = prod(row)
        assert P % (2**(level+1)*m) == 0
        return P//(2**(level+1)*m)*prod(q-1 for q in row)
    weights = {z:[weight(row,i) for i,row in enumerate(rs)] for z,rs in rows.items()}
    actual = {"aBase":sum(weights[2][1:])+P//256}
    for f,tag in ((2,"Two"),(64,"SixtyFour")):
        actual["a"+tag] = actual["aBase"]-weights[2][1]+weight(rows[2][1]+cross[f],1)
        actual["b"+tag] = weights[5][f.bit_length()-1]
    actual["bOther"] = sum(weights[5][1:])+P//256-actual["bTwo"]-actual["bSixtyFour"]
    lean = {k:int(v) for k,v in re.findall(r"theorem (\w+)_count : mass \w+ period=(\d+)",text)}
    assert actual == lean
    num = actual["aBase"]*actual["bOther"] + sum(actual["a"+t]*actual["b"+t] for t in ("Two","SixtyFour"))
    assert Fraction(num,P**2) < Fraction(930329058,10**11)
    # Compare the three rectangles with an exhaustive evaluation of every even pair
    # in several short windows, including windows that cross many band boundaries.
    def survives(row,odd):
        return 1 not in row and gcd(odd,prod(row)) == 1
    def allowed(z,e):
        for row in rows[z]:
            if e%2:
                return survives(row,e)
            e //= 2
        return True
    for X,Y,W,H in ((0,0,200,200),(990,255,90,161),(8097,3998,65,85)):
        a = [i for i in range(X,X+W) if i%2 == 0 and allowed(2,i)]
        b = [j for j in range(Y,Y+H) if j%2 == 0 and allowed(5,j)]
        brute = sum(not any(i%(4*q)==2*q and j%(2*f)==f for f,qs in cross.items() for q in qs)
                    for i in a for j in b)
        grouped = 0
        for f in (0,2,64):
            n_b = sum((2 if j%4==2 else 64 if j%128==64 else 0)==f for j in b)
            n_a = sum(f==0 or i%4!=2 or survives(cross[f],i//2) for i in a)
            grouped += n_a*n_b
        assert brute == grouped
    with localcontext() as context:
        context.prec = 45
        print("Survivor coefficient",Decimal(num)/Decimal(P**2))
        print("Excluded percentage",100*(1-Decimal(num)/Decimal(P**2)))
    print("Checked",sum(len(r) for rs in old.values() for r in rs),"earlier rules,",
          sum(len(r) for rs in new.values() for r in rs),"additional single-axis rules and",
          sum(map(len,cross.values())),"joint rules.")


if __name__ == "__main__":
    run()
