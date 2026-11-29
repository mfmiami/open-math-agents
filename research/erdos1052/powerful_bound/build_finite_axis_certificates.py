"""Validate the finite certificate record and regenerate its two Lean data modules."""
from math import gcd, isqrt, prod
import json
from pathlib import Path

RECORD = Path("finite_axis_certificates.json")


def prime_name(p):
    return "prime"+str(p)


def nesting(terms):
    proof = "trivial"
    for term in reversed(terms):
        proof = f"⟨{term},{proof}⟩"
    return proof


def list_lit(items):
    return "["+",".join(str(v) for v in items)+"]"


def build(record):
    graph = {int(p):node for p,node in record["primes"].items()}
    axes = {int(z):info for z,info in record["axes"].items()}
    required = {p for info in axes.values() for _,tr in info["entries"] for p in tr}
    todo = list(required)
    while todo:
        p = todo.pop()
        if p in graph:
            for q,_ in graph[p][1]:
                if q not in required:
                    required.add(q)
                    todo.append(q)
    assert set(graph) <= required
    plines = ["import FinitePrimeCertificates","import PeelingTheory", "", "/-! Prime witnesses used in the finite exponent certificates. -/",
              "namespace FiniteAxisPrimes", "open FinitePrimeCertificates", ""]
    for p in sorted(required):
        if p not in graph:
            assert 2<=p<=20000 and all(p%d for d in range(2,isqrt(p)+1))
            plines.append(f"theorem {prime_name(p)} : Nat.Prime {p} := CoreRows.checkPrime_sound (by decide +kernel)")
            continue
        g,fs = graph[p]
        assert len({q for q,e in fs}) == len(fs)
        assert all(2<=q<p and e>0 for q,e in fs)
        assert prod(q**e for q,e in fs) == p-1
        assert pow(g,p-1,p)==1 and all(pow(g,(p-1)//q,p)!=1 for q,e in fs)
        vals = list_lit(f"({q},{e})" for q,e in fs)
        plines.extend([f"theorem {prime_name(p)} : Nat.Prime {p} :=",
            f"  certify {p} {g} {p.bit_length()} {vals}",
            f"    {nesting([prime_name(q) for q,e in fs])} (by decide +kernel)",""])
    plines.extend(["end FiniteAxisPrimes",f"#print axioms FiniteAxisPrimes.{prime_name(max(required))}"])
    Path("FiniteAxisPrimes.lean").write_text("\n".join(plines)+"\n")
    lines=["import AxisCollisionCertificates","import FiniteAxisPrimes","",
           "/-! Seed exponents with certified repeated-prime obstructions. -/","namespace FiniteAxisTable",
           "open AxisCollisionCertificates FiniteAxisPrimes",""]
    for z,info in axes.items():
        rows=[]
        for d,tr in info["entries"]:
            x = 1+z**d
            seen = set()
            for j,p in enumerate(tr):
                assert p in required and gcd(p,10)==1 and x%p==0
                if p in seen:
                    assert j==len(tr)-1
                    break
                seen.add(p)
                x=x//p*(1+p)
            else:raise AssertionError((z,d))
            r=f"r{z}_{d}";rows.append(r)
            lines.extend([f"private def {r} : Entry := ({d},{list_lit(tr)})",
                f"private theorem {r}_ok : Valid {z} {r} :=",
                f"  entry {z} {d} _ (by decide) {nesting([prime_name(p) for p in tr])} (by decide +kernel)",""])
        name={2:"two",5:"five"}[z]
        survivors=list_lit(info["survivors"])
        lines.extend([f"def {name} : List Entry := {list_lit(rows)}",
                      f"theorem {name}_ok : AllValid {z} {name} := {nesting([r+'_ok' for r in rows])}",
                      f"def {name}Survivors : List ℕ := {survivors}",
                      f"theorem {name}_scan : (List.range {info['limit']+1}).all (fun e ↦",
                      f"    !passesAll CoupledTable.{name} {name} e || {name}Survivors.contains e)=true := by decide +kernel",""])
    lines.extend(["end FiniteAxisTable","#print axioms FiniteAxisTable.two_ok","#print axioms FiniteAxisTable.five_ok",
                  "#print axioms FiniteAxisTable.two_scan","#print axioms FiniteAxisTable.five_scan"])
    Path("FiniteAxisTable.lean").write_text("\n".join(lines)+"\n")
    return len(required),len(graph)


if __name__=="__main__":
    required, certificates = build(json.loads(RECORD.read_text()))
    print(f"Validated {required} prime vertices, including {certificates} Lucas certificates.")
