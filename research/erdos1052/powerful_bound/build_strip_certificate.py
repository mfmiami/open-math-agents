"""Build the Lean case tree for the five-exponent strip using integer arithmetic."""
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
MIN_POWER = 5**5
EXPONENTS = (0, 1, 2, 6, 10, 18, 22)


def least_factor(n):
    for p in range(2, isqrt(n) + 1):
        if n % p == 0:
            return p
    return n


def certificate():
    proofs = []
    counts = {}
    largest = 0

    @lru_cache(None)
    def visit(u, v, used):
        nonlocal largest
        code = []
        bound_used = False

        def take(p):
            g = gcd(u * (p + 1), v * p)
            child = visit(u * (p + 1) // g, v * p // g, used * p)
            return (f"exact node{child} yb (st.take mem (g:={g}) "
                    "(by decide) (by decide +kernel) (by decide +kernel))")

        if u >= v:
            code.append("  exact st.high (by decide) (by decide +kernel)")
        elif v % 2:
            code.append("  exact st.impossible_parity (by decide +kernel)")
        else:
            odd = u
            while odd % 5 == 0:
                odd //= 5
            if odd > 1:
                p = least_factor(odd)
                code.append(f"  have mem := st.demand (p:={p}) (CoreRows.checkPrime_sound (by decide +kernel)) "
                            "(by decide +kernel) (by decide +kernel) (by decide)")
                if used % p == 0:
                    code.append("  exact st.fresh _ mem (by decide +kernel)")
                else:
                    bound_used = True
                    code.append("  " + take(p))
            else:
                bound_used = True
                k = (v & -v).bit_length() - 2

                def deficient(m):
                    return u*(MIN_POWER+1)*(m+1)**k < v*MIN_POWER*m**k

                if u*(MIN_POWER+1) >= v*MIN_POWER:
                    raise ValueError("A larger minimum five-power or a separate case is needed.")
                lo, hi = 2, 3
                while not deficient(hi):
                    lo, hi = hi, hi*2
                while hi - lo > 1:
                    mid = (hi + lo)//2
                    if deficient(mid):
                        hi = mid
                    else:
                        lo = mid
                largest = max(largest, hi)
                choices = [p for p in range(3, hi, 2)
                           if p != 5 and used % p and least_factor(p) == p]
                code.append(f"  obtain ⟨p,mem,lt⟩ := st.small_prime (k:={k}) (m:={hi}) yb "
                            "(by decide +kernel) (by decide +kernel)")
                code.append(f"  have cases := st.option mem lt {str(choices).replace(' ', '')} (by decide +kernel)")
                if not choices:
                    code.append("  exact List.not_mem_nil cases")
                elif len(choices) == 1:
                    code += ["  obtain rfl := List.mem_singleton.mp cases", "  " + take(choices[0])]
                else:
                    code += ["  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases",
                             "  rcases cases with " + "|".join("rfl" for _ in choices)]
                    code += ["  · " + take(p) for p in choices]

        idx = len(proofs)
        bound = "yb" if bound_used else "_yb"
        header = (f"private theorem node{idx} {{b : ℕ}} {{S : Finset ℕ}} ({bound} : 3125≤5^b) "
                  f"(st : State b {u} {v} {used} S) : False := by")
        proofs.append("\n".join([header, *code]))
        return idx

    roots = []
    for a in EXPONENTS:
        u = (1 << a) + 1 if a else 1
        v = 2 << a
        before = len(proofs)
        idx = visit(u, v, 1)
        counts[a] = len(proofs) - before
        roots.append(f"theorem root{a} {{b : ℕ}} {{S : Finset ℕ}} (yb : 3125≤5^b) "
                     f"(st : State b {u} {v} 1 S) : False := node{idx} yb st")

    header = """import StripBalance

/-! Finite arithmetic exclusions valid for every five-power at least 3,125. -/
namespace StripCertificates
open StripBalance
set_option maxRecDepth 8192
"""
    audit = [f"#print axioms StripCertificates.root{a}" for a in EXPONENTS]
    text = "\n\n".join([header, *proofs, *roots, "end StripCertificates", "\n".join(audit)])
    (ROOT / "StripCertificates.lean").write_text(text + "\n")
    print(f"{len(proofs)} distinct states. Largest strict prime bound {largest}.")
    print("New states by starting exponent:", counts)


if __name__ == "__main__":
    certificate()
