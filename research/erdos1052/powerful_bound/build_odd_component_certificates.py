"""Generate independently checkable Lean decision trees for one distinguished odd prime."""
from functools import lru_cache
from math import gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parent
BATCHES = ((1, 10), (11, 16), (17, 25), (26, 32), (33, 40))


@lru_cache(None)
def least_factor(n):
    if n % 2 == 0:
        return 2
    for p in range(3, isqrt(n) + 1, 2):
        if n % p == 0:
            return p
    return n


def reduced(u, v, p):
    g = gcd(u * (p + 1), v * p)
    return u * (p + 1) // g, v * p // g


def primes_below(m):
    return [p for p in range(3, m, 2) if least_factor(p) == p]


def restrictions(a, factor=least_factor):
    u, v, used = (1 << a) + 1, 2 << a, 1
    legs = []
    while u < v and v % 2 == 0:
        assert u > 1, (a, "No forced prime")
        p = factor(u)
        legs.append(p)
        if used % p == 0:
            return legs, "clash"
        u, v = reduced(u, v, p)
        used *= p
    return legs, "high" if u >= v else "parity"


def tree(r, Y, u, v, used, chunks, lower, factor=least_factor):
    if u >= v:
        return ".high", 1, 1
    if v % 2:
        return ".parity", 1, 1
    outside = u
    while outside % r == 0:
        outside //= r
    if outside > 1:
        p = factor(outside)
        if used % p == 0 or p < lower:
            return f"(.clash {p})", 1, 1
        sub, depth, size = tree(r, Y, *reduced(u, v, p), used*p, chunks, lower, factor)
        return f"(.force {p} {sub})", depth+1, size+1

    k = (v & -v).bit_length() - 2
    if u*(Y+1) >= v*Y:
        raise ValueError("Minimum distinguished component is too small")

    def deficient(m):
        return u*(Y+1)*(m+1)**k < v*Y*m**k

    lo, hi = 2, 3
    while not deficient(hi):
        lo, hi = hi, 2*hi
        if hi > 50000:
            raise ValueError("A wider search would be needed")
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if deficient(mid):
            hi = mid
        else:
            lo = mid

    choices = []
    depth, size = 0, 1
    for p in primes_below(hi):
        if p == r or used % p == 0 or p < lower:
            continue
        child, depth_p, size_p = tree(r, Y, *reduced(u, v, p), used*p, chunks, p+1, factor)
        choices.append(f"({p},{child})")
        depth = max(depth, depth_p)
        size += size_p
    if len(choices) <= 4:
        return f"(.branch {k} {hi} [{','.join(choices)}])", depth+1, size
    name = f"branch{len(chunks)}"
    groups = [",".join(choices[i:i+4]) for i in range(0, len(choices), 4)]
    chunks.append(f"private def {name} : Tree := .branch {k} {hi} [\n  " + ",\n  ".join(groups) + "]")
    return name, depth+1, size


def batch(lo, hi, factor=least_factor, prime_module=None):
    name = f"OddComponent{lo:02d}To{hi:02d}"
    doc = f"Decision trees and coverage for binary exponents {lo} to {hi}."
    parts = [f"import PrimePowerDecision\n\n/-! {doc} -/\nnamespace {name}\nopen PrimePowerBalance PrimePowerDecision\nset_option maxRecDepth 32768\nset_option maxHeartbeats 12000000"]
    if prime_module:
        parts[0] = f"import {prime_module}\n" + parts[0]
    check = f"checkWith {prime_module}.test" if prime_module else "check"
    sound = f"soundWith {prime_module}.valid" if prime_module else "sound"
    chunks = []
    count, nodes = 0, 0
    for a in range(lo, hi+1):
        u, v = (1 << a) + 1, 2 << a
        path, why = restrictions(a, factor)
        choices = sorted(set(path))
        ps = str(choices).replace(" ", "")
        header = (f"private theorem restrict{a} {{r b : ℕ}} {{S : Finset ℕ}} (pr : Nat.Prime r) "
                  f"(st : State r b {u} {v} 1 S) : r∈({ps} : List ℕ) := by")
        steps = [header, "  by_contra outside", f"  have avoid {{p : ℕ}} (mem : p∈({ps} : List ℕ)) (pp : Nat.Prime p) : ¬p∣r :=\n    fun dv ↦ outside ((Nat.prime_dvd_prime_iff_eq pp pr).mp dv ▸ mem)"]
        uu, vv = u, v
        st = "st"
        for i, p in enumerate(path):
            witness = f"{prime_module}.prime{p}" if prime_module and p > 20000 else "CoreRows.checkPrime_sound (by decide +kernel)"
            steps.append(f"  have hp{i} : Nat.Prime {p} := {witness}")
            steps.append(f"  have mem{i} := {st}.demand hp{i} (by decide +kernel) (by decide +kernel) (avoid (by decide) hp{i})")
            if i == len(path)-1 and why == "clash":
                steps.append(f"  exact {st}.fresh _ mem{i} (by decide +kernel)")
            else:
                nu, nv = reduced(uu, vv, p)
                g = gcd(uu*(p+1), vv*p)
                steps.append(f"  have st{i} := {st}.take (U:={nu}) (V:={nv}) (g:={g}) mem{i} (by decide) (by decide +kernel) (by decide +kernel)")
                uu, vv, st = nu, nv, f"st{i}"
        if why == "high":
            steps.append(f"  exact {st}.high (by decide) (by decide +kernel)")
        elif why == "parity":
            steps.append(f"  exact {st}.impossible_parity (by decide +kernel)")
        parts.append("\n".join(steps))

        bound = [f"theorem bound{a} {{r b : ℕ}} {{S : Finset ℕ}} (pr : Nat.Prime r) (big : 2≤b) "
                 f"(st : State r b {u} {v} 1 S) : 2^{a}*r^b≤200000000 := by",
                 f"  have cases := restrict{a} pr st",
                 "  simp only [List.mem_cons,List.not_mem_nil,or_false] at cases",
                 "  rcases cases with " + "|".join("rfl" for _ in choices)]
        for r in choices:
            for threshold in range(2, 10):
                start = len(chunks)
                try:
                    data, depth, size = tree(r, r**threshold, u, v, 1, chunks, 0, factor)
                    break
                except ValueError:
                    del chunks[start:]
            else:
                raise ValueError((a, r))
            parts.extend(chunks[start:])
            count += 1
            nodes += size
            rule = f"rule{a}_{r}"
            parts.append(f"private def {rule} : Tree := {data}\nprivate theorem {rule}_ok : "
                         f"{check} {depth} {r} {r**threshold} {u} {v} 1 0 {rule}=true := by decide +kernel")
            if threshold == 2:
                bound.append(f"  · exact ({sound} st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < {r}) big) {rule}_ok).elim")
            else:
                assert (1 << a)*r**(threshold-1) <= 200000000
                bound += [f"  · by_cases enough : {threshold}≤b",
                          f"    · exact ({sound} st (fun _ _ ↦ Nat.zero_le _) (Nat.pow_le_pow_right (by decide : 0 < {r}) enough) {rule}_ok).elim",
                          f"    · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < {r}) (by omega : b≤{threshold-1}))).trans (by decide +kernel)"]
        parts.append("\n".join(bound))
    parts += [f"end {name}", "\n".join(f"#print axioms {name}.bound{a}" for a in range(lo, hi+1))]
    (ROOT / (name+".lean")).write_text("\n\n".join(parts)+"\n")
    print(name, count, "trees,", nodes, "nodes")


if __name__ == "__main__":
    for lo, hi in BATCHES:
        batch(lo, hi)
