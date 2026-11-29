"""Build Lean certificates counting unions of odd-multiple progressions by prime splits."""
import json
from fractions import Fraction
from functools import lru_cache
from math import lcm
from pathlib import Path

from repeated_trace_density import fractions

ROOT = Path(__file__).resolve().parent


def canonical(rows):
    rows = sorted({(d, e) for d, e in rows if d and (not e or d % e)})

    def covers(s, r):
        return r[0] % s[0] == 0 and (not s[1] or (r[1] and s[1] % r[1] == 0))

    return tuple(r for r in rows if not any(s != r and covers(s, r) for s in rows))


def least_prime(n):
    return next(i for i in range(2, n + 1) if n % i == 0)


def row_list(rows):
    return "[" + ",".join(f"({d},{e})" for d, e in rows) + "]"


def certificate(entries, k):
    lines = ["import DivisorClassCounts", "", f"/-! Exact block count for the {k}-square threshold. -/",
             f"namespace CatalogBlocks{k}", "open DivisorClassCounts",
             "set_option maxHeartbeats 2000000", "set_option maxRecDepth 32768", ""]
    split_count = 0

    @lru_cache(None)
    def prove(rows):
        nonlocal split_count
        if not rows:
            return "[]", "DivisorClassCounts.none", 1, 0
        if rows == ((1, 0),):
            return "[(1,0)]", "DivisorClassCounts.all", 1, 1
        p = 2 if any(e for _, e in rows) else least_prime(rows[0][0])

        def off(d):
            return d if d % p else 0

        def on(d):
            return d if d % p else d // p

        off_rows = canonical((off(d), off(e)) for d, e in rows)
        on_rows = canonical((on(d), on(e)) for d, e in rows)
        an, ap, am, ac = prove(off_rows)
        bn, bp, bm, bc = prove(on_rows)
        common = lcm(am, bm)
        t, u = common // am, common // bm
        m = p * common
        c = (p - 1) * t * ac + u * bc
        i = split_count
        split_count += 1
        name = f"rows{i}"
        proof = f"count{i}"
        lines.extend([f"private def {name} : Rows := {row_list(rows)}",
                      f"private theorem {proof} : Block {name} {m} {c} :=",
                      f"  split (p:={p}) (A:={an}) (B:={bn}) (t:={t}) (u:={u}) (by decide)",
                      f"    (by decide +kernel) (by decide +kernel) (by decide +kernel) {ap} {bp} (by decide +kernel)", ""])
        return name, proof, m, c

    root = canonical((d, 2*d) for d, strength in entries if strength >= k)
    name, proof, m, c = prove(root)
    assert Fraction(c, m) == fractions(entries, k)
    # The recursion counts aligned blocks. Enlarge their length when a row
    # has a modulus that does not divide that length, so translations also work.
    period = lcm(m, *(e for _, e in root))
    repeats = period // m
    hits = repeats * c
    lines += [f"def rows : Rows := {name}", f"def period : ℕ := {period}", f"def hits : ℕ := {hits}"]
    statement = "theorem exact_blocks : Block rows period hits :="
    if repeats == 1:
        lines.append(f"{statement} {proof}")
    else:
        lines += [f"{statement} by", "  intro j", f"  have aligned := {proof} (j*{repeats})",
                  "  rw [Nat.mul_assoc,Nat.mul_assoc] at aligned", "  exact aligned"]
    lines += [f"end CatalogBlocks{k}", f"#print axioms CatalogBlocks{k}.exact_blocks"]
    path = ROOT / f"CatalogBlocks{k}.lean"
    content = "\n".join(lines) + "\n"
    if not path.exists() or content != path.read_text():
        path.write_text(content)
    print(k, split_count, period, hits, flush=True)
    return period, hits


if __name__ == "__main__":
    data = json.loads((ROOT / "repeated_prime_traces.json").read_text())
    entries = [(int(d), item["squares"]) for d, item in data["entries"].items()]
    for k in range(3, 9):
        certificate(entries, k)
