# Counting powerful parts by size

Let the powerful part of a positive integer be the product of its full prime powers whose exponents are at least two. For example, the powerful part of 60 is 4.

Among powerful integers of the form `2^a 5^b ≤ T`, **more than 99.069670942%** fail to occur as the powerful part of any unitary perfect number, for every sufficiently large `T`. Both exponents may be zero or at least two. The denominator counts distinct integers, including 1. The numerator counts distinct unitary perfect numbers of unrestricted size with one of those powerful parts. The exact inverse for a powerful part makes this equal to the number of parts that occur. [Theorem counting exactly the missing parts](MissingPowerfulParts.lean) · [Size-ordered count](PowerfulPartDensity.lean) · [Inverse theorem](CompletionInverse.lean)

The same percentage holds in every exponent rectangle `X ≤ a < X+W`, `Y ≤ b < Y+H` once both side lengths are sufficiently large. One minimum side length works for all starting points `X,Y`, and the width and height can differ. This statement uses all `W × H` exponent pairs as the denominator. The earlier bound for squares starting at zero was 98.50073625%. [Uniform rectangle theorem](CoupledDensity.lean) · [Earlier bound](ExponentDensity.md)

## Why the joint count improves

When `b ≡ 2 mod 4`, the factor `1+5^b` is divisible by 13. When also `a ≡ 1042 mod 2084`, the factor `1+2^a` is divisible by 16673. A prime other than 2 or 5 that is forced into the number must occur exactly once. The two factors `13+1` and `16673+1` then each demand a factor of 7 in the unitary divisor sum. The powerful part would have to contain 7, contradicting its prescribed form. Both individual filters allow the exponents 1042 and 2. [Worked example](CoupledDensity.lean)

The joint count separates `b ≡ 2 mod 4`, `b ≡ 64 mod 128`, and the other even exponents. Each class selects its own filter on `a`. The tables use 282 earlier single-axis rules, 112 additional single-axis rules and 15 joint rules. Eleven of the joint rules were already proved in the previous round. Exact integer counts for the three rectangles give an upper density of approximately `0.009303290579197231749633875`. The strict bound in both theorems uses the slightly larger rational `930329058 / 100000000000`. [Checked tables](CoupledTable.lean) · [Conditional rows](CoupledRows.lean)

An odd exponent can occur only when every prime divisor is 1 modulo 6. Periodic coprimality filters cover these exponents with arbitrarily small density. An interval loses at most two partial periods whatever its starting point. This proves that even the largest fraction of eligible odd exponents in an interval of length `N` tends to zero. [Uniform interval proof](UniformExponentWindows.lean)

Ordering by the value of the powerful part produces a region closed under decreasing either exponent. Cover it with squares of side `K`. Moving an occupied square one tile left and one tile down places it entirely inside the region whenever both tile indices are positive. Only the first row and column can add an error of order `log T` for fixed `K`, while the region contains a square of area of order `(log T)²`. Removing either exponent equal to one has the same lower-order cost. [Tiling lemma](ExponentRegions.lean) · [Application to size cutoffs](PowerfulPartDensity.lean)

## Reproduce

Build the earlier modules using the pinned Lean 4.33.1 environment in the [directory guide](README.md) and the commands in the [odd-exponent guide](ExponentDensity.md). From the same directory and environment, the commands below regenerate the new table, replay every prime certificate independently and check the new Lean modules.

```bash
set -eu
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
python3 build_coupled_sieve.py
python3 verify_coupled_sieve.py
for m in SieveCounts OddExponentDensity JointBands CoupledRows CoupledTable UniformExponentWindows CoupledDensity ExponentRegions PowerfulPartDensity MissingPowerfulParts; do
    lean -j1 -o "$m.olean" "$m.lean"
done
```

These are partial results for Erdős problem 1052. Its general finiteness question remains open.
