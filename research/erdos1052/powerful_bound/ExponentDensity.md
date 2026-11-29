# Odd exponents in unitary perfect numbers

For a positive integer `n`, its powerful part is the product of the full prime powers in `n` with exponent at least two.

## Counting exponent pairs

Suppose a unitary perfect number has powerful part `2^a 5^b`. Every positive divisor of either odd exponent is 1 modulo 6. For instance, `a = 529` passed the previous single-coordinate sieve and is 1 modulo 6, but its divisor 23 rules it out for every `b`. The analogous example for `b` is `841 = 29²`. [Divisor restriction](SieveParity.lean)

Let `R(N)` count distinct pairs `0 ≤ a,b < N` for which at least one unitary perfect number has that powerful part. The proved numerical bound is

```text
R(N) / N² < 0.0149926375  for every sufficiently large N.
```

Thus more than **98.50073625%** of the pairs in these squares are impossible. The exact upper bound on the limiting upper density is the product of the surviving even proportions for the two coordinates. Using the integers in the [original sieve data](sieve_counts.json), this product is `(survive₂ − odd₂)(survive₅ − odd₅) / period²`, approximately 0.014992637470357415855. The earlier 97.042962% exclusion is separately available on every aligned complete period square. [Proof for arbitrary square sizes](ExponentDensity.lean) · [Earlier periodic theorem](ExponentPairSieve.lean)

The odd exponent restriction gives density zero. One elementary proof starts with modulus 6. Among the reduced residues modulo a multiple of 6, reflection pairs the classes 1 and 2 modulo 3. Each representative of the latter class has a prime factor that is 2 modulo 3 and does not divide the modulus. Adjoining the missing such primes below the modulus increases `m/φ(m)` by at least one half. This yields periodic coverings of arbitrarily small density and controls the incomplete final period for arbitrary `N`. [Modulus construction](DensityModuli.lean) · [Density-zero proof](OddExponentDensity.lean)

There are also eleven cross restrictions on even exponents. For example, if `a ≡ 6 mod 12` and `b ≡ 2 mod 4`, both `1 + 2^a` and `1 + 5^b` are multiples of 13. Their product divides the unitary divisor sum, forcing a second factor of 13 into the number. All eleven seed pairs pass both earlier individual exponent profiles. Each rule excludes odd multiples of its two seed exponents independently. [Joint certificates](MixedObstructions.lean)

## A restriction beyond powers of 2 and 5

Let `n` be any unitary perfect number with `9 ∤ n`. Let a prime `z ≡ 2 mod 3` occur to an odd exponent `e` in `n`. For every distinct prime `d ≡ 5 mod 6` dividing `e`, there is a different prime `r ≡ 5 mod 6` that occurs to a positive even exponent in `n`. The prime `r` differs from `z`. Either `r = d` and `d | z+1`, or `2d | r−1`. [Witness and injectivity proofs](ExponentWitnesses.lean)

The integer `(1+z^d)/(1+z)` is the geometric sum at `−z`. It is odd and congruent to 2 modulo 3, so it has a prime divisor `r ≡ 5 mod 6`. If `−z ≡ 1 mod r`, the sum gives `r = d`. Otherwise the multiplicative order of `−z` modulo `r` is exactly `d`. This recovers the source `d` from `r` and prevents two source primes from sharing a witness. The factor `1+z^e` already contributes a 3 to the unitary divisor sum. An odd exponent at `r` would contribute another. [Geometric sum and order proof](PrimeQuotients.lean)

For `z = 2`, each forced prime is at least `2d+1`. The product of the corresponding `(2d+1)²` is a lower bound on the portion of the powerful part supplied by the witnesses. An odd binary exponent divisible by 55, for example, forces `(11 × 683)² = 56,445,169` to divide `n`. The two primes come from `(1+2^5)/3 = 11` and `(1+2^11)/3 = 683`. [Product bound and worked example](WitnessProduct.lean)

For every fixed `J`, the set of odd exponents that can occur under these hypotheses when at most `J` witness primes are available has natural density zero. Both `n` and the prime `z` may vary, and the witness primes have no size bound. The proof builds `J+1` pairwise coprime moduli of small totient ratio with all prime factors 5 modulo 6. Every possible exponent must be coprime to at least one of them. [Disjoint moduli](ForbiddenPrimeModuli.lean) · [Theorem about realized exponents](BoundedWitnessDensity.lean)

## Reproduce the checks

Build the earlier modules with the pinned Lean environment described in the [directory guide](README.md). In the same directory and environment run

```bash
set -eu
for module in SieveParity DensityModuli OddExponentDensity ExponentDensity PrimeQuotients ExponentWitnesses ForbiddenPrimeModuli BoundedWitnessDensity WitnessProduct MixedObstructions; do
    lean -j1 -o "$module.olean" "$module.lean"
done
```

Each listed result passed the Lean kernel axiom audit. The finiteness question in Erdős problem 1052 remains open.
