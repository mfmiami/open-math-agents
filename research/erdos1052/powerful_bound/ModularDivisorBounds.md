# Divisors of shifted powers and bounds for unitary perfect numbers

Suppose the powerful part of a unitary perfect number is `2^a 5^b`. The powerful part includes each full prime-power component whose exponent is at least two. The number itself may be arbitrarily large in all the statements below.

| Result | Scope |
| --- | --- |
| Every divisor of `(5^b+1)/2` is 1 modulo 12, and this integer is squarefree. | Every even `b`, for every `a` |
| At most 721 of the 5,000 positive even values of `b ≤ 10,000` can occur. | Every `a` |
| More than 99.999993803265% of candidate powerful parts never occur. | All sufficiently large magnitude cutoffs `T`, among distinct powerful integers `2^a 5^b ≤ T` |

## A restriction on every divisor

Write `Q = (5^b+1)/2` with `b` even. Then `Q ≡ 1 (mod 3)` and `Q` is odd. If a prime `p ≡ 2 (mod 3)` divided `Q`, then `Q/p ≡ 2 (mod 3)` would supply a second prime `q ≡ 2 (mod 3)`. Both are outside 2 and 5. Their successors are divisible by 3, which would force 3 twice in the unitary divisor sum. The specified powerful part permits 3 at most once. The argument also handles `p = q`. An odd prime divisor of `5^b+1` admits a square root of −1 and hence is 1 modulo 4. Together these restrictions give the residue 1 modulo 12 for every divisor of `Q`. A repeated prime in `Q` directly forces a repeated prime outside the powerful part. [Divisor and squarefreeness theorems](EvenFiveDivisors.lean)

More precisely, whenever `2^s` divides `b`, every divisor of `Q` is 1 modulo `3·2^(s+1)`. For each prime divisor `p` of `Q`, the element `5^(b/2^s)` modulo `p` has order exactly `2^(s+1)`. This order divides `p−1`. [Exponent-dependent modulus](FiveDivisorModulus.lean)

For example, 4,649 divides `5^166+1` and is 5 modulo 12. For every odd multiple `b` of 166, the same odd divisor occurs in `Q`, so every such `b` is excluded. A usable witness needs only its parity, its residue, and a modular power check. The table supplies 185 such progressions. The previous tests leave 915 positive even exponents through 10,000. The new table removes another 194, leaving 721 necessary candidates. The accompanying list is a cover. Determining which of its entries actually occur is a further problem. [Modular witnesses](FiveResidueSieve.lean) · [Finite count and coverage](FiniteEvenFive.lean)

## The exponent of two

A certified prime divisor of the Fermat number `F_j = 2^(2^j)+1` can supply a contradiction for every exponent `a` whose exact power-of-two divisor is `2^j`. The proof checks the Fermat divisibility by modular exponentiation and follows the prime factors of successors until one prime is demanded twice. This allows a complete check of an individual obstruction even when the full Fermat number is too large to construct. The factor choices come from the [FermatSearch factor records][fermat]. The Lean file certifies primality and checks the divisibility and the successor steps. [Modular certificate theorem](ModularFactorCertificates.lean) · [18 additional indices and certificates](HigherFermatLayers.lean)

Combining the old indices 2 through 12 with the new indices yields the following restriction. When `a > 0` is divisible by 4, its 2-adic valuation is **20, 24, or at least 33**. Thus `a ≥ 1,048,576` in this case. The proof makes no assumption about `b`. The two individual valuation classes represent the progressions `a ≡ 2^20 (mod 2^21)` and `a ≡ 2^24 (mod 2^25)`. [Full statement](HigherFermatLayers.lean)

## The magnitude-ordered bound

The earlier work gives uniform density zero for possible odd exponents `a` and for possible exponents `a ≡ 2 (mod 4)`. The three remaining progressions together contribute at most `1/2^21 + 1/2^25 + 1/2^33` to the upper density on the binary axis. Combining this with the previously certified proportion on the five-axis gives a coefficient of approximately `0.0000000619673488871` for exponent pairs. The bound is uniform over translated rectangles as their width and height independently grow. The magnitude theorem transfers it to the proportion of distinct powerful values through `T`. The theorem does not give a numerical starting cutoff for its percentage. [Earlier uniform zero-density theorem](BinaryDivisorSieve.md) · [Improved rectangle and magnitude bounds](FermatWindowDensity.lean)

For the separate fixed cutoff `T = 10^100`, the exact count remains four realized values out of 23,530. The general finiteness question is open. [Exact count through a googol](GoogolClassification.md)

## Reproduce

Use the pinned Lean environment and dependency setup in the [previous guide](BinaryDivisorSieve.md). Rebuild the modules below in order. The Python standard-library script independently recomputes the modular divisibilities, the finite counts, the arithmetic collision traces and the density coefficient. The Lean kernel checks the theorems and prime certificates.

```bash
set -eu
for m in CollisionSieve SplitBinaryExponent ModularFactorCertificates EvenFiveDivisors FiveDivisorModulus FiveResidueSieve FiniteEvenFive HigherFermatLayers BinarySieveDensity FermatWindowDensity; do
    lean -j1 -o "$m.olean" "$m.lean"
done
python3 verify_modular_covers.py
```

[fermat]: https://www.fermatsearch.org/factors/faclist.php
