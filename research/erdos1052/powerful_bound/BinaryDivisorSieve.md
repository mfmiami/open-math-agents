# Which binary exponents can occur in a powerful part?

For all sufficiently large integer cutoffs `T`, more than **99.998507294%** of the distinct powerful integers `2^a 5^b ≤ T` never occur as the powerful part of a unitary perfect number. Here the powerful part takes the full prime power for each prime dividing a number at least twice. The denominator counts distinct values, including 1. At the specific cutoff `10^100`, a separate finite theorem gives the exact count of 23,526 missing values out of 23,530. [Asymptotic theorem](BinaryMagnitudeDensity.lean) · [Exact finite theorem](GoogolClassification.md)

## A restriction on the exponent of two

Suppose the powerful part of a unitary perfect number is `2^a 5^b` and `a ≡ 2 (mod 4)`. Every divisor of `a/2` that is coprime to five is congruent to 1 or 3 modulo eight. In particular, the prime 5 is an exception, while 7, 13, 23, 29 and every prime other than 5 in the classes 5 and 7 modulo eight are forbidden as divisors of this odd half. [Divisor theorem](SplitBinaryExponent.lean)

To see the obstruction, take a divisor `d` of the odd number `a/2`. Then `1 + 2^(2d)` divides `1 + 2^a`. For odd `d`, the smaller expression factors as the product of `2^d + 1 − 2^((d+1)/2)` and `2^d + 1 + 2^((d+1)/2)`. If `d ≡ 5 or 7 (mod 8)` and `5 ∤ d`, the two factors have the following property. From each, remove a factor of five if present. The quotient is coprime to ten and congruent to two modulo three. It therefore has a prime divisor congruent to two modulo three. Both prime factors force a factor of three in the unitary divisor sum. A repeated demand for three contradicts the specified powerful part. A twenty-case periodic check modulo 75 establishes the required congruences for every such `d`. [Factorization and repeated-prime proof](SplitBinaryExponent.lean)

## From divisors to density

The exponents permitted by this restriction have density zero within arbitrarily long intervals, uniformly in the starting point. Here is the counting argument. For a modulus divisible by 40, exactly half of its coprime residues are 5 or 7 modulo eight. Negation pairs them with the other half. Each member of those classes has a prime factor in the same two classes. For a number coprime to the modulus that prime must be new, and it cannot be 5. Counting multiples of the new primes gives a lower bound for the sum of their reciprocals. Adjoining them raises the ratio of the modulus to its totient by at least one half at each step. This provides finite coprimality tests with arbitrarily small surviving proportions. The error for a translated interval consists of at most two partial periods. [Coprimality moduli](OcticSieveModuli.lean) · [Uniform interval theorem](ThinBinaryWindows.lean)

Eleven separate certificates exclude every exponent `a` for which the largest power of two dividing `a` is `2^j` with `2 ≤ j ≤ 12`. In each case a repeated-prime contradiction starts from the Fermat number `1 + 2^(2^j)`. For example, the certificate for `j = 9` starts with the divisor 2,424,833 and forces 3 twice. Consequently every remaining exponent is odd, twice an odd number, or divisible by 8,192. The first two sets of surviving exponents each have uniform density zero. [Fermat certificates](FermatLayerCertificates.lean) · [Odd-exponent bound](UniformExponentWindows.lean)

Combining the remaining multiples of 8,192 with the existing restrictions on the exponent of five gives an upper density of about 0.00001492705601347 for realized pairs. The formal theorem allows any strict upper bound above its exact rational coefficient. It applies in arbitrarily translated exponent rectangles as both side lengths grow independently. Tiling the region `2^a 5^b ≤ T` with squares then yields the stated result for distinct values up to `T`. The proof gives no numerical starting cutoff for the percentage. [Rectangle theorem and coefficient](BinarySieveDensity.lean) · [Transfer to integer values](PowerfulPartDensity.lean)

## Reproduce

Use the pinned Lean environment from the [directory guide](README.md), include this directory in `LEAN_PATH`, and build the dependencies in the [finite classification guide](GoogolClassification.md). Then run the modules below, in order.

```bash
set -eu
for m in DensityModuli SplitBinaryExponent OcticSieveModuli ThinBinaryWindows FermatLayerCertificates PowerfulPartDensity MissingPowerfulParts BinarySieveDensity BinaryMagnitudeDensity; do
    lean -j1 -o "$m.olean" "$m.lean"
done
```

The finiteness of all unitary perfect numbers remains open.
