# Four powerful parts through a googol

For every unitary perfect number whose powerful part is of the form `2^a 5^b < 2^341`, the powerful part and the number appear in the table. The powerful part is the product of all full prime powers with exponent at least two. The unitary perfect number itself has no upper bound in this statement. [Classification by size](GoogolClassification.lean)

| Powerful part | Unitary perfect number |
| ---: | ---: |
| 1 | 6 |
| 4 | 60 |
| 64 | 87,360 |
| 163,840,000 | 146,361,946,186,458,562,560,000 |

At `T = 10^100`, there are exactly **23,530** distinct powerful integers of the form `2^a 5^b ≤ T`. Exactly **23,526** of them fail to occur as a powerful part. The number 90 has powerful part 9 and belongs to a different family. [Counting theorem](PowerfulValueCounts.lean) · [Exact set and complement](GoogolClassification.lean)

The rectangle theorem covers all `0 ≤ a ≤ 340` and `0 ≤ b ≤ 150`. The two exponent tests apply separately, even when the other exponent is arbitrarily large. The binary test leaves only 0, 1, 2, 6, 10, 18 and 22. The test for the exponent of five leaves 0, 1, 2 and 4. An exponent of one is already impossible in a powerful part. The remaining rectangle lies inside the previously classified grid. [New axis certificates](FiniteAxisTable.lean) · [Earlier finite classification](FiveFamily.lean)

A certificate starts with a divisor-sum factor `1+z^d`. An odd multiple of `d` in that coordinate forces the same factor. A forced prime outside 2 and 5 occurs once and contributes its successor to the unitary divisor sum. If a prime is forced twice, that exponent is excluded. These tables add 52 such certificates to the earlier rules. Primality of the larger vertices is checked with Lucas certificates and modular exponentiation by repeated squaring. The largest prime used has 94 digits. [Replay proof](AxisCollisionCertificates.lean) · [Lucas checker](FinitePrimeCertificates.lean) · [Prime certificates](FiniteAxisPrimes.lean)

For any integer cutoff, the separate column-count formula enumerates the exponent of five. At each `b ≠ 1`, divide the cutoff by `5^b` and use the binary logarithm to count the admissible exponents of two, omitting one. [Column formula](PowerfulValueCounts.lean)

## Reproduce

Build the dependencies described in the [directory guide](README.md) and the [uniform-density guide](UniformDensity.md), including `FiveFamily`. Use the same pinned Lean environment and include the current directory in `LEAN_PATH`. The certificate generator uses the Python standard library. It checks the complete prime-factor products, modular orders and collision traces before regenerating the two data modules.

```bash
set -eu
python3 build_finite_axis_certificates.py
for m in FinitePrimeCertificates AxisCollisionCertificates FiniteAxisPrimes FiniteAxisTable PowerfulValueCounts GoogolClassification; do
    lean -j1 -o "$m.olean" "$m.lean"
done
```

The finiteness question for all unitary perfect numbers remains open.
