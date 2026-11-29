# The binary exponent bound rises to 128

A unitary perfect number whose binary exponent is at most 128 and which is divisible by at most one odd prime square must be one of **6, 60, 90, 87,360, or 146,361,946,186,458,562,560,000**. Each of the five satisfies both conditions. Thus every further example must be divisible by **2¹²⁹** or by the squares of **two distinct odd primes**. The number, the odd primes and their exponents have no upper bound in the hypothesis. [Classification and divisibility theorem](SingleOddComponent128.lean)

There is also a lower bound on the entire number. If a further example has at most one repeated odd prime, it is at least **2¹²⁹(2¹²⁹ + 1)**, a 78-digit integer. For positive binary exponent `a`, both `2^a` and `2^a + 1` divide the number. They are coprime, so their product divides it as well. [Size bound](SingleOddComponent128.lean) · [Odd divisor from the unitary sum](ForcedOddPowers.md)

Here the binary exponent is the exponent of 2 in the prime factorization. The previous proof covered binary exponents through 40. For each of the 88 additional exponents, divisibility of the unitary divisor sum first reduces the possible repeated odd prime to a finite list. The certificate then checks every surviving choice using the exact divisor-sum identity, parity and bounds on the smallest remaining prime. Each of the 242 trees in the extension covers all exponents of the repeated odd prime starting at its square. The nine additional batches contain 7,173 tree nodes in total. [Earlier theorem and outline of the decision procedure](SingleOddComponent.md)

For the larger inputs the checker can recognize a forced prime from a certified table. Every table entry comes with a primality proof. Small candidates tested for completeness in the branching steps still undergo the full primality test. The largest prime used in the table is 56,713,727,820,156,410,577,229,101,238,628,035,243. Existing primality theorems supply part of the table, with 122 additional Lucas certificates covering the remaining primes and auxiliary factors. [Checker](PrimePowerDecision.lean) · [Prime certificates](HighOddComponentPrimes.lean)

## Reproduce

Use the pinned Lean environment and dependencies in the [earlier guide](SingleOddComponent.md). The Python generators use the standard library. Recorded factors guide the search, and Lean verifies the resulting primality, branch coverage, valuation bounds and arithmetic. [Generator](build_high_odd_certificates.py) · [Factor and primality data](high_odd_factors.json)

```bash
set -eu
python3 build_high_odd_certificates.py
for m in ForcedOddPowers PrimePowerDecision HighOddComponentPrimes OddComponent41To50 OddComponent51To60 OddComponent61To70 OddComponent71To80 OddComponent81To90 OddComponent91To100 OddComponent101To110 OddComponent111To120 OddComponent121To128 SingleOddComponent128; do
    lean -j1 -o "$m.olean" "$m.lean"
done
```

The general finiteness problem remains open.
