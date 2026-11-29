# Any sixth example needs a large power of two or two odd prime squares

A unitary perfect number divisible by at most one odd prime square and having binary valuation at most 40 must be one of **6, 60, 90, 87,360, and 146,361,946,186,458,562,560,000**. All five satisfy the hypotheses. Equivalently, any further unitary perfect number must be divisible by **2⁴¹ = 2,199,023,255,552** or by the squares of **two distinct odd primes**. The odd primes, their exponents, and the number itself have no size bound. [Classification and divisibility alternative](SingleOddComponent.lean)

The binary valuation is the exponent of 2 in the integer. The powerful part is the product of its full prime powers with exponent at least two. The proof also gives an equivalent classification using powerful parts of the form `2^a r^b`, for binary exponent `a ≤ 40`, any odd prime `r`, and any nonnegative `b`. The example 90 has powerful part 9. The largest known example has powerful part `2^18 · 5^4`. [Translation from the prime factorization](OddComponentCoordinates.lean)

## From infinitely many odd primes to finite cases

For a fixed exponent of two, suppose one unknown odd prime `r` can repeat. If an odd prime `p` is forced by `1+2^a` or a successor `p'+1`, then either it is `r` or it belongs to the remaining squarefree support. In the second case, removing `p` introduces `p+1` into the balance. A second demand for the same simple prime or an excessive partial divisor sum closes this chain. For each of the 40 positive binary exponents, assuming that `r` differs from all primes on one explicit chain gives a contradiction. Thus the chain itself supplies a finite list of possible values for `r`. For example, at `a = 18` that list is **3, 5, 7, 13, 37**. Membership is necessary. [Exponent 18 and its cases](OddComponent17To25.lean)

For each remaining pair, write `y=r^b`. With reduced positive numerator `u`, denominator `v`, and remaining simple primes `S`, the unitary divisor-sum identity becomes

```text
u (1+y) ∏(p+1) = v y ∏p .
```

Every `p+1` on the left is even, as is `1+y`. This bounds the size of `S` by `v₂(v)−1`. If `|S| ≤ k`, `y ≥ Y`, and its smallest prime is at least `m`, the contribution of the unknown factors is at most `(1+1/Y)(1+1/m)^k`. When that upper bound falls short of the required ratio, the proof branches over all possible least primes below `m`. The lower bound on the next least prime increases after each choice. Prime demands and upper bounds use exact integer arithmetic. [Balance inequalities](PrimePowerBalance.lean) · [Decision-tree checker](PrimePowerDecision.lean)

The certificate contains 95 trees with 2,122 nodes in total. Most start at `Y=r²`, covering every repeated exponent of `r`. Where a larger starting threshold is needed, the low powers left over give powerful parts at most 200,000,000 and fall under the earlier exact classification. The squarefree odd-part case uses the earlier pure-power computation. [Certificate generator](build_odd_component_certificates.py) · [Classification by powerful part](PowerfulPart200000000.lean)

Graham classified unitary perfect numbers with squarefree odd part for arbitrary binary exponent. Wall used bounds on the smallest outstanding prime-power component to study the number of odd components required by any further example. The theorem here allows one arbitrary repeated odd prime across the first 40 positive binary valuations. The general finiteness question remains open. [Graham’s paper][graham] · [Wall’s paper][wall]

## Reproduce

Use the pinned Lean environment and dependencies from the [five-exponent strip guide](UnboundedFiveStrip.md), with this directory in `LEAN_PATH`. The Python standard-library generator reconstructs the finite choices. The Lean checker separately verifies their coverage, primality, modular divisibilities and inequalities.

```bash
set -eu
python3 build_odd_component_certificates.py
for m in PrimePowerBalance PrimePowerDecision OddComponentCoordinates OddComponent01To10 OddComponent11To16 OddComponent17To25 OddComponent26To32 OddComponent33To40 SingleOddComponent; do
    lean -j1 -o "$m.olean" "$m.lean"
done
```

[graham]: https://www.mathstat.dal.ca/FQ/Scanned/27-4/graham.pdf
[wall]: https://www.fq.math.ca/Scanned/26-4/wall.pdf
