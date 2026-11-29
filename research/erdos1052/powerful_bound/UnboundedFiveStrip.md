# Four unitary perfect numbers with unrestricted five-exponent

If the powerful part of a unitary perfect number is `2^a 5^b` and `a ≤ 340`, the number is one of **6, 60, 87,360, or 146,361,946,186,458,562,560,000**. All four occur. The exponent `b` and the integer itself may be arbitrarily large in the hypothesis. Here the powerful part contains the full power of every prime occurring at least twice. [Exact classification](UnboundedFiveStrip.lean)

| Number | Powerful part |
| ---: | ---: |
| 6 | 1 |
| 60 | 4 |
| 87,360 | 64 |
| 146,361,946,186,458,562,560,000 | 163,840,000 |

The earlier finite calculation permitted `b ≤ 150`. Independent binary-exponent tests had already reduced `a ≤ 340` to seven values. The new proof shows that for every one of them `b ≤ 4`, using one computation valid for all `5^b ≥ 3125`. The previous rectangle theorem then identifies all the numbers. In particular, a further number with powerful part supported on 2 and 5 must have binary exponent at least 341. [Previous rectangle theorem](GoogolClassification.md) · [Unrestricted five-exponent theorem](UnboundedFiveStrip.lean)

## Why the finite calculation covers arbitrarily large powers

Put `y = 5^b`. The unitary divisor sum of a prime power `q` is `q+1`. After removing the known powers of 2 and 5, the remaining set `S` consists of distinct odd primes. Dividing out any primes already accounted for gives the exact balance

```text
u (1+y) ∏(p+1) = v y ∏p,    with both products over p in S.
```

An outside prime dividing `u` but neither `v` nor 5 must be in `S`. Removing a prime `p` from `S` changes the pair `(u,v)` to `(u(p+1),vp)`, followed by cancellation. A demand for an already removed prime is impossible. A branch also closes if the factors already give too large an abundancy ratio. [Decomposition](StripCoordinates.lean) · [Balance rules](StripBalance.lean)

Every factor `p+1` is even, as is `y+1`. Since `y∏p` is odd, `2^(|S|+1)` divides `v`. This bounds the number of remaining primes by an integer `k`. If they are all at least `m`, their product of ratios `(p+1)/p` is at most `((m+1)/m)^k`. Also `(1+y)/y ≤ 3126/3125` throughout the infinite range under study. Whenever these bounds make the required balance impossible, there must be a remaining prime below `m`. The proof checks every such choice. [Uniform bound for the next prime](StripBalance.lean)

The certificate has 204 distinct states. The largest upper bound used to branch on a prime is 256. Larger primes forced by divisibility are handled directly. The Python generator uses the standard library and integer arithmetic. Lean separately checks the finite prime lists, inequalities, cancellations, and coverage. [Generator](build_strip_certificate.py) · [Kernel-checked certificate](StripCertificates.lean)

Reproduce in the pinned environment from the [previous guide](ModularDivisorBounds.md), with this directory in `LEAN_PATH`.

```bash
set -eu
python3 build_strip_certificate.py
for m in PrimePowerBalance StripBalance StripCoordinates StripCertificates UnboundedFiveStrip; do
    lean -j1 -o "$m.olean" "$m.lean"
done
```

The general finiteness question remains open.
