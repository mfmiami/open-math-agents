# Odd binary exponents and powers of 3

Fix any number `K` of odd primes allowed to occur at least twice, and any power `3^H`. The odd binary exponents that occur in a unitary perfect number with at most `K` such primes and with `3^H ∤ n` form a set of natural density zero. Equivalently, for almost every odd exponent, every unitary perfect number at that exponent with at most `K` repeated odd primes must be divisible by `3^H`. Both parameters are fixed before taking the limit. The theorem also applies when the base 2 is replaced by any prime congruent to 2 modulo 3. [Density theorem and inequalities](ThreeAdicWitnessBudget.lean)

There is a pointwise bound when at most **two** odd primes repeat. Write `a = v₂(n)` and let `D` count its distinct prime divisors congruent to 5 modulo 6. If `a` is odd and `D ≥ 3`, then **3^(D + v₃(a)) divides n**. For instance, every odd multiple of `935 = 5 · 11 · 17` forces at least 27 into such a number. If that exponent is also a multiple of 3, it forces at least 81. [Two-prime theorem](ThreeAdicWitnessBudget.lean)

For a prime `z ≡ 2 mod 3` with odd exponent `e`, each distinct prime divisor of `e` congruent to 5 modulo 6 gives a different prime divisor `r ≡ 5 mod 6` of `n`, with `r ≠ z`. Let `W` count all such primes `r` occurring to even exponent. Each of the others contributes a factor of 3 to the unitary divisor sum. The term from `z` itself contributes at least `1 + v₃(e)` factors of 3 by lifting the exponent. Since the unitary divisor sum is `2n`, this gives the exact inequality

```text
D + 1 + v₃(e) ≤ W + v₃(n).
```

When `D ≥ 3` and at most two odd primes repeat, the inequality already forces `9 | n`. The prime 3 now takes one of the two places and is outside the class 5 modulo 6, giving `W ≤ 1`. The density statement follows because integers with a bounded number of distinct prime divisors congruent to 5 modulo 6 have natural density zero. [Indexed prime witnesses](ExponentWitnesses.lean) · [Density for the divisor count](BoundedWitnessDensity.lean)

In the pinned Lean environment, recompile `ExponentWitnesses.lean` and `BoundedWitnessDensity.lean`, then compile `ThreeAdicWitnessBudget.lean`. The general finiteness problem remains open.
