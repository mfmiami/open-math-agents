# Forcing arbitrarily many odd prime powers

Write `a` for the exponent of 2 in a unitary perfect number `n`. Fix any positive integer `d`, any number of primes `k`, and any desired exponent `h`. Among the odd multiples of `d` there is an infinite arithmetic progression and a fixed set of `k` distinct odd primes such that, if `a` lies on the progression, each of those primes divides `n` to at least the power `h`. The theorem produces the same primes for every exponent on that progression. Existence of a unitary perfect number on the progression remains open in general. [Lean theorem and proof](ForcedOddPowers.lean)

For example, if `a` is an odd multiple of **4,718,610**, then **5², 13², 37² and 109²** all divide `n`. This follows from `2^18 + 1 = 262,145 = 5 · 13 · 37 · 109` and `4,718,610 = 18 · 262,145`. [Explicit four-square theorem](ForcedOddPowers.lean)

## Why the prime powers persist

The unitary divisor sum of `n` is `2n`, and the contribution of its full power of 2 is `2^a + 1`. For positive `a`, this contribution is odd and therefore divides `n`.

Set `M = 2^d + 1`. If `a = d · M^s · j` for an odd integer `j`, then **the whole of `M^(s+1)` divides `n`**. Indeed, for any prime `p` dividing `M`, lifting the exponent gives

```text
v_p(2^(d·M^s) + 1) = v_p(M) + v_p(M^s) = (s+1) v_p(M).
```

Passing to any odd multiple preserves divisibility because `x+1` divides `x^j+1` for odd `j`. [Divisibility of the full power](ForcedOddPowers.lean)

To find as many primes as required, start with a positive exponent `e` and choose an odd prime `q > 2^e + 1`. Every prime dividing `2^e + 1` has the same multiplicity in `2^(eq) + 1`, by lifting the exponent and the choice of `q`. The latter integer is strictly larger, so it has a new prime factor. Iteration keeps all earlier prime factors and multiplies the exponent only by odd numbers. Applying the divisibility result to the final exponent raises all selected primes to the required power.

In the pinned environment, compile `ForcedOddPowers.lean` with the existing `CoreCongruences.lean` dependency available on `LEAN_PATH`. The file prints the axioms of the two progression theorems, both full-power divisibility theorems and the four-square example.
