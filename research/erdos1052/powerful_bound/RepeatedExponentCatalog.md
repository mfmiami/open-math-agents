# How often the exponent of 2 forces several odd prime squares

Let `a` be the exponent of 2 in a unitary perfect number. The catalog gives 148 arithmetic progressions for which the odd part must contain several squared primes. Every odd multiple of **24** forces the squares of at least **three distinct odd primes**. Every odd multiple of **378** forces the squares of at least **eight distinct odd primes**. There is no bound on the size of the number, the odd primes or their exponents. [Lean theorem for all 148 progressions](RepeatedExponentCatalog.lean) · [Trace data](repeated_prime_traces.json)

| Minimum number of distinct odd prime squares | One certified family of exponents | Share of all exponents covered by the catalog |
| ---: | --- | ---: |
| 3 | Odd multiples of 24 | 27.146979005% |
| 4 | Odd multiples of 42 | 15.169902204% |
| 5 | Odd multiples of 72 | 6.595886897% |
| 6 | Odd multiples of 90 | 2.888007725% |
| 7 | Odd multiples of 126 | 1.300264550% |
| 8 | Odd multiples of 378 | 0.132275132% |

Each row includes stronger conditions farther down the table. The percentages measure the natural density of the indicated exponent classes. They say nothing about how often unitary perfect numbers exist there. Every divisibility implication is verified in Lean. Lean also verifies the tabulated shares, shown rounded, and the longest gap at each threshold. Two independent rational computations reproduce the shares. [Exact counts and gaps](CatalogExactDensity.md) · [Density calculations](repeated_trace_density.py)

## Three squares at exponent 24 and all its odd multiples

The integer `2²⁴ + 1` equals `97 · 257 · 673`. When `a` is an odd multiple of 24, this integer divides `2^a + 1`, hence divides the unitary perfect number. At least one prime from **each** of the following sets must occur at least twice.

| Primes in the set | How a second copy would be forced if all were simple |
| --- | --- |
| 7, 97 | The factor from 97 is 98, which contains 7². |
| 3, 11, 43, 257 | The factor from 257 is 258, divisible by 3 and 43. The factor from 43 supplies 11, and the factor from 11 supplies a second 3. |
| 13, 337, 673 | The factor from 673 supplies 337, whose factor 338 contains 13². |

The sets are disjoint. This identifies three separate places where an odd prime must repeat. [Explicit divisibility alternatives](RepeatedExponentCatalog.lean)

## Why the larger certificates work

Start with a prime divisor of `2^d + 1`. If its exponent in the number is one, its contribution to the unitary divisor sum is `p + 1`. Cancel the required copy of `p` and include those new factors. A chain that demands the same prime again proves that some prime on the chain occurs to at least the second power. The certificate for each seed `d` contains several chains. A finite recursion checks that every set meeting all its chains has at least the stated size, even when the chains overlap. The same chains apply at every exponent `d(2j+1)`. [Chain and counting proofs](RepeatedPrimeTraces.lean) · [Eight-square certificate](RepeatedTraces8.lean)

For the density calculation write every positive exponent uniquely as `2^s t` with `t` odd. In layer `s`, the condition from a seed `d = 2^s m` is just `m | t`, with `m` odd. Odd integers are uniformly distributed modulo the least common multiple of these odd moduli. The first calculation adds one divisibility condition at a time and subtracts its overlap with those already counted. Conditional on `d | t`, a constraint `e | t` becomes `e/gcd(e,d) | (t/d)`. The second calculation partitions by capped prime valuations and uses the Chinese remainder theorem for independence at distinct primes. Finally, layer `s` has weight `1/2^(s+1)`. [Both implementations](repeated_trace_density.py)

## Reproduce

Use the pinned environment and earlier dependencies in the [binary exponent 128 guide](SingleOddComponent128.md). Run these commands in the proof directory with the directory on `LEAN_PATH`.

```bash
set -eu
python3 build_repeated_prime_traces.py
python3 repeated_trace_density.py
for m in RepeatedPrimeTraces RepeatedTracePrimes RepeatedTraces3 RepeatedTraces4 RepeatedTraces5 RepeatedTraces6 RepeatedTraces7 RepeatedTraces8 RepeatedExponentCatalog; do
    lean -j1 -o "$m.olean" "$m.lean"
done
```

The Python reconstruction uses the standard library. Lean checks the primality witnesses, every cancellation along the chains, and the lower bound obtained from their overlaps. [Generator](build_repeated_prime_traces.py) · [Primality proofs](RepeatedTracePrimes.lean)
