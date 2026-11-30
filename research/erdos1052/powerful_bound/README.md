# A powerful-part bound for Erdős problem 1052

For a positive integer `n`, let `A(n)` be the product of the full prime powers in its factorization whose exponents are at least two. The Lean theorem `CoreBound200000000.classification` proves that exactly five unitary perfect numbers have `A(n) ≤ 200,000,000`. The only size assumption concerns the powerful part. For example, `A(60) = 4` since `60 = 2² × 3 × 5`.

| Powerful part | Unitary perfect number |
| ---: | ---: |
| 1 | 6 |
| 4 | 60 |
| 9 | 90 |
| 64 | 87,360 |
| 163,840,000 | 146,361,946,186,458,562,560,000 |

Every powerful part can be written as `a²b³`. The proof covers all 35,515 pairs of positive integers with `a²b³ ≤ 200,000,000`. They represent 29,860 distinct values. The two accepted project reductions supply the unitary divisor-sum formula and classify solutions of small 2-adic valuation. For the other rows the verifier checks a factorization and successively forces primes in the remaining squarefree factor. The Lean kernel checks the row contents, complete coverage of the bound and all five positive witnesses. The general finiteness question is open.

For example, a powerful part of 64 leaves the ratio `128/65` for the squarefree factor. Its denominator forces 5. Removing 5 leaves `64/39`, which forces 3. The remaining ratios force 13 and 7, and the final ratio is 1. This gives `64 × 5 × 3 × 13 × 7 = 87,360`. A powerful part of 32 instead forces 3, then 11, then 3 again. The repeated 3 rules out a squarefree completion.

## Reproduce the proof

Use the project's Lean 4.33.1 environment with Mathlib 4.33.1 and the pinned `google-deepmind/formal-conjectures` commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Compile the project's `reductions/Erdos1052.erdos_1052.R1.lean` and `reductions/Erdos1052.erdos_1052.R2.lean` as modules `OMAReductions.R_Erdos1052_erdos_1052_R1` and `OMAReductions.R_Erdos1052_erdos_1052_R2`, as in the project checker.

From a shell with these dependencies on `LEAN_PATH`, change into this directory and run the following. The generator writes the table and prints module names in dependency order. The last module prints the axioms of the classification, its corollary, and the theorem computing the exact powerful parts in the table.

```bash
set -eu
export LEAN_PATH="$PWD:${LEAN_PATH:-}"
lean -j1 -o PeelingTheory.olean PeelingTheory.lean
python3 generate_powerful_certificate.py 200000000 --directory . > modules.txt
while IFS= read -r module; do
    lean -j1 -o "$module.olean" "$module.lean"
done < modules.txt
```

## Larger numerical search

Two Python programs enumerate the powerful parts through 10,000,000,000,000 and agree on all five pairs above. Each checked 6,840,384 distinct powerful parts. One enumerates `a²b³` using squarefree `b` and tests prime valuations. The other recursively builds products of distinct prime powers and recovers the possible squarefree factor using exact fractions. They share a prime sieve. The results are recorded in [powerful_parts_1e13.json](../powerful_parts_1e13.json).

```bash
python3 ../complete_core.py 10000000000000
python3 ../verify_core_search.py 10000000000000
```

## Solve an individual powerful part

`CompletionInverse.solve A` returns the unique unitary perfect number with powerful part `A`, or `none` if it does not occur. This is an executable Lean function for every natural number. The theorems `solve_iff` and `solve_none_iff` prove both directions. For example, input 64 returns 87,360. Input 32 returns `none`.

The remaining odd primes must have unitary divisor-sum ratio `v/u`. If the reduced denominator exceeds one, each of its prime factors must occur in the remaining support. Removing such a prime `p` replaces `v` by `v/2` and `u` by `(u/p)((1+p)/2)`. Each recursive call halves the positive numerator. Computing a step can require an integer factorization. The last test checks the powerful part and the unitary divisor-sum product formula.

The same argument yields a size bound that only uses the input. For a unitary perfect number `n` other than 6 and 90, write `A` for its powerful part. Let `v` be the numerator of `2A/σ*(A)` in lowest terms, and let `d` be the exponent of 2 in `v`. Then `2^(d(d−1)/2) n ≤ A v^d`. The theorem is `CompletionInverse.absolute_bound`.

From this directory with the previously described Lean environment, compile the solver and run its examples.

```bash
lean -j1 -o CompletionInverse.olean CompletionInverse.lean
lean -j1 InverseExamples.lean
```

## The family with powerful part 2ᵃ5ᵇ

`FiveFamily.classification` proves that for `0 ≤ a ≤ 40` and `0 ≤ b ≤ 20`, the only unitary perfect numbers with powerful part `2^a × 5^b` are 6, 60, 87,360 and 146,361,946,186,458,562,560,000. Their powerful parts are 1, 4, 64 and 163,840,000 respectively. The 861 exponent pairs include powerful parts as large as `2^40 × 5^20 = 104,857,600,000,000,000,000,000,000`. The theorem imposes no upper bound on the number itself.

```bash
python3 build_five_family.py > FiveFamily.lean
lean -j1 -o FiveFamily.olean FiveFamily.lean
```

## Excluding exponents with no upper bound

For every nonnegative `b`, a unitary perfect number with powerful part `2^a × 5^b` must avoid the following residues for `a`. They exclude 11,179 exponents per period of 33,072, or about 33.8%. Both the obstruction and the count are verified in [CoreCongruences.lean](CoreCongruences.lean).

| Modulus | Excluded residue |
| ---: | ---: |
| 6 | 3 |
| 8 | 4 |
| 52 | 26 |
| 48 | 24 |
| 106 | 53 |

For instance, when `a ≡ 4 (mod 8)`, the prime 17 divides `1 + 2^a` and hence divides the unitary perfect number. A repeated 17 would occur in its powerful part. A simple 17 contributes `1 + 17 = 18` to the unitary divisor-sum product, forcing a repeated 3. Either possibility contradicts the specified powerful part.

```bash
lean -j1 -o CoreCongruences.olean CoreCongruences.lean
```

## An exponent sieve in both coordinates

If a unitary perfect number has powerful part `2^a × 5^b`, more than **97.042962%** of the exponent pairs in every aligned period square can be ruled out. This holds for all nonnegative exponents. Let `P = SieveTable.period`. In the square `jP ≤ a < (j+1)P`, `kP ≤ b < (k+1)P`, every possible pair belongs to the candidate set of [ExponentPairSieve.lean](ExponentPairSieve.lean). The theorems `residues`, `exact_count` and `survivor_bound` prove membership, the exact number of candidates and the percentage bound. The integers giving the exact fraction are in [sieve_counts.json](sieve_counts.json). Whether the remaining pairs yield any further unitary perfect numbers is open.

For example, if `a` is an odd multiple of 7, then `1+2^7 = 129 = 3 × 43` divides the unitary divisor sum of the powerful part. The primes 3 and 43 must each occur exactly once in a putative solution. Then 43 contributes `44 = 4 × 11` to the divisor sum, forcing 11 into the number. Its contribution of 12 requires a second factor of 3. The specified powerful part has no factor of 3, so the exponent is impossible for every `b`.

[CollisionSieve.lean](CollisionSieve.lean) proves the general rule behind this argument. [SieveTable.lean](SieveTable.lean) verifies 126 certificates on the exponent of 2 and 156 on the exponent of 5. Each certificate excludes every odd multiple of its seed exponent. [SieveParity.lean](SieveParity.lean) proves that any odd exponent is 1 modulo 6 and that the exponents cannot both be odd. The count uses the totient function separately at each exact exponent of 2 dividing an index. Among surviving odd indices, reflection in the period pairs residue 1 with residue 5 modulo 6.

After building the preceding modules in this README, run the commands below with the same Lean environment. The Python generator is optional if using the committed table. Its two outputs are deterministic.

```bash
python3 build_sieve.py
python3 check_collision_table.py
for module in CollisionSieve SieveProfiles SieveCounts SieveParity SieveTable SieveWindows ExponentPairSieve; do
    lean -j1 -o "$module.olean" "$module.lean" || exit 1
done
```

## Computational search through ten quadrillion

Two independent enumerations checked all **217,004,842** powerful parts `A ≤ 10^16`. Both found exactly the following completions.

| Powerful part | Unitary perfect number |
| ---: | ---: |
| 1 | 6 |
| 4 | 60 |
| 9 | 90 |
| 64 | 87,360 |
| 163,840,000 | 146,361,946,186,458,562,560,000 |

The cutoff applies to the powerful part of the number. In particular, it includes the largest witness in this table. This is a computational result. The Lean classification with an explicit finite cutoff above covers powerful parts through 200,000,000.

[The first search](../verify_smallest_factor.cpp) generates products of distinct prime powers with exponent at least two. After accounting for a possible simple factor of 2, it recovers the remaining odd primes by taking the smallest prime divisor of a reduced denominator. [The second search](../verify_cubic_parts.cpp) generates the unique representations `A = x²y³` with squarefree `y` and removes the largest prime of the reduced denominator first. The largest odd prime in an odd squarefree tail always survives in the reduced denominator, since it exceeds every prime factor of every term `q+1` in the numerator. If the reduced numerator has exactly k factors of 2, at most k odd primes can remain. Their ratio is bounded above by the product of (p+1)/p for the first k odd primes. The second search uses this inequality when k is at most seven. Both programs use exact arithmetic. For large cofactors the second program uses the deterministic twelve-prime-base test and verifies each factor returned by integer factorization. [Sorenson and Webster, *Strong pseudoprimes to twelve prime bases*](https://doi.org/10.1090/mcom/3134)

[The comparison script](../compare_powerful_searches.py) computes the expected enumeration count as the sum over squarefree `y` of the integer square root of `floor(10^16 / y³)`. It also checks the factorization and unitary divisor-sum identity for each witness with Python integers. [Verified search output](../powerful_parts_1e16.json)

Run the following from the parent `research/erdos1052` directory with GCC or Clang and Python 3.

```bash
c++ -O3 -std=c++17 verify_smallest_factor.cpp -o verify_smallest_factor
c++ -O3 -std=c++17 verify_cubic_parts.cpp -o verify_cubic_parts
./verify_smallest_factor 10000000000000000 > smallest.json
./verify_cubic_parts 10000000000000000 > cubic.json
python3 compare_powerful_searches.py smallest.json cubic.json
```

[SparseCompletion.lean](SparseCompletion.lean) also gives exact tests for small odd squarefree tails. Write their required unitary divisor-sum ratio as `v/u > 1` in lowest terms, with `u > 1`. If 4 does not divide `v`, the only possible tail is the odd prime `u`, and it works exactly when `v = u+1`. If 8 does not divide `v`, the other possibility is a pair of distinct odd primes `p, q` satisfying

```text
((v-u)p-u) ((v-u)q-u) = uv.
```

For instance, the ratio `84/65` is realized by the primes 5 and 13. With `v-u = 19`, the two factors on the left are 30 and 182, and their product is `65 × 84`. The theorem applies to the ratio of the odd squarefree tail. For a specific powerful part the tail must also be coprime to that part.

[SparseDivisors.lean](SparseDivisors.lean) implements this criterion. For each positive divisor `x` of `u v`, it tries `p = (x+u)/(v-u)` and `q = (uv/x+u)/(v-u)`. It checks exact division, primality and distinctness. The theorem `SparseCompletion.checked_iff` proves that the function `accepts` returns true exactly when an odd squarefree tail realizes the ratio, under the stated hypotheses.

```bash
lean -j1 -o SparseCompletion.olean SparseCompletion.lean
lean -j1 -o SparseDivisors.olean SparseDivisors.lean
```

## Density of odd exponents and forced repeated primes

For powerful parts `2^a 5^b`, more than 98.50073625% of exponent pairs are impossible in all sufficiently large squares. Every divisor of an odd exponent must be 1 modulo 6. A separate theorem applies to arbitrary unitary perfect numbers with `9 ∤ n`. Each distinct prime divisor that is 5 modulo 6 in an odd exponent at a prime that is 2 modulo 3 requires its own prime of positive even exponent. [Statements, examples and reproduction](ExponentDensity.md)

## Counting powerful parts by size

Among powerful integers of the form `2^a 5^b ≤ T`, more than **99.069670942%** cannot occur as the powerful part of a unitary perfect number, for every sufficiently large `T`. The same percentage of exponent pairs is excluded in every sufficiently wide and tall rectangle, wherever it starts. Both statements are verified in Lean. [Theorems, worked example and reproduction](UniformDensity.md)

## A finite classification through a googol

Exactly four of the 23,530 powerful integers of the form `2^a 5^b ≤ 10^100` occur as powerful parts. The classification extends to every cutoff below `2^341`. [The four numbers and their certificates](GoogolClassification.md)

## A divisor restriction on binary exponents

For sufficiently large cutoffs, more than 99.998507294% of the candidate powerful parts supported on 2 and 5 never occur. [Divisor theorem and density proof](BinaryDivisorSieve.md)

## Divisors of the shifted power of five

For every even five-exponent, every divisor of its shifted odd part is 1 modulo 12. There are at most 721 positive even five-exponent candidates through 10,000. The magnitude-ordered exclusion exceeds 99.999993803265% for sufficiently large cutoffs. [Divisor and density proofs](ModularDivisorBounds.md)

## An exact classification with unrestricted five-exponent

Four unitary perfect numbers have powerful part of the form `2^a 5^b` with `a ≤ 340`, allowing all nonnegative `b`. [Classification and certificate](UnboundedFiveStrip.md)

## One repeated odd prime

Any further unitary perfect number is divisible by 2^41 or by two distinct odd prime squares. [Classification and checked alternatives](SingleOddComponent.md)

## Odd prime powers on binary exponent progressions

Every family of odd multiples of a positive exponent contains a progression forcing any requested number of distinct odd prime powers to any prescribed exponent. [Theorems and explicit example](ForcedOddPowers.md)

## One repeated odd prime through exponent 128

Every unitary perfect number outside the known five is divisible by 2^129 or by two distinct odd prime squares. [Checked classification](SingleOddComponent128.md)

## Odd exponents and powers of three

With a fixed bound on repeated odd primes, almost every odd binary exponent forces any prescribed fixed power of three. [Pointwise inequality and density theorem](ThreeAdicWitnessBudget.md)

## Multiple odd prime squares

The binary exponent forces three distinct odd prime squares on a certified set covering 27.146979% of all exponent values, and eight on every odd multiple of 378. [Progressions, proofs and density computations](RepeatedExponentCatalog.md)

## Exact coverage of the exponent catalog

Every 48 consecutive exponents contain one forcing three distinct odd prime squares, and a 47-exponent gap occurs. Lean verifies the sharp gaps and exact translated-period counts for all six thresholds. [Counts, densities and sharp gaps](CatalogExactDensity.md)

## Prime powers in unitary perfect numbers

Odd multiples of 125 as the exponent of 2 force at least four distinct odd prime squares. The extended sieve covers 15.4030% of exponents. [Results and Lean proofs](PrimePowerResults.md)
