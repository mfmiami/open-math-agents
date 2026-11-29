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
