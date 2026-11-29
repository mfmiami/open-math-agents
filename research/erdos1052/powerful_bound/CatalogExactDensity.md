# Exact coverage and longest gaps for the 148 exponent progressions

Write `a` for the exponent of 2 in a unitary perfect number. Every 48 consecutive values of `a` include one where the catalog forces the squares of at least three distinct odd primes. Some 47 consecutive values all miss that threshold. At seven squares, the corresponding window is 252. For example, every exponent from 6,931 through 7,181 inclusive misses the seven-square threshold, and both adjacent exponents meet it. These statements describe where the catalog gives a guarantee. Existence of a unitary perfect number at a particular exponent is a separate question. [Divisibility theorem](RepeatedExponentCatalog.lean) · [Sharp window proofs](CatalogGapBounds.lean)

| Distinct odd prime squares forced | Share of exponent values | Shortest window guaranteed to contain a qualifying exponent | Longest run of missed exponents |
| ---: | ---: | ---: | ---: |
| At least 3 | 27.146979005% | 48 | 47 |
| At least 4 | 15.169902204% | 84 | 83 |
| At least 5 | 6.595886897% | 144 | 143 |
| At least 6 | 2.888007725% | 180 | 179 |
| At least 7 | 1.300264550% | 252 | 251 |
| At least 8 | 0.132275132% | 756 | 755 |

The percentages are rounded from the exact fractions below. Each threshold includes all higher ones. For any interval of length N, its fraction of covered exponents tends to the same limit as N grows, even when the starting point depends on N. [Exact density theorems](CatalogExactDensity.lean)

## Counts from every starting point

In each row, every interval of the stated length contains exactly the stated number of qualifying exponents. Thus every 226,800 consecutive exponents contain exactly 2,949 meeting the seven-square threshold. Every 756 consecutive exponents contain exactly one meeting the eight-square threshold. Integer multiples of either interval length multiply its count by the same factor. [Translated interval theorem](CatalogCountTheory.lean) · [Seven-square count](CatalogBlocks7.lean) · [Eight-square count](CatalogBlocks8.lean)

| Squares | Period length | Qualifying exponents per period | Density in lowest terms |
| ---: | ---: | ---: | --- |
| 3 | 1,400,850,222,386,981,965,602,707,792,088,000 | 380,288,515,759,031,862,692,536,678,483,365 | 2816951968585421205129901322099/10376668313977644189649687348800 |
| 4 | 407,123,362,631,030,245,200 | 61,760,215,959,521,479,623 | 254157267323133661/1675404784489836400 |
| 5 | 156,852,135,039,600 | 10,345,789,422,243 | 1123687349/17036182800 |
| 6 | 12,681,068,400 | 366,230,235 | 205171/7104240 |
| 7 | 226,800 | 2,949 | 983/75600 |
| 8 | 756 | 1 | 1/756 |

## How the proofs work

A seed of strength at least k qualifies exactly the odd multiples of its value d. This gives two divisibility tests on the exponent, one requiring d to divide it and the other excluding multiples of 2d. The counting proof splits the union of these conditions according to divisibility by a prime p. Among multiples of p, it divides the exponent by p and adjusts each remaining test. Among the other exponents, every divisibility test whose modulus contains p fails. Reusing repeated cases leaves 383 splits across the six certificates. Lean checks each split against the catalog and verifies that each stated period is divisible by all the moduli in its reduced row list. [Counting rule](DivisorClassCounts.lean) · [Certificate generator](build_catalog_count_proofs.py)

For the window bounds, the smallest qualifying seed d supplies one exponent in every interval of length 2d. To prove sharpness, each row provides a specific interval of length 2d−1. For every qualifying progression, Lean checks that its preceding term lies strictly before that interval and its next term lies at or beyond the far boundary. For the three-square threshold, one such gap extends 23 exponents on either side of the full period length. [Gap witnesses for all six thresholds](CatalogGapBounds.lean)

## Reproduce

Build the dependencies in the [exponent catalog guide](RepeatedExponentCatalog.md) using the pinned Lean environment. With this directory on `LEAN_PATH`, run the following in that environment.

```bash
set -eu
python3 build_catalog_count_proofs.py
for m in DivisorClassCounts CatalogBlocks3 CatalogBlocks4 CatalogBlocks5 CatalogBlocks6 CatalogBlocks7 CatalogBlocks8 CatalogCountTheory CatalogExactDensity CatalogGapBounds; do
    lean -j1 -o "$m.olean" "$m.lean"
done
```

The generator compares every exact fraction with two independent rational computations. The Lean modules verify the resulting statements and print the axioms used by the final theorems. [Independent arithmetic implementations](repeated_trace_density.py) · [Full-period counts and limits](CatalogExactDensity.lean)
