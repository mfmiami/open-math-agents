# Prime powers in unitary perfect numbers

Erdős problem 1052 asks whether there are finitely many unitary perfect numbers. These proofs give necessary conditions on their prime factors. Let $a$ denote the exponent of 2 in such a number $n$.

* If $a$ is an odd multiple of 25, at least two distinct odd prime squares divide $n$. If $a$ is an odd multiple of 125, at least four do. [Divisibility proofs](FivePowerSquareObstruction.lean)
* Adding the odd multiples of 125 to the earlier four-square sieve raises its coverage from about 15.1699% to 15.4030% of all nonnegative exponents. The exact natural density is 258061918514011357 / 1675404784489836400. The density counts exponents where the sieve guarantees four distinct odd prime squares for any corresponding $n$. [Counting and soundness proofs](FivePowerSquareCoverage.lean)
* Suppose $a$ is odd, $q$ is a prime congruent to 5 modulo 6, and $q^s$ divides $a$ for some $s ≥ 3$. If at most two odd primes occur to exponent two or higher in $n$, then $3^{s+v_3(a)}$ divides $n$. The proof counts a distinct witness for each power of $q$. [Prime-power witness proofs](PrimePowerWitnessBudget.lean)
* For any prescribed block length, number of odd primes, lower bound on those primes, and power, there are periodically recurring blocks of consecutive exponents with the following property. At each offset, the same chosen primes divide $2^a+1$ to at least the prescribed power throughout the progression. The block starts can lie in any given positive arithmetic progression. [Consecutive-exponent proofs](ConsecutiveForcedPowers.lean)
