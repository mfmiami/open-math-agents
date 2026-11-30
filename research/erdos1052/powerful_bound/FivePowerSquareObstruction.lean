import RepeatedPrimeTraces
import RepeatedTracePrimes

/-! Odd multiples of 25 force two distinct odd prime squares and odd multiples of 125 force four.
Each row is a divisibility chain whose primes cannot all be simple. -/
namespace FivePowerSquareObstruction
open RepeatedPrimeTraces

private theorem prime3547 : Nat.Prime 3547 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime229668251 : Nat.Prime 229668251 := 
  FinitePrimeCertificates.certify 229668251 7 28 [(2,1),(5,3),(7,1),(37,1),(3547,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime5,⟨RepeatedTracePrimes.prime7,⟨RepeatedTracePrimes.prime37,⟨prime3547,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime1739911 : Nat.Prime 1739911 := 
  FinitePrimeCertificates.certify 1739911 6 21 [(2,1),(3,1),(5,1),(59,1),(983,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime5,⟨RepeatedTracePrimes.prime59,⟨RepeatedTracePrimes.prime983,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime217489 : Nat.Prime 217489 := 
  FinitePrimeCertificates.certify 217489 7 18 [(2,4),(3,1),(23,1),(197,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime23,⟨RepeatedTracePrimes.prime197,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime419527 : Nat.Prime 419527 := 
  FinitePrimeCertificates.certify 419527 5 19 [(2,1),(3,3),(17,1),(457,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime17,⟨RepeatedTracePrimes.prime457,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime1864388056649 : Nat.Prime 1864388056649 := 
  FinitePrimeCertificates.certify 1864388056649 3 41 [(2,3),(13,2),(19,1),(173,1),(419527,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime13,⟨RepeatedTracePrimes.prime19,⟨RepeatedTracePrimes.prime173,⟨prime419527,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime41113485425223749 : Nat.Prime 41113485425223749 := 
  FinitePrimeCertificates.certify 41113485425223749 2 56 [(2,2),(37,1),(149,1),(1864388056649,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime37,⟨RepeatedTracePrimes.prime149,⟨prime1864388056649,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime5519485418336288303251 : Nat.Prime 5519485418336288303251 := 
  FinitePrimeCertificates.certify 5519485418336288303251 3 73 [(2,1),(3,1),(5,3),(179,1),(41113485425223749,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime5,⟨HighOddComponentPrimes.prime179,⟨prime41113485425223749,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime6959 : Nat.Prime 6959 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime1183031 : Nat.Prime 1183031 := 
  FinitePrimeCertificates.certify 1183031 11 21 [(2,1),(5,1),(17,1),(6959,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime5,⟨RepeatedTracePrimes.prime17,⟨prime6959,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime20233 : Nat.Prime 20233 := 
  FinitePrimeCertificates.certify 20233 5 15 [(2,3),(3,2),(281,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime281,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime2427961 : Nat.Prime 2427961 := 
  FinitePrimeCertificates.certify 2427961 11 22 [(2,3),(3,1),(5,1),(20233,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime5,⟨prime20233,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime120099383 : Nat.Prime 120099383 := 
  FinitePrimeCertificates.certify 120099383 5 27 [(2,1),(13,1),(29,1),(47,1),(3389,1)] ⟨RepeatedTracePrimes.prime2,⟨RepeatedTracePrimes.prime13,⟨RepeatedTracePrimes.prime29,⟨RepeatedTracePrimes.prime47,⟨FiniteAxisPrimes.prime3389,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime1379871354584072075813 : Nat.Prime 1379871354584072075813 := 
  FinitePrimeCertificates.certify 1379871354584072075813 2 71 [(2,2),(1183031,1),(2427961,1),(120099383,1)] ⟨RepeatedTracePrimes.prime2,⟨prime1183031,⟨prime2427961,⟨prime120099383,trivial⟩⟩⟩⟩ (by decide +kernel)

private def rows25 : List (List ℕ) := [
  [3,11,3],
  [251,7,4051,1013,13,7]]

private theorem valid25 : Valid 25 rows25 := by
  apply valid_cons (row:=[3,11,3]) ⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime11,⟨RepeatedTracePrimes.prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,4051,1013,13,7]) ⟨RepeatedTracePrimes.prime251,⟨RepeatedTracePrimes.prime7,⟨RepeatedTracePrimes.prime4051,⟨RepeatedTracePrimes.prime1013,⟨RepeatedTracePrimes.prime13,⟨RepeatedTracePrimes.prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]

theorem at_25 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rem : n.factorization 2 % 50 = 25) : 2 ≤ (oddRepeated n).card :=
  lower h (by decide : 2 ≤ 25) rfl rem rows25 valid25
    (by decide +kernel : cover 1 rows25 [] = true)

private def rows125 : List (List ℕ) := [
  [3,11,3],
  [251,7,4051,1013,13,7],
  [4051,1013,13,13],
  [11,229668251,11],
  [251,7,229668251,1739911,217489,7],
  [11,5519485418336288303251,1379871354584072075813,11],
  [3,251,3],
  [3,4051,1013,3],
  [3,229668251,3]]

private theorem valid125 : Valid 125 rows125 := by
  apply valid_cons (row:=[3,11,3]) ⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime11,⟨RepeatedTracePrimes.prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,4051,1013,13,7]) ⟨RepeatedTracePrimes.prime251,⟨RepeatedTracePrimes.prime7,⟨RepeatedTracePrimes.prime4051,⟨RepeatedTracePrimes.prime1013,⟨RepeatedTracePrimes.prime13,⟨RepeatedTracePrimes.prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4051,1013,13,13]) ⟨RepeatedTracePrimes.prime4051,⟨RepeatedTracePrimes.prime1013,⟨RepeatedTracePrimes.prime13,⟨RepeatedTracePrimes.prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,229668251,11]) ⟨RepeatedTracePrimes.prime11,⟨prime229668251,⟨RepeatedTracePrimes.prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,229668251,1739911,217489,7]) ⟨RepeatedTracePrimes.prime251,⟨RepeatedTracePrimes.prime7,⟨prime229668251,⟨prime1739911,⟨prime217489,⟨RepeatedTracePrimes.prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,5519485418336288303251,1379871354584072075813,11]) ⟨RepeatedTracePrimes.prime11,⟨prime5519485418336288303251,⟨prime1379871354584072075813,⟨RepeatedTracePrimes.prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,251,3]) ⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime251,⟨RepeatedTracePrimes.prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,4051,1013,3]) ⟨RepeatedTracePrimes.prime3,⟨RepeatedTracePrimes.prime4051,⟨RepeatedTracePrimes.prime1013,⟨RepeatedTracePrimes.prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,229668251,3]) ⟨RepeatedTracePrimes.prime3,⟨prime229668251,⟨RepeatedTracePrimes.prime3,trivial⟩⟩⟩ (by decide +kernel)
  simp [Valid]

theorem at_125 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rem : n.factorization 2 % 250 = 125) : 4 ≤ (oddRepeated n).card :=
  lower h (by decide : 2 ≤ 125) rfl rem rows125 valid125
    (by decide +kernel : cover 3 rows125 [] = true)

end FivePowerSquareObstruction
#print axioms FivePowerSquareObstruction.at_25
#print axioms FivePowerSquareObstruction.at_125
