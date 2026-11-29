import RepeatedTracePrimes
import RepeatedPrimeTraces

/-! Binary exponent progressions forcing 8 squared odd primes. -/
namespace RepeatedTraces8
open RepeatedPrimeTraces RepeatedTracePrimes
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def rows378 : List (List ℕ) := [[5,109,5],[5,1429,5],[13,1429,13],[13,40388473189,13],[14449,17,17],[5,3,29,3],[5,3,113,3],[5,37,19,5],[5,757,379,5],[29,3,113,3],[109,11,1429,11],[14449,17,3,3],[13,7,279073,139537,7],[29,3,40388473189,310680563,3],[37,19,757,379,19],[109,11,3,113,3],[113,3,1429,11,3],[113,19,757,379,19],[279073,139537,7,9967,7],[1429,11,3,14449,17,3],[13,246241,123121,61561,30781,15391,13],[37,246241,123121,61561,30781,15391,37]]
theorem valid378 : Valid 378 rows378 := by
  apply valid_cons (row:=[5,109,5]) ⟨prime5,⟨prime109,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,1429,5]) ⟨prime5,⟨prime1429,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,1429,13]) ⟨prime13,⟨prime1429,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,40388473189,13]) ⟨prime13,⟨prime40388473189,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[14449,17,17]) ⟨prime14449,⟨prime17,⟨prime17,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,37,19,5]) ⟨prime5,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,757,379,5]) ⟨prime5,⟨prime757,⟨prime379,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,1429,11]) ⟨prime109,⟨prime11,⟨prime1429,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[14449,17,3,3]) ⟨prime14449,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,279073,139537,7]) ⟨prime13,⟨prime7,⟨prime279073,⟨prime139537,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,40388473189,310680563,3]) ⟨prime29,⟨prime3,⟨prime40388473189,⟨prime310680563,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37,19,757,379,19]) ⟨prime37,⟨prime19,⟨prime757,⟨prime379,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,3,113,3]) ⟨prime109,⟨prime11,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,1429,11,3]) ⟨prime113,⟨prime3,⟨prime1429,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,19,757,379,19]) ⟨prime113,⟨prime19,⟨prime757,⟨prime379,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[279073,139537,7,9967,7]) ⟨prime279073,⟨prime139537,⟨prime7,⟨prime9967,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1429,11,3,14449,17,3]) ⟨prime1429,⟨prime11,⟨prime3,⟨prime14449,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,246241,123121,61561,30781,15391,13]) ⟨prime13,⟨prime246241,⟨prime123121,⟨prime61561,⟨prime30781,⟨prime15391,⟨prime13,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37,246241,123121,61561,30781,15391,37]) ⟨prime37,⟨prime246241,⟨prime123121,⟨prime61561,⟨prime30781,⟨prime15391,⟨prime37,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound378 : Holds (378,8) := by
  intro n h rem
  exact lower h (by decide : 2≤378) rfl rem rows378 valid378 (by decide +kernel : cover 7 rows378 []=true)

def entries : List Entry := [(378,8)]
theorem checked : Verified entries :=
  ⟨bound378,trivial⟩
end RepeatedTraces8
#print axioms RepeatedTraces8.checked
