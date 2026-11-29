import RepeatedTracePrimes
import RepeatedPrimeTraces

/-! Binary exponent progressions forcing 4 squared odd primes. -/
namespace RepeatedTraces4
open RepeatedPrimeTraces RepeatedTracePrimes
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def rows42 : List (List ℕ) := [[5,29,5],[5,1429,5],[5,14449,5],[13,1429,13],[14449,17,17],[5,3,29,3],[5,3,113,3],[29,3,113,3],[113,3,1429,11,3],[113,3,14449,17,3]]
theorem valid42 : Valid 42 rows42 := by
  apply valid_cons (row:=[5,29,5]) ⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,1429,5]) ⟨prime5,⟨prime1429,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,14449,5]) ⟨prime5,⟨prime14449,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,1429,13]) ⟨prime13,⟨prime1429,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[14449,17,17]) ⟨prime14449,⟨prime17,⟨prime17,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,1429,11,3]) ⟨prime113,⟨prime3,⟨prime1429,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,14449,17,3]) ⟨prime113,⟨prime3,⟨prime14449,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound42 : Holds (42,4) := by
  intro n h rem
  exact lower h (by decide : 2≤42) rfl rem rows42 valid42 (by decide +kernel : cover 3 rows42 []=true)

def rows46 : List (List ℕ) := [[1013,13,13],[5,3,1013,3],[5,3,30269,3],[5,277,139,5],[5,1657,829,5],[1013,3,30269,3],[30269,3,1009,101,3],[1657,829,83,3,30269,3],[277,139,7,1657,829,83,7]]
theorem valid46 : Valid 46 rows46 := by
  apply valid_cons (row:=[1013,13,13]) ⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,1013,3]) ⟨prime5,⟨prime3,⟨prime1013,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,30269,3]) ⟨prime5,⟨prime3,⟨prime30269,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,277,139,5]) ⟨prime5,⟨prime277,⟨prime139,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,1657,829,5]) ⟨prime5,⟨prime1657,⟨prime829,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1013,3,30269,3]) ⟨prime1013,⟨prime3,⟨prime30269,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[30269,3,1009,101,3]) ⟨prime30269,⟨prime3,⟨prime1009,⟨prime101,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1657,829,83,3,30269,3]) ⟨prime1657,⟨prime829,⟨prime83,⟨prime3,⟨prime30269,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[277,139,7,1657,829,83,7]) ⟨prime277,⟨prime139,⟨prime7,⟨prime1657,⟨prime829,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound46 : Holds (46,4) := by
  intro n h rem
  exact lower h (by decide : 2≤46) rfl rem rows46 valid46 (by decide +kernel : cover 3 rows46 []=true)

def rows51 : List (List ℕ) := [[3,3],[307,11,43691,11],[307,11,2857,1429,11],[2857,1429,5,6529,5],[2857,1429,11,43691,11],[6529,5,653,109,5],[307,7,2857,1429,13,7],[2857,1429,11,6529,653,109,11]]
theorem valid51 : Valid 51 rows51 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[307,11,43691,11]) ⟨prime307,⟨prime11,⟨prime43691,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[307,11,2857,1429,11]) ⟨prime307,⟨prime11,⟨prime2857,⟨prime1429,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2857,1429,5,6529,5]) ⟨prime2857,⟨prime1429,⟨prime5,⟨prime6529,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2857,1429,11,43691,11]) ⟨prime2857,⟨prime1429,⟨prime11,⟨prime43691,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[6529,5,653,109,5]) ⟨prime6529,⟨prime5,⟨prime653,⟨prime109,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[307,7,2857,1429,13,7]) ⟨prime307,⟨prime7,⟨prime2857,⟨prime1429,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2857,1429,11,6529,653,109,11]) ⟨prime2857,⟨prime1429,⟨prime11,⟨prime6529,⟨prime653,⟨prime109,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound51 : Holds (51,4) := by
  intro n h rem
  exact lower h (by decide : 2≤51) rfl rem rows51 valid51 (by decide +kernel : cover 3 rows51 []=true)

def rows60 : List (List ℕ) := [[17,3,3],[241,11,11],[4562284561,11,3,207376571,3],[61681,30841,7,4562284561,207376571,13,7],[61681,30841,2203,19,5,29,5],[4562284561,207376571,3,1329337,664669,5,3],[61681,30841,2203,19,5,3,29,3],[61681,30841,2203,29,3,4562284561,11,3],[61681,30841,2203,29,3,4562284561,207376571,3],[4562284561,207376571,1329337,664669,5,66467,29,5]]
theorem valid60 : Valid 60 rows60 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4562284561,11,3,207376571,3]) ⟨prime4562284561,⟨prime11,⟨prime3,⟨prime207376571,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,7,4562284561,207376571,13,7]) ⟨prime61681,⟨prime30841,⟨prime7,⟨prime4562284561,⟨prime207376571,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,29,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4562284561,207376571,3,1329337,664669,5,3]) ⟨prime4562284561,⟨prime207376571,⟨prime3,⟨prime1329337,⟨prime664669,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,3,29,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,29,3,4562284561,11,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime29,⟨prime3,⟨prime4562284561,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,29,3,4562284561,207376571,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime29,⟨prime3,⟨prime4562284561,⟨prime207376571,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4562284561,207376571,1329337,664669,5,66467,29,5]) ⟨prime4562284561,⟨prime207376571,⟨prime1329337,⟨prime664669,⟨prime5,⟨prime66467,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound60 : Holds (60,4) := by
  intro n h rem
  exact lower h (by decide : 2≤60) rfl rem rows60 valid60 (by decide +kernel : cover 3 rows60 []=true)

def rows62 : List (List ℕ) := [[5,3,8681,3],[5,3,384773,3],[8681,3,384773,3],[5,3,49477,11,3],[5,3,49477,173,3],[5,5581,2791,349,5],[5,49477,173,29,5],[49477,11,3,173,3],[8681,1447,181,7,13,7],[8681,1447,181,13,49477,13],[5581,2791,349,7,49477,13,7],[5581,2791,349,7,384773,13,7],[5581,2791,349,7,8681,1447,181,7]]
theorem valid62 : Valid 62 rows62 := by
  apply valid_cons (row:=[5,3,8681,3]) ⟨prime5,⟨prime3,⟨prime8681,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,384773,3]) ⟨prime5,⟨prime3,⟨prime384773,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8681,3,384773,3]) ⟨prime8681,⟨prime3,⟨prime384773,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,49477,11,3]) ⟨prime5,⟨prime3,⟨prime49477,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,49477,173,3]) ⟨prime5,⟨prime3,⟨prime49477,⟨prime173,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,5581,2791,349,5]) ⟨prime5,⟨prime5581,⟨prime2791,⟨prime349,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,49477,173,29,5]) ⟨prime5,⟨prime49477,⟨prime173,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[49477,11,3,173,3]) ⟨prime49477,⟨prime11,⟨prime3,⟨prime173,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8681,1447,181,7,13,7]) ⟨prime8681,⟨prime1447,⟨prime181,⟨prime7,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8681,1447,181,13,49477,13]) ⟨prime8681,⟨prime1447,⟨prime181,⟨prime13,⟨prime49477,⟨prime13,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5581,2791,349,7,49477,13,7]) ⟨prime5581,⟨prime2791,⟨prime349,⟨prime7,⟨prime49477,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5581,2791,349,7,384773,13,7]) ⟨prime5581,⟨prime2791,⟨prime349,⟨prime7,⟨prime384773,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5581,2791,349,7,8681,1447,181,7]) ⟨prime5581,⟨prime2791,⟨prime349,⟨prime7,⟨prime8681,⟨prime1447,⟨prime181,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound62 : Holds (62,4) := by
  intro n h rem
  exact lower h (by decide : 2≤62) rfl rem rows62 valid62 (by decide +kernel : cover 3 rows62 []=true)

def rows66 : List (List ℕ) := [[5,397,199,5],[13,7,2113,7],[4327489,432749,577,17,17],[312709,31271,3,4327489,432749,3],[4327489,432749,3,577,17,3],[312709,31271,3,1303,163,41,3],[13,7,312709,31271,1303,163,41,7],[2113,7,312709,31271,1303,163,41,7]]
theorem valid66 : Valid 66 rows66 := by
  apply valid_cons (row:=[5,397,199,5]) ⟨prime5,⟨prime397,⟨prime199,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,2113,7]) ⟨prime13,⟨prime7,⟨prime2113,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4327489,432749,577,17,17]) ⟨prime4327489,⟨prime432749,⟨prime577,⟨prime17,⟨prime17,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[312709,31271,3,4327489,432749,3]) ⟨prime312709,⟨prime31271,⟨prime3,⟨prime4327489,⟨prime432749,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4327489,432749,3,577,17,3]) ⟨prime4327489,⟨prime432749,⟨prime3,⟨prime577,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[312709,31271,3,1303,163,41,3]) ⟨prime312709,⟨prime31271,⟨prime3,⟨prime1303,⟨prime163,⟨prime41,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,312709,31271,1303,163,41,7]) ⟨prime13,⟨prime7,⟨prime312709,⟨prime31271,⟨prime1303,⟨prime163,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2113,7,312709,31271,1303,163,41,7]) ⟨prime2113,⟨prime7,⟨prime312709,⟨prime31271,⟨prime1303,⟨prime163,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound66 : Holds (66,4) := by
  intro n h rem
  exact lower h (by decide : 2≤66) rfl rem rows66 valid66 (by decide +kernel : cover 3 rows66 []=true)

def rows70 : List (List ℕ) := [[5,5],[29,3,41,3],[29,3,113,3],[41,7,7416361,643,7],[29,3,7416361,643,23,3],[41,7,47392381,23696191,13,7],[113,19,7416361,73,37,19]]
theorem valid70 : Valid 70 rows70 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,41,3]) ⟨prime29,⟨prime3,⟨prime41,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,7416361,643,7]) ⟨prime41,⟨prime7,⟨prime7416361,⟨prime643,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,7416361,643,23,3]) ⟨prime29,⟨prime3,⟨prime7416361,⟨prime643,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,47392381,23696191,13,7]) ⟨prime41,⟨prime7,⟨prime47392381,⟨prime23696191,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,19,7416361,73,37,19]) ⟨prime113,⟨prime19,⟨prime7416361,⟨prime73,⟨prime37,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound70 : Holds (70,4) := by
  intro n h rem
  exact lower h (by decide : 2≤70) rfl rem rows70 valid70 (by decide +kernel : cover 3 rows70 []=true)

def rows81 : List (List ℕ) := [[3,3],[19,272010961,91463,37,19],[19,5,87211,21803,79,5],[163,41,7,135433,13,7],[87211,21803,79,5,135433,5209,5],[163,41,7,272010961,91463,103,13,7]]
theorem valid81 : Valid 81 rows81 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,272010961,91463,37,19]) ⟨prime19,⟨prime272010961,⟨prime91463,⟨prime37,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,87211,21803,79,5]) ⟨prime19,⟨prime5,⟨prime87211,⟨prime21803,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[163,41,7,135433,13,7]) ⟨prime163,⟨prime41,⟨prime7,⟨prime135433,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[87211,21803,79,5,135433,5209,5]) ⟨prime87211,⟨prime21803,⟨prime79,⟨prime5,⟨prime135433,⟨prime5209,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[163,41,7,272010961,91463,103,13,7]) ⟨prime163,⟨prime41,⟨prime7,⟨prime272010961,⟨prime91463,⟨prime103,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound81 : Holds (81,4) := by
  intro n h rem
  exact lower h (by decide : 2≤81) rfl rem rows81 valid81 (by decide +kernel : cover 3 rows81 []=true)

def rows84 : List (List ℕ) := [[17,3,3],[241,11,11],[3361,41,41],[15790321,1361,3,227,3],[15790321,5801,967,11,11],[15790321,1361,227,19,88959882481,19]]
theorem valid84 : Valid 84 rows84 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3361,41,41]) ⟨prime3361,⟨prime41,⟨prime41,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,3,227,3]) ⟨prime15790321,⟨prime1361,⟨prime3,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,5801,967,11,11]) ⟨prime15790321,⟨prime5801,⟨prime967,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,227,19,88959882481,19]) ⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime88959882481,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound84 : Holds (84,4) := by
  intro n h rem
  exact lower h (by decide : 2≤84) rfl rem rows84 valid84 (by decide +kernel : cover 3 rows84 []=true)

def rows91 : List (List ℕ) := [[3,224771,3],[3,43,11,3],[3,2731,683,3],[3,1210483,41,3],[43,11,1210483,11],[224771,18731,7,223,7],[2731,683,19,5,25829691707,11269499,5]]
theorem valid91 : Valid 91 rows91 := by
  apply valid_cons (row:=[3,224771,3]) ⟨prime3,⟨prime224771,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,43,11,3]) ⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,2731,683,3]) ⟨prime3,⟨prime2731,⟨prime683,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,1210483,41,3]) ⟨prime3,⟨prime1210483,⟨prime41,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,11,1210483,11]) ⟨prime43,⟨prime11,⟨prime1210483,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[224771,18731,7,223,7]) ⟨prime224771,⟨prime18731,⟨prime7,⟨prime223,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2731,683,19,5,25829691707,11269499,5]) ⟨prime2731,⟨prime683,⟨prime19,⟨prime5,⟨prime25829691707,⟨prime11269499,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound91 : Holds (91,4) := by
  intro n h rem
  exact lower h (by decide : 2≤91) rfl rem rows91 valid91 (by decide +kernel : cover 3 rows91 []=true)

def rows93 : List (List ℕ) := [[3,3],[529510939,5,19597,239,5],[529510939,7,193,97,7],[529510939,7,19597,41,7],[715827883,59,5,3033169,5],[715827883,59,2903110321,1061,59],[715827883,3033169,5,43331,157,79,5],[2903110321,1061,59,5,195443,89,5]]
theorem valid93 : Valid 93 rows93 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[529510939,5,19597,239,5]) ⟨prime529510939,⟨prime5,⟨prime19597,⟨prime239,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[529510939,7,193,97,7]) ⟨prime529510939,⟨prime7,⟨prime193,⟨prime97,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[529510939,7,19597,41,7]) ⟨prime529510939,⟨prime7,⟨prime19597,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[715827883,59,5,3033169,5]) ⟨prime715827883,⟨prime59,⟨prime5,⟨prime3033169,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[715827883,59,2903110321,1061,59]) ⟨prime715827883,⟨prime59,⟨prime2903110321,⟨prime1061,⟨prime59,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[715827883,3033169,5,43331,157,79,5]) ⟨prime715827883,⟨prime3033169,⟨prime5,⟨prime43331,⟨prime157,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2903110321,1061,59,5,195443,89,5]) ⟨prime2903110321,⟨prime1061,⟨prime59,⟨prime5,⟨prime195443,⟨prime89,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound93 : Holds (93,4) := by
  intro n h rem
  exact lower h (by decide : 2≤93) rfl rem rows93 valid93 (by decide +kernel : cover 3 rows93 []=true)

def rows102 : List (List ℕ) := [[5,409,5],[5,13669,5],[953,3,3],[5,3,137,3],[5,3,953,3],[13,7,409,41,7],[13,7,26317,13159,7],[5,3,3061,1531,383,3],[409,41,7,26317,13159,7],[1326700741,433,31,1531987,853,61,31]]
theorem valid102 : Valid 102 rows102 := by
  apply valid_cons (row:=[5,409,5]) ⟨prime5,⟨prime409,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,13669,5]) ⟨prime5,⟨prime13669,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[953,3,3]) ⟨prime953,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,137,3]) ⟨prime5,⟨prime3,⟨prime137,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,953,3]) ⟨prime5,⟨prime3,⟨prime953,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,409,41,7]) ⟨prime13,⟨prime7,⟨prime409,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,26317,13159,7]) ⟨prime13,⟨prime7,⟨prime26317,⟨prime13159,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,3061,1531,383,3]) ⟨prime5,⟨prime3,⟨prime3061,⟨prime1531,⟨prime383,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[409,41,7,26317,13159,7]) ⟨prime409,⟨prime41,⟨prime7,⟨prime26317,⟨prime13159,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1326700741,433,31,1531987,853,61,31]) ⟨prime1326700741,⟨prime433,⟨prime31,⟨prime1531987,⟨prime853,⟨prime61,⟨prime31,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound102 : Holds (102,4) := by
  intro n h rem
  exact lower h (by decide : 2≤102) rfl rem rows102 valid102 (by decide +kernel : cover 3 rows102 []=true)

def rows108 : List (List ℕ) := [[17,3,3],[241,11,11],[433,7,38737,7],[433,31,33975937,31],[38737,2767,173,3,29,3],[38737,2767,173,29,5,33975937,547999,5]]
theorem valid108 : Valid 108 rows108 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,38737,7]) ⟨prime433,⟨prime7,⟨prime38737,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,31,33975937,31]) ⟨prime433,⟨prime31,⟨prime33975937,⟨prime31,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,3,29,3]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,29,5,33975937,547999,5]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime5,⟨prime33975937,⟨prime547999,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound108 : Holds (108,4) := by
  intro n h rem
  exact lower h (by decide : 2≤108) rfl rem rows108 valid108 (by decide +kernel : cover 3 rows108 []=true)

def rows111 : List (List ℕ) := [[3,3],[3331,7,7],[1777,7,3331,7],[1777,7,25781083,7],[3331,17,25781083,920753,17],[17539,5,877,439,5]]
theorem valid111 : Valid 111 rows111 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3331,7,7]) ⟨prime3331,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1777,7,3331,7]) ⟨prime1777,⟨prime7,⟨prime3331,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1777,7,25781083,7]) ⟨prime1777,⟨prime7,⟨prime25781083,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3331,17,25781083,920753,17]) ⟨prime3331,⟨prime17,⟨prime25781083,⟨prime920753,⟨prime17,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17539,5,877,439,5]) ⟨prime17539,⟨prime5,⟨prime877,⟨prime439,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound111 : Holds (111,4) := by
  intro n h rem
  exact lower h (by decide : 2≤111) rfl rem rows111 valid111 (by decide +kernel : cover 3 rows111 []=true)

def rows132 : List (List ℕ) := [[17,3,3],[241,11,11],[353,3,59,3],[7393,3697,43,43],[2931542417,23,367,23]]
theorem valid132 : Valid 132 rows132 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[353,3,59,3]) ⟨prime353,⟨prime3,⟨prime59,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[7393,3697,43,43]) ⟨prime7393,⟨prime3697,⟨prime43,⟨prime43,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2931542417,23,367,23]) ⟨prime2931542417,⟨prime23,⟨prime367,⟨prime23,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound132 : Holds (132,4) := by
  intro n h rem
  exact lower h (by decide : 2≤132) rfl rem rows132 valid132 (by decide +kernel : cover 3 rows132 []=true)

def rows150 : List (List ℕ) := [[5,5],[13,7,41,7],[41,3,101,3],[101,3,17,3],[13,7,1201,601,7],[13,8101,4051,1013,13],[41,7,1201,601,7]]
theorem valid150 : Valid 150 rows150 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,41,7]) ⟨prime13,⟨prime7,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,101,3]) ⟨prime41,⟨prime3,⟨prime101,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[101,3,17,3]) ⟨prime101,⟨prime3,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,1201,601,7]) ⟨prime13,⟨prime7,⟨prime1201,⟨prime601,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,8101,4051,1013,13]) ⟨prime13,⟨prime8101,⟨prime4051,⟨prime1013,⟨prime13,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,1201,601,7]) ⟨prime41,⟨prime7,⟨prime1201,⟨prime601,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound150 : Holds (150,4) := by
  intro n h rem
  exact lower h (by decide : 2≤150) rfl rem rows150 valid150 (by decide +kernel : cover 3 rows150 []=true)

def rows165 : List (List ℕ) := [[3,3],[11,11],[331,83,7,20857,10429,7],[683,19,5,20857,10429,5],[683,19,5,48912491,709,5]]
theorem valid165 : Valid 165 rows165 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,11]) ⟨prime11,⟨prime11,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,20857,10429,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime20857,⟨prime10429,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,20857,10429,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime20857,⟨prime10429,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,48912491,709,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime48912491,⟨prime709,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound165 : Holds (165,4) := by
  intro n h rem
  exact lower h (by decide : 2≤165) rfl rem rows165 valid165 (by decide +kernel : cover 3 rows165 []=true)

def rows171 : List (List ℕ) := [[3,3],[19,19],[571,11,174763,43691,11],[174763,43691,331,160465489,331],[571,13,7,160465489,331,83,7],[571,13,7,174763,43691,331,83,7]]
theorem valid171 : Valid 171 rows171 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,19]) ⟨prime19,⟨prime19,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[571,11,174763,43691,11]) ⟨prime571,⟨prime11,⟨prime174763,⟨prime43691,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[174763,43691,331,160465489,331]) ⟨prime174763,⟨prime43691,⟨prime331,⟨prime160465489,⟨prime331,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[571,13,7,160465489,331,83,7]) ⟨prime571,⟨prime13,⟨prime7,⟨prime160465489,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[571,13,7,174763,43691,331,83,7]) ⟨prime571,⟨prime13,⟨prime7,⟨prime174763,⟨prime43691,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound171 : Holds (171,4) := by
  intro n h rem
  exact lower h (by decide : 2≤171) rfl rem rows171 valid171 (by decide +kernel : cover 3 rows171 []=true)

def rows175 : List (List ℕ) := [[3,11,3],[3,251,3],[43,86171,43],[11,1051,263,11],[4051,1013,13,13],[251,7,4051,1013,13,7]]
theorem valid175 : Valid 175 rows175 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,251,3]) ⟨prime3,⟨prime251,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,86171,43]) ⟨prime43,⟨prime86171,⟨prime43,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,1051,263,11]) ⟨prime11,⟨prime1051,⟨prime263,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4051,1013,13,13]) ⟨prime4051,⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,4051,1013,13,7]) ⟨prime251,⟨prime7,⟨prime4051,⟨prime1013,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound175 : Holds (175,4) := by
  intro n h rem
  exact lower h (by decide : 2≤175) rfl rem rows175 valid175 (by decide +kernel : cover 3 rows175 []=true)

def rows189 : List (List ℕ) := [[3,3],[19,379,19],[19,5,379,5],[19,5,5419,5],[77158673929,13,311,13],[19,5,87211,21803,79,5],[5419,5,87211,21803,79,5]]
theorem valid189 : Valid 189 rows189 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,379,19]) ⟨prime19,⟨prime379,⟨prime19,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,379,5]) ⟨prime19,⟨prime5,⟨prime379,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,5419,5]) ⟨prime19,⟨prime5,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[77158673929,13,311,13]) ⟨prime77158673929,⟨prime13,⟨prime311,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,87211,21803,79,5]) ⟨prime19,⟨prime5,⟨prime87211,⟨prime21803,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5419,5,87211,21803,79,5]) ⟨prime5419,⟨prime5,⟨prime87211,⟨prime21803,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound189 : Holds (189,4) := by
  intro n h rem
  exact lower h (by decide : 2≤189) rfl rem rows189 valid189 (by decide +kernel : cover 3 rows189 []=true)

def rows204 : List (List ℕ) := [[17,17],[17,3,3],[241,11,11],[354689,3,3],[8161,7,354689,7],[8161,53,3,3],[8161,11,3,53,3]]
theorem valid204 : Valid 204 rows204 := by
  apply valid_cons (row:=[17,17]) ⟨prime17,⟨prime17,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[354689,3,3]) ⟨prime354689,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8161,7,354689,7]) ⟨prime8161,⟨prime7,⟨prime354689,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8161,53,3,3]) ⟨prime8161,⟨prime53,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8161,11,3,53,3]) ⟨prime8161,⟨prime11,⟨prime3,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound204 : Holds (204,4) := by
  intro n h rem
  exact lower h (by decide : 2≤204) rfl rem rows204 valid204 (by decide +kernel : cover 3 rows204 []=true)

def rows222 : List (List ℕ) := [[5,149,5],[593,184481113,593],[5,3,149,3],[5,3,593,3],[13,3109,311,13],[149,3,593,3],[5,3,184481113,23,3],[149,3,184481113,23,3]]
theorem valid222 : Valid 222 rows222 := by
  apply valid_cons (row:=[5,149,5]) ⟨prime5,⟨prime149,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[593,184481113,593]) ⟨prime593,⟨prime184481113,⟨prime593,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,149,3]) ⟨prime5,⟨prime3,⟨prime149,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,593,3]) ⟨prime5,⟨prime3,⟨prime593,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,3109,311,13]) ⟨prime13,⟨prime3109,⟨prime311,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[149,3,593,3]) ⟨prime149,⟨prime3,⟨prime593,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,184481113,23,3]) ⟨prime5,⟨prime3,⟨prime184481113,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[149,3,184481113,23,3]) ⟨prime149,⟨prime3,⟨prime184481113,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound222 : Holds (222,4) := by
  intro n h rem
  exact lower h (by decide : 2≤222) rfl rem rows222 valid222 (by decide +kernel : cover 3 rows222 []=true)

def rows225 : List (List ℕ) := [[3,3],[4051,1013,13,13],[19,5,18837001,139,5],[251,7,331,83,7],[251,7,4051,1013,13,7]]
theorem valid225 : Valid 225 rows225 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4051,1013,13,13]) ⟨prime4051,⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,18837001,139,5]) ⟨prime19,⟨prime5,⟨prime18837001,⟨prime139,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,331,83,7]) ⟨prime251,⟨prime7,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,4051,1013,13,7]) ⟨prime251,⟨prime7,⟨prime4051,⟨prime1013,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound225 : Holds (225,4) := by
  intro n h rem
  exact lower h (by decide : 2≤225) rfl rem rows225 valid225 (by decide +kernel : cover 3 rows225 []=true)

def rows260 : List (List ℕ) := [[17,3,3],[17,858001,67,17],[858001,337,13,13],[308761441,11,3,3917,3],[61681,30841,7,308761441,3583,7],[61681,30841,2203,19,858001,19],[308761441,11,3917,653,109,11],[61681,30841,2203,19,5,29,5],[858001,19,5,3,308761441,11,3],[61681,30841,2203,19,5,3,29,3],[61681,30841,2203,29,3,308761441,11,3]]
theorem valid260 : Valid 260 rows260 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17,858001,67,17]) ⟨prime17,⟨prime858001,⟨prime67,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,337,13,13]) ⟨prime858001,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[308761441,11,3,3917,3]) ⟨prime308761441,⟨prime11,⟨prime3,⟨prime3917,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,7,308761441,3583,7]) ⟨prime61681,⟨prime30841,⟨prime7,⟨prime308761441,⟨prime3583,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,858001,19]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime858001,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[308761441,11,3917,653,109,11]) ⟨prime308761441,⟨prime11,⟨prime3917,⟨prime653,⟨prime109,⟨prime11,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,29,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,19,5,3,308761441,11,3]) ⟨prime858001,⟨prime19,⟨prime5,⟨prime3,⟨prime308761441,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,3,29,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,29,3,308761441,11,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime29,⟨prime3,⟨prime308761441,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound260 : Holds (260,4) := by
  intro n h rem
  exact lower h (by decide : 2≤260) rfl rem rows260 valid260 (by decide +kernel : cover 3 rows260 []=true)

def rows275 : List (List ℕ) := [[11,11],[3,11,3],[3,251,3],[4051,1013,13,13],[251,7,4051,1013,13,7],[683,19,5,48912491,709,5]]
theorem valid275 : Valid 275 rows275 := by
  apply valid_cons (row:=[11,11]) ⟨prime11,⟨prime11,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,251,3]) ⟨prime3,⟨prime251,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4051,1013,13,13]) ⟨prime4051,⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,4051,1013,13,7]) ⟨prime251,⟨prime7,⟨prime4051,⟨prime1013,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,48912491,709,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime48912491,⟨prime709,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound275 : Holds (275,4) := by
  intro n h rem
  exact lower h (by decide : 2≤275) rfl rem rows275 valid275 (by decide +kernel : cover 3 rows275 []=true)

def rows280 : List (List ℕ) := [[4481,3,3],[257,3,4481,3],[257,3,43,11,3],[257,43,5153,859,43],[5153,3,859,5,3],[4278255361,2139127681,101,17,10589741,17],[257,43,11,54410972897,9068495483,197,11],[5153,859,5,54410972897,9068495483,19,5]]
theorem valid280 : Valid 280 rows280 := by
  apply valid_cons (row:=[4481,3,3]) ⟨prime4481,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,4481,3]) ⟨prime257,⟨prime3,⟨prime4481,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,5153,859,43]) ⟨prime257,⟨prime43,⟨prime5153,⟨prime859,⟨prime43,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5153,3,859,5,3]) ⟨prime5153,⟨prime3,⟨prime859,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,101,17,10589741,17]) ⟨prime4278255361,⟨prime2139127681,⟨prime101,⟨prime17,⟨prime10589741,⟨prime17,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,11,54410972897,9068495483,197,11]) ⟨prime257,⟨prime43,⟨prime11,⟨prime54410972897,⟨prime9068495483,⟨prime197,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5153,859,5,54410972897,9068495483,19,5]) ⟨prime5153,⟨prime859,⟨prime5,⟨prime54410972897,⟨prime9068495483,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound280 : Holds (280,4) := by
  intro n h rem
  exact lower h (by decide : 2≤280) rfl rem rows280 valid280 (by decide +kernel : cover 3 rows280 []=true)

def rows290 : List (List ℕ) := [[5,5],[41,3,536903681,3],[41,7,17401,7],[17401,11,3,113,3],[41,7,107367629,8501,13,7],[17401,7,107367629,8501,13,7],[17401,11,107367629,8501,109,11],[107367629,3,421,211,53,3]]
theorem valid290 : Valid 290 rows290 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,536903681,3]) ⟨prime41,⟨prime3,⟨prime536903681,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,17401,7]) ⟨prime41,⟨prime7,⟨prime17401,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17401,11,3,113,3]) ⟨prime17401,⟨prime11,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,107367629,8501,13,7]) ⟨prime41,⟨prime7,⟨prime107367629,⟨prime8501,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17401,7,107367629,8501,13,7]) ⟨prime17401,⟨prime7,⟨prime107367629,⟨prime8501,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17401,11,107367629,8501,109,11]) ⟨prime17401,⟨prime11,⟨prime107367629,⟨prime8501,⟨prime109,⟨prime11,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[107367629,3,421,211,53,3]) ⟨prime107367629,⟨prime3,⟨prime421,⟨prime211,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound290 : Holds (290,4) := by
  intro n h rem
  exact lower h (by decide : 2≤290) rfl rem rows290 valid290 (by decide +kernel : cover 3 rows290 []=true)

def rows297 : List (List ℕ) := [[3,3],[19,683,19],[23761,109,109],[5347,7,20857,10429,7]]
theorem valid297 : Valid 297 rows297 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,683,19]) ⟨prime19,⟨prime683,⟨prime19,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[23761,109,109]) ⟨prime23761,⟨prime109,⟨prime109,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5347,7,20857,10429,7]) ⟨prime5347,⟨prime7,⟨prime20857,⟨prime10429,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound297 : Holds (297,4) := by
  intro n h rem
  exact lower h (by decide : 2≤297) rfl rem rows297 valid297 (by decide +kernel : cover 3 rows297 []=true)

def rows312 : List (List ℕ) := [[97,7,7],[673,337,13,13],[257,3,43,11,3],[257,3,4993,227,3],[257,43,11,4993,11],[4993,11,3,227,3]]
theorem valid312 : Valid 312 rows312 := by
  apply valid_cons (row:=[97,7,7]) ⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[673,337,13,13]) ⟨prime673,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,4993,227,3]) ⟨prime257,⟨prime3,⟨prime4993,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,11,4993,11]) ⟨prime257,⟨prime43,⟨prime11,⟨prime4993,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4993,11,3,227,3]) ⟨prime4993,⟨prime11,⟨prime3,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound312 : Holds (312,4) := by
  intro n h rem
  exact lower h (by decide : 2≤312) rfl rem rows312 valid312 (by decide +kernel : cover 3 rows312 []=true)

def rows340 : List (List ℕ) := [[17,17],[17,3,3],[354689,3,3],[1361,3,227,3],[1361,227,19,5,354689,5],[1361,227,19,61681,30841,2203,19],[61681,30841,2203,19,5,29,5],[61681,30841,2203,29,3,354689,3],[61681,30841,2203,29,5,354689,5],[61681,30841,2203,19,5,3,29,3]]
theorem valid340 : Valid 340 rows340 := by
  apply valid_cons (row:=[17,17]) ⟨prime17,⟨prime17,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[354689,3,3]) ⟨prime354689,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1361,3,227,3]) ⟨prime1361,⟨prime3,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1361,227,19,5,354689,5]) ⟨prime1361,⟨prime227,⟨prime19,⟨prime5,⟨prime354689,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1361,227,19,61681,30841,2203,19]) ⟨prime1361,⟨prime227,⟨prime19,⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,29,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,29,3,354689,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime29,⟨prime3,⟨prime354689,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,29,5,354689,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime29,⟨prime5,⟨prime354689,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,3,29,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound340 : Holds (340,4) := by
  intro n h rem
  exact lower h (by decide : 2≤340) rfl rem rows340 valid340 (by decide +kernel : cover 3 rows340 []=true)

def rows345 : List (List ℕ) := [[3,3],[11,2796203,43,11],[139,7,331,83,7],[139,5,691,173,29,5],[691,173,29,5,2796203,5419,5],[691,173,29,5,168749965921,79,5]]
theorem valid345 : Valid 345 rows345 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,2796203,43,11]) ⟨prime11,⟨prime2796203,⟨prime43,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[139,7,331,83,7]) ⟨prime139,⟨prime7,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[139,5,691,173,29,5]) ⟨prime139,⟨prime5,⟨prime691,⟨prime173,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[691,173,29,5,2796203,5419,5]) ⟨prime691,⟨prime173,⟨prime29,⟨prime5,⟨prime2796203,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[691,173,29,5,168749965921,79,5]) ⟨prime691,⟨prime173,⟨prime29,⟨prime5,⟨prime168749965921,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound345 : Holds (345,4) := by
  intro n h rem
  exact lower h (by decide : 2≤345) rfl rem rows345 valid345 (by decide +kernel : cover 3 rows345 []=true)

def rows354 : List (List ℕ) := [[5,709,5],[13,12037,13],[5,3,1181,3],[13,7,3541,7],[709,71,3,3],[5,3,3541,11,3],[1181,197,11,3541,11]]
theorem valid354 : Valid 354 rows354 := by
  apply valid_cons (row:=[5,709,5]) ⟨prime5,⟨prime709,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,12037,13]) ⟨prime13,⟨prime12037,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,1181,3]) ⟨prime5,⟨prime3,⟨prime1181,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,3541,7]) ⟨prime13,⟨prime7,⟨prime3541,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[709,71,3,3]) ⟨prime709,⟨prime71,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,3541,11,3]) ⟨prime5,⟨prime3,⟨prime3541,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1181,197,11,3541,11]) ⟨prime1181,⟨prime197,⟨prime11,⟨prime3541,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound354 : Holds (354,4) := by
  intro n h rem
  exact lower h (by decide : 2≤354) rfl rem rows354 valid354 (by decide +kernel : cover 3 rows354 []=true)

def rows364 : List (List ℕ) := [[17,3,3],[17,858001,67,17],[858001,337,13,13],[15790321,1361,3,227,3],[15790321,5801,967,11,11],[308761441,11,3,3917,3],[858001,19,15790321,1361,227,19],[15790321,5801,3,967,11,3],[308761441,11,3917,653,109,11],[858001,19,5,3,15790321,1361,3],[858001,19,5,3,308761441,11,3],[15790321,1361,227,19,5,308761441,3917,653,109,5]]
theorem valid364 : Valid 364 rows364 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17,858001,67,17]) ⟨prime17,⟨prime858001,⟨prime67,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,337,13,13]) ⟨prime858001,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,3,227,3]) ⟨prime15790321,⟨prime1361,⟨prime3,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,5801,967,11,11]) ⟨prime15790321,⟨prime5801,⟨prime967,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[308761441,11,3,3917,3]) ⟨prime308761441,⟨prime11,⟨prime3,⟨prime3917,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,19,15790321,1361,227,19]) ⟨prime858001,⟨prime19,⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,5801,3,967,11,3]) ⟨prime15790321,⟨prime5801,⟨prime3,⟨prime967,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[308761441,11,3917,653,109,11]) ⟨prime308761441,⟨prime11,⟨prime3917,⟨prime653,⟨prime109,⟨prime11,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,19,5,3,15790321,1361,3]) ⟨prime858001,⟨prime19,⟨prime5,⟨prime3,⟨prime15790321,⟨prime1361,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,19,5,3,308761441,11,3]) ⟨prime858001,⟨prime19,⟨prime5,⟨prime3,⟨prime308761441,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,227,19,5,308761441,3917,653,109,5]) ⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime5,⟨prime308761441,⟨prime3917,⟨prime653,⟨prime109,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound364 : Holds (364,4) := by
  intro n h rem
  exact lower h (by decide : 2≤364) rfl rem rows364 valid364 (by decide +kernel : cover 3 rows364 []=true)

def rows369 : List (List ℕ) := [[3,3],[19,5,739,5],[19,739,37,19],[83,7,18451,7],[19,5,8831418697,252283,59,5],[739,5,8831418697,252283,59,5]]
theorem valid369 : Valid 369 rows369 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,739,5]) ⟨prime19,⟨prime5,⟨prime739,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,739,37,19]) ⟨prime19,⟨prime739,⟨prime37,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[83,7,18451,7]) ⟨prime83,⟨prime7,⟨prime18451,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,8831418697,252283,59,5]) ⟨prime19,⟨prime5,⟨prime8831418697,⟨prime252283,⟨prime59,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[739,5,8831418697,252283,59,5]) ⟨prime739,⟨prime5,⟨prime8831418697,⟨prime252283,⟨prime59,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound369 : Holds (369,4) := by
  intro n h rem
  exact lower h (by decide : 2≤369) rfl rem rows369 valid369 (by decide +kernel : cover 3 rows369 []=true)

def rows370 : List (List ℕ) := [[5,5],[593,184481113,593],[41,3,149,3],[149,3,593,3],[149,3,184481113,23,3],[41,7,231769777,277,139,7]]
theorem valid370 : Valid 370 rows370 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[593,184481113,593]) ⟨prime593,⟨prime184481113,⟨prime593,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,149,3]) ⟨prime41,⟨prime3,⟨prime149,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[149,3,593,3]) ⟨prime149,⟨prime3,⟨prime593,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[149,3,184481113,23,3]) ⟨prime149,⟨prime3,⟨prime184481113,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,231769777,277,139,7]) ⟨prime41,⟨prime7,⟨prime231769777,⟨prime277,⟨prime139,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound370 : Holds (370,4) := by
  intro n h rem
  exact lower h (by decide : 2≤370) rfl rem rows370 valid370 (by decide +kernel : cover 3 rows370 []=true)

def rows406 : List (List ℕ) := [[29,29],[5,29,5],[5,107367629,5],[5,3,29,3],[5,3,113,3],[5,3,107367629,3],[5,3,536903681,3],[5,113,19,5],[113,3,536903681,3],[107367629,3,421,211,53,3],[107367629,8501,13,7,536903681,7]]
theorem valid406 : Valid 406 rows406 := by
  apply valid_cons (row:=[29,29]) ⟨prime29,⟨prime29,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,29,5]) ⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,107367629,5]) ⟨prime5,⟨prime107367629,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,107367629,3]) ⟨prime5,⟨prime3,⟨prime107367629,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,536903681,3]) ⟨prime5,⟨prime3,⟨prime536903681,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,113,19,5]) ⟨prime5,⟨prime113,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,536903681,3]) ⟨prime113,⟨prime3,⟨prime536903681,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[107367629,3,421,211,53,3]) ⟨prime107367629,⟨prime3,⟨prime421,⟨prime211,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[107367629,8501,13,7,536903681,7]) ⟨prime107367629,⟨prime8501,⟨prime13,⟨prime7,⟨prime536903681,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound406 : Holds (406,4) := by
  intro n h rem
  exact lower h (by decide : 2≤406) rfl rem rows406 valid406 (by decide +kernel : cover 3 rows406 []=true)

def rows418 : List (List ℕ) := [[5,229,5],[229,457,229],[5,397,199,5],[2113,7,6689,223,7],[6689,3,525313,262657,11,3],[525313,262657,11,3,11939,3]]
theorem valid418 : Valid 418 rows418 := by
  apply valid_cons (row:=[5,229,5]) ⟨prime5,⟨prime229,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[229,457,229]) ⟨prime229,⟨prime457,⟨prime229,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,397,199,5]) ⟨prime5,⟨prime397,⟨prime199,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2113,7,6689,223,7]) ⟨prime2113,⟨prime7,⟨prime6689,⟨prime223,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[6689,3,525313,262657,11,3]) ⟨prime6689,⟨prime3,⟨prime525313,⟨prime262657,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[525313,262657,11,3,11939,3]) ⟨prime525313,⟨prime262657,⟨prime11,⟨prime3,⟨prime11939,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound418 : Holds (418,4) := by
  intro n h rem
  exact lower h (by decide : 2≤418) rfl rem rows418 valid418 (by decide +kernel : cover 3 rows418 []=true)

def rows429 : List (List ℕ) := [[3,3],[683,2731,683],[683,19,5,859,5],[859,5,20857,10429,5],[859,5,22366891,10039,5],[2003,167,7,20857,10429,7]]
theorem valid429 : Valid 429 rows429 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,2731,683]) ⟨prime683,⟨prime2731,⟨prime683,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,859,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime859,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[859,5,20857,10429,5]) ⟨prime859,⟨prime5,⟨prime20857,⟨prime10429,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[859,5,22366891,10039,5]) ⟨prime859,⟨prime5,⟨prime22366891,⟨prime10039,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2003,167,7,20857,10429,7]) ⟨prime2003,⟨prime167,⟨prime7,⟨prime20857,⟨prime10429,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound429 : Holds (429,4) := by
  intro n h rem
  exact lower h (by decide : 2≤429) rfl rem rows429 valid429 (by decide +kernel : cover 3 rows429 []=true)

def rows456 : List (List ℕ) := [[97,7,7],[673,337,13,13],[257,3,43,11,3],[257,3,27361,13681,6841,311,3],[257,43,11,27361,13681,6841,11],[27361,13681,6841,11,3,311,3]]
theorem valid456 : Valid 456 rows456 := by
  apply valid_cons (row:=[97,7,7]) ⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[673,337,13,13]) ⟨prime673,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,27361,13681,6841,311,3]) ⟨prime257,⟨prime3,⟨prime27361,⟨prime13681,⟨prime6841,⟨prime311,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,11,27361,13681,6841,11]) ⟨prime257,⟨prime43,⟨prime11,⟨prime27361,⟨prime13681,⟨prime6841,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[27361,13681,6841,11,3,311,3]) ⟨prime27361,⟨prime13681,⟨prime6841,⟨prime11,⟨prime3,⟨prime311,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound456 : Holds (456,4) := by
  intro n h rem
  exact lower h (by decide : 2≤456) rfl rem rows456 valid456 (by decide +kernel : cover 3 rows456 []=true)

def rows475 : List (List ℕ) := [[3,11,3],[3,251,3],[11,174763,43691,11],[251,7,2281,7],[4051,1013,13,13],[2281,7,163,41,7],[251,7,4051,1013,13,7]]
theorem valid475 : Valid 475 rows475 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,251,3]) ⟨prime3,⟨prime251,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,174763,43691,11]) ⟨prime11,⟨prime174763,⟨prime43691,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,2281,7]) ⟨prime251,⟨prime7,⟨prime2281,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4051,1013,13,13]) ⟨prime4051,⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2281,7,163,41,7]) ⟨prime2281,⟨prime7,⟨prime163,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,4051,1013,13,7]) ⟨prime251,⟨prime7,⟨prime4051,⟨prime1013,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound475 : Holds (475,4) := by
  intro n h rem
  exact lower h (by decide : 2≤475) rfl rem rows475 valid475 (by decide +kernel : cover 3 rows475 []=true)

def rows483 : List (List ℕ) := [[3,3],[43,2796203,43],[5419,2796203,5419],[139,5,5419,5],[139,5,168749965921,79,5],[5419,5,168749965921,79,5],[43,11,168749965921,1068037759,131,11]]
theorem valid483 : Valid 483 rows483 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,2796203,43]) ⟨prime43,⟨prime2796203,⟨prime43,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5419,2796203,5419]) ⟨prime5419,⟨prime2796203,⟨prime5419,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[139,5,5419,5]) ⟨prime139,⟨prime5,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[139,5,168749965921,79,5]) ⟨prime139,⟨prime5,⟨prime168749965921,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5419,5,168749965921,79,5]) ⟨prime5419,⟨prime5,⟨prime168749965921,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,11,168749965921,1068037759,131,11]) ⟨prime43,⟨prime11,⟨prime168749965921,⟨prime1068037759,⟨prime131,⟨prime11,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound483 : Holds (483,4) := by
  intro n h rem
  exact lower h (by decide : 2≤483) rfl rem rows483 valid483 (by decide +kernel : cover 3 rows483 []=true)

def entries : List Entry := [(42,4),(46,4),(51,4),(60,4),(62,4),(66,4),(70,4),(81,4),(84,4),(91,4),(93,4),(102,4),(108,4),(111,4),(132,4),(150,4),(165,4),(171,4),(175,4),(189,4),(204,4),(222,4),(225,4),(260,4),(275,4),(280,4),(290,4),(297,4),(312,4),(340,4),(345,4),(354,4),(364,4),(369,4),(370,4),(406,4),(418,4),(429,4),(456,4),(475,4),(483,4)]
theorem checked : Verified entries :=
  ⟨bound42,⟨bound46,⟨bound51,⟨bound60,⟨bound62,⟨bound66,⟨bound70,⟨bound81,⟨bound84,⟨bound91,⟨bound93,⟨bound102,⟨bound108,⟨bound111,⟨bound132,⟨bound150,⟨bound165,⟨bound171,⟨bound175,⟨bound189,⟨bound204,⟨bound222,⟨bound225,⟨bound260,⟨bound275,⟨bound280,⟨bound290,⟨bound297,⟨bound312,⟨bound340,⟨bound345,⟨bound354,⟨bound364,⟨bound369,⟨bound370,⟨bound406,⟨bound418,⟨bound429,⟨bound456,⟨bound475,⟨bound483,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end RepeatedTraces4
#print axioms RepeatedTraces4.checked
