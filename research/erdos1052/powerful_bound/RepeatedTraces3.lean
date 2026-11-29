import RepeatedTracePrimes
import RepeatedPrimeTraces

/-! Binary exponent progressions forcing 3 squared odd primes. -/
namespace RepeatedTraces3
open RepeatedPrimeTraces RepeatedTracePrimes
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def rows24 : List (List ℕ) := [[97,7,7],[673,337,13,13],[257,3,43,11,3]]
theorem valid24 : Valid 24 rows24 := by
  apply valid_cons (row:=[97,7,7]) ⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[673,337,13,13]) ⟨prime673,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound24 : Holds (24,3) := by
  intro n h rem
  exact lower h (by decide : 2≤24) rfl rem rows24 valid24 (by decide +kernel : cover 2 rows24 []=true)

def rows30 : List (List ℕ) := [[5,5],[13,7,41,7],[13,7,1321,661,331,83,7],[41,3,1321,661,331,83,3]]
theorem valid30 : Valid 30 rows30 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,41,7]) ⟨prime13,⟨prime7,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,1321,661,331,83,7]) ⟨prime13,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,1321,661,331,83,3]) ⟨prime41,⟨prime3,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound30 : Holds (30,3) := by
  intro n h rem
  exact lower h (by decide : 2≤30) rfl rem rows30 valid30 (by decide +kernel : cover 2 rows30 []=true)

def rows36 : List (List ℕ) := [[17,3,3],[241,11,11],[433,7,38737,7]]
theorem valid36 : Valid 36 rows36 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,38737,7]) ⟨prime433,⟨prime7,⟨prime38737,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound36 : Holds (36,3) := by
  intro n h rem
  exact lower h (by decide : 2≤36) rfl rem rows36 valid36 (by decide +kernel : cover 2 rows36 []=true)

def rows50 : List (List ℕ) := [[5,5],[41,3,101,3],[101,3,17,3],[41,7,8101,4051,1013,13,7]]
theorem valid50 : Valid 50 rows50 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,101,3]) ⟨prime41,⟨prime3,⟨prime101,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[101,3,17,3]) ⟨prime101,⟨prime3,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,8101,4051,1013,13,7]) ⟨prime41,⟨prime7,⟨prime8101,⟨prime4051,⟨prime1013,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound50 : Holds (50,3) := by
  intro n h rem
  exact lower h (by decide : 2≤50) rfl rem rows50 valid50 (by decide +kernel : cover 2 rows50 []=true)

def rows52 : List (List ℕ) := [[17,3,3],[17,858001,67,17],[858001,337,13,13],[308761441,11,3,3917,3],[308761441,11,3917,653,109,11],[858001,19,5,3,308761441,11,3]]
theorem valid52 : Valid 52 rows52 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17,858001,67,17]) ⟨prime17,⟨prime858001,⟨prime67,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,337,13,13]) ⟨prime858001,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[308761441,11,3,3917,3]) ⟨prime308761441,⟨prime11,⟨prime3,⟨prime3917,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[308761441,11,3917,653,109,11]) ⟨prime308761441,⟨prime11,⟨prime3917,⟨prime653,⟨prime109,⟨prime11,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,19,5,3,308761441,11,3]) ⟨prime858001,⟨prime19,⟨prime5,⟨prime3,⟨prime308761441,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound52 : Holds (52,3) := by
  intro n h rem
  exact lower h (by decide : 2≤52) rfl rem rows52 valid52 (by decide +kernel : cover 2 rows52 []=true)

def rows54 : List (List ℕ) := [[5,109,5],[5,37,19,5],[13,7,279073,139537,7],[13,246241,123121,61561,30781,15391,13],[37,246241,123121,61561,30781,15391,37]]
theorem valid54 : Valid 54 rows54 := by
  apply valid_cons (row:=[5,109,5]) ⟨prime5,⟨prime109,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,37,19,5]) ⟨prime5,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,279073,139537,7]) ⟨prime13,⟨prime7,⟨prime279073,⟨prime139537,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,246241,123121,61561,30781,15391,13]) ⟨prime13,⟨prime246241,⟨prime123121,⟨prime61561,⟨prime30781,⟨prime15391,⟨prime13,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37,246241,123121,61561,30781,15391,37]) ⟨prime37,⟨prime246241,⟨prime123121,⟨prime61561,⟨prime30781,⟨prime15391,⟨prime37,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound54 : Holds (54,3) := by
  intro n h rem
  exact lower h (by decide : 2≤54) rfl rem rows54 valid54 (by decide +kernel : cover 2 rows54 []=true)

def rows55 : List (List ℕ) := [[11,11],[3,11,3],[3,683,3],[3,2971,743,3],[683,19,5,48912491,709,5]]
theorem valid55 : Valid 55 rows55 := by
  apply valid_cons (row:=[11,11]) ⟨prime11,⟨prime11,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,683,3]) ⟨prime3,⟨prime683,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,2971,743,3]) ⟨prime3,⟨prime2971,⟨prime743,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,48912491,709,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime48912491,⟨prime709,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound55 : Holds (55,3) := by
  intro n h rem
  exact lower h (by decide : 2≤55) rfl rem rows55 valid55 (by decide +kernel : cover 2 rows55 []=true)

def rows56 : List (List ℕ) := [[257,3,5153,3],[257,3,54410972897,3],[54410972897,3,9068495483,3],[257,3,43,11,3],[257,43,5153,859,43],[5153,3,859,5,3],[257,43,11,54410972897,9068495483,197,11],[5153,859,5,54410972897,9068495483,19,5]]
theorem valid56 : Valid 56 rows56 := by
  apply valid_cons (row:=[257,3,5153,3]) ⟨prime257,⟨prime3,⟨prime5153,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,54410972897,3]) ⟨prime257,⟨prime3,⟨prime54410972897,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[54410972897,3,9068495483,3]) ⟨prime54410972897,⟨prime3,⟨prime9068495483,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,5153,859,43]) ⟨prime257,⟨prime43,⟨prime5153,⟨prime859,⟨prime43,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5153,3,859,5,3]) ⟨prime5153,⟨prime3,⟨prime859,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,11,54410972897,9068495483,197,11]) ⟨prime257,⟨prime43,⟨prime11,⟨prime54410972897,⟨prime9068495483,⟨prime197,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5153,859,5,54410972897,9068495483,19,5]) ⟨prime5153,⟨prime859,⟨prime5,⟨prime54410972897,⟨prime9068495483,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound56 : Holds (56,3) := by
  intro n h rem
  exact lower h (by decide : 2≤56) rfl rem rows56 valid56 (by decide +kernel : cover 2 rows56 []=true)

def rows57 : List (List ℕ) := [[3,3],[571,11,174763,43691,11],[174763,43691,331,160465489,331],[571,13,7,160465489,331,83,7],[571,13,7,174763,43691,331,83,7]]
theorem valid57 : Valid 57 rows57 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[571,11,174763,43691,11]) ⟨prime571,⟨prime11,⟨prime174763,⟨prime43691,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[174763,43691,331,160465489,331]) ⟨prime174763,⟨prime43691,⟨prime331,⟨prime160465489,⟨prime331,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[571,13,7,160465489,331,83,7]) ⟨prime571,⟨prime13,⟨prime7,⟨prime160465489,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[571,13,7,174763,43691,331,83,7]) ⟨prime571,⟨prime13,⟨prime7,⟨prime174763,⟨prime43691,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound57 : Holds (57,3) := by
  intro n h rem
  exact lower h (by decide : 2≤57) rfl rem rows57 valid57 (by decide +kernel : cover 2 rows57 []=true)

def rows59 : List (List ℕ) := [[3,1824726041,3],[3,37171,9293,3],[3,2833,109,5,3],[37171,9293,1549,5,5],[2833,13,1824726041,8387,233,13]]
theorem valid59 : Valid 59 rows59 := by
  apply valid_cons (row:=[3,1824726041,3]) ⟨prime3,⟨prime1824726041,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,37171,9293,3]) ⟨prime3,⟨prime37171,⟨prime9293,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,2833,109,5,3]) ⟨prime3,⟨prime2833,⟨prime109,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37171,9293,1549,5,5]) ⟨prime37171,⟨prime9293,⟨prime1549,⟨prime5,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2833,13,1824726041,8387,233,13]) ⟨prime2833,⟨prime13,⟨prime1824726041,⟨prime8387,⟨prime233,⟨prime13,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound59 : Holds (59,3) := by
  intro n h rem
  exact lower h (by decide : 2≤59) rfl rem rows59 valid59 (by decide +kernel : cover 2 rows59 []=true)

def rows63 : List (List ℕ) := [[3,3],[19,5,5419,5],[19,5,77158673929,5],[5419,5,77158673929,5],[77158673929,13,311,13]]
theorem valid63 : Valid 63 rows63 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,5419,5]) ⟨prime19,⟨prime5,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,77158673929,5]) ⟨prime19,⟨prime5,⟨prime77158673929,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5419,5,77158673929,5]) ⟨prime5419,⟨prime5,⟨prime77158673929,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[77158673929,13,311,13]) ⟨prime77158673929,⟨prime13,⟨prime311,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound63 : Holds (63,3) := by
  intro n h rem
  exact lower h (by decide : 2≤63) rfl rem rows63 valid63 (by decide +kernel : cover 2 rows63 []=true)

def rows65 : List (List ℕ) := [[3,11,3],[3,131,3],[11,131,11],[2731,683,19,5,409891,14639,5]]
theorem valid65 : Valid 65 rows65 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,131,3]) ⟨prime3,⟨prime131,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,131,11]) ⟨prime11,⟨prime131,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2731,683,19,5,409891,14639,5]) ⟨prime2731,⟨prime683,⟨prime19,⟨prime5,⟨prime409891,⟨prime14639,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound65 : Holds (65,3) := by
  intro n h rem
  exact lower h (by decide : 2≤65) rfl rem rows65 valid65 (by decide +kernel : cover 2 rows65 []=true)

def rows69 : List (List ℕ) := [[3,3],[139,5,2796203,5419,5],[139,5,168749965921,79,5],[2796203,5419,5,168749965921,79,5],[2796203,43,11,168749965921,1068037759,131,11]]
theorem valid69 : Valid 69 rows69 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[139,5,2796203,5419,5]) ⟨prime139,⟨prime5,⟨prime2796203,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[139,5,168749965921,79,5]) ⟨prime139,⟨prime5,⟨prime168749965921,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2796203,5419,5,168749965921,79,5]) ⟨prime2796203,⟨prime5419,⟨prime5,⟨prime168749965921,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2796203,43,11,168749965921,1068037759,131,11]) ⟨prime2796203,⟨prime43,⟨prime11,⟨prime168749965921,⟨prime1068037759,⟨prime131,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound69 : Holds (69,3) := by
  intro n h rem
  exact lower h (by decide : 2≤69) rfl rem rows69 valid69 (by decide +kernel : cover 2 rows69 []=true)

def rows74 : List (List ℕ) := [[5,149,5],[593,184481113,593],[5,3,149,3],[5,3,593,3],[149,3,593,3],[5,3,184481113,23,3],[149,3,184481113,23,3]]
theorem valid74 : Valid 74 rows74 := by
  apply valid_cons (row:=[5,149,5]) ⟨prime5,⟨prime149,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[593,184481113,593]) ⟨prime593,⟨prime184481113,⟨prime593,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,149,3]) ⟨prime5,⟨prime3,⟨prime149,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,593,3]) ⟨prime5,⟨prime3,⟨prime593,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[149,3,593,3]) ⟨prime149,⟨prime3,⟨prime593,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,184481113,23,3]) ⟨prime5,⟨prime3,⟨prime184481113,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[149,3,184481113,23,3]) ⟨prime149,⟨prime3,⟨prime184481113,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound74 : Holds (74,3) := by
  intro n h rem
  exact lower h (by decide : 2≤74) rfl rem rows74 valid74 (by decide +kernel : cover 2 rows74 []=true)

def rows75 : List (List ℕ) := [[3,3],[4051,1013,13,13],[251,7,331,83,7],[251,7,4051,1013,13,7],[331,83,7,4051,1013,13,7]]
theorem valid75 : Valid 75 rows75 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4051,1013,13,13]) ⟨prime4051,⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,331,83,7]) ⟨prime251,⟨prime7,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,4051,1013,13,7]) ⟨prime251,⟨prime7,⟨prime4051,⟨prime1013,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,4051,1013,13,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime4051,⟨prime1013,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound75 : Holds (75,3) := by
  intro n h rem
  exact lower h (by decide : 2≤75) rfl rem rows75 valid75 (by decide +kernel : cover 2 rows75 []=true)

def rows77 : List (List ℕ) := [[3,617,3],[3,683,3],[3,43,11,3],[617,103,13,78233,13],[683,19,5,35532364099,5],[683,19,5,78233,59,5]]
theorem valid77 : Valid 77 rows77 := by
  apply valid_cons (row:=[3,617,3]) ⟨prime3,⟨prime617,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,683,3]) ⟨prime3,⟨prime683,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,43,11,3]) ⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[617,103,13,78233,13]) ⟨prime617,⟨prime103,⟨prime13,⟨prime78233,⟨prime13,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,35532364099,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime35532364099,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,78233,59,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime78233,⟨prime59,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound77 : Holds (77,3) := by
  intro n h rem
  exact lower h (by decide : 2≤77) rfl rem rows77 valid77 (by decide +kernel : cover 2 rows77 []=true)

def rows83 : List (List ℕ) := [[3,1163,3],[3,2657,3],[499,5,5],[3,499,5,3],[1163,97,7,7]]
theorem valid83 : Valid 83 rows83 := by
  apply valid_cons (row:=[3,1163,3]) ⟨prime3,⟨prime1163,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,2657,3]) ⟨prime3,⟨prime2657,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[499,5,5]) ⟨prime499,⟨prime5,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,499,5,3]) ⟨prime3,⟨prime499,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1163,97,7,7]) ⟨prime1163,⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound83 : Holds (83,3) := by
  intro n h rem
  exact lower h (by decide : 2≤83) rfl rem rows83 valid83 (by decide +kernel : cover 2 rows83 []=true)

def rows95 : List (List ℕ) := [[3,11,3],[3,174763,43691,3],[11,174763,43691,11],[3,2281,163,41,3],[2281,7,163,41,7]]
theorem valid95 : Valid 95 rows95 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,174763,43691,3]) ⟨prime3,⟨prime174763,⟨prime43691,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,174763,43691,11]) ⟨prime11,⟨prime174763,⟨prime43691,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,2281,163,41,3]) ⟨prime3,⟨prime2281,⟨prime163,⟨prime41,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2281,7,163,41,7]) ⟨prime2281,⟨prime7,⟨prime163,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound95 : Holds (95,3) := by
  intro n h rem
  exact lower h (by decide : 2≤95) rfl rem rows95 valid95 (by decide +kernel : cover 2 rows95 []=true)

def rows99 : List (List ℕ) := [[3,3],[19,683,19],[5347,7,20857,10429,7]]
theorem valid99 : Valid 99 rows99 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,683,19]) ⟨prime19,⟨prime683,⟨prime19,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5347,7,20857,10429,7]) ⟨prime5347,⟨prime7,⟨prime20857,⟨prime10429,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound99 : Holds (99,3) := by
  intro n h rem
  exact lower h (by decide : 2≤99) rfl rem rows99 valid99 (by decide +kernel : cover 2 rows99 []=true)

def rows140 : List (List ℕ) := [[17,3,3],[15790321,1361,3,227,3],[15790321,5801,967,11,11],[61681,30841,2203,19,5,29,5],[61681,30841,2203,19,5,3,29,3],[61681,30841,2203,19,15790321,1361,227,19],[61681,30841,2203,29,3,15790321,1361,3]]
theorem valid140 : Valid 140 rows140 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,3,227,3]) ⟨prime15790321,⟨prime1361,⟨prime3,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,5801,967,11,11]) ⟨prime15790321,⟨prime5801,⟨prime967,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,29,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,3,29,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,15790321,1361,227,19]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,29,3,15790321,1361,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime29,⟨prime3,⟨prime15790321,⟨prime1361,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound140 : Holds (140,3) := by
  intro n h rem
  exact lower h (by decide : 2≤140) rfl rem rows140 valid140 (by decide +kernel : cover 2 rows140 []=true)

def rows144 : List (List ℕ) := [[193,97,7,7],[1153,577,17,17],[1153,577,17,3,3],[6337,3169,5,3,317,3]]
theorem valid144 : Valid 144 rows144 := by
  apply valid_cons (row:=[193,97,7,7]) ⟨prime193,⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1153,577,17,17]) ⟨prime1153,⟨prime577,⟨prime17,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1153,577,17,3,3]) ⟨prime1153,⟨prime577,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[6337,3169,5,3,317,3]) ⟨prime6337,⟨prime3169,⟨prime5,⟨prime3,⟨prime317,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound144 : Holds (144,3) := by
  intro n h rem
  exact lower h (by decide : 2≤144) rfl rem rows144 valid144 (by decide +kernel : cover 2 rows144 []=true)

def rows154 : List (List ℕ) := [[5,3,29,3],[5,3,113,3],[5,397,199,5],[29,3,113,3],[113,19,2113,151,19],[2113,7,8317,4159,13,7]]
theorem valid154 : Valid 154 rows154 := by
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,397,199,5]) ⟨prime5,⟨prime397,⟨prime199,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,19,2113,151,19]) ⟨prime113,⟨prime19,⟨prime2113,⟨prime151,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2113,7,8317,4159,13,7]) ⟨prime2113,⟨prime7,⟨prime8317,⟨prime4159,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound154 : Holds (154,3) := by
  intro n h rem
  exact lower h (by decide : 2≤154) rfl rem rows154 valid154 (by decide +kernel : cover 2 rows154 []=true)

def rows155 : List (List ℕ) := [[3,11,3],[3,715827883,59,3],[715827883,59,5,3033169,5],[11161,5581,2791,349,5,5],[3,11161,5581,2791,349,5,3],[11161,5581,2791,349,7,715827883,3033169,7]]
theorem valid155 : Valid 155 rows155 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,715827883,59,3]) ⟨prime3,⟨prime715827883,⟨prime59,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[715827883,59,5,3033169,5]) ⟨prime715827883,⟨prime59,⟨prime5,⟨prime3033169,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11161,5581,2791,349,5,5]) ⟨prime11161,⟨prime5581,⟨prime2791,⟨prime349,⟨prime5,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,11161,5581,2791,349,5,3]) ⟨prime3,⟨prime11161,⟨prime5581,⟨prime2791,⟨prime349,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11161,5581,2791,349,7,715827883,3033169,7]) ⟨prime11161,⟨prime5581,⟨prime2791,⟨prime349,⟨prime7,⟨prime715827883,⟨prime3033169,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound155 : Holds (155,3) := by
  intro n h rem
  exact lower h (by decide : 2≤155) rfl rem rows155 valid155 (by decide +kernel : cover 2 rows155 []=true)

def rows170 : List (List ℕ) := [[5,5],[41,3,137,3],[41,3,953,3],[41,7,1021,7],[137,3,23,3]]
theorem valid170 : Valid 170 rows170 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,137,3]) ⟨prime41,⟨prime3,⟨prime137,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,953,3]) ⟨prime41,⟨prime3,⟨prime953,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,1021,7]) ⟨prime41,⟨prime7,⟨prime1021,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[137,3,23,3]) ⟨prime137,⟨prime3,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound170 : Holds (170,3) := by
  intro n h rem
  exact lower h (by decide : 2≤170) rfl rem rows170 valid170 (by decide +kernel : cover 2 rows170 []=true)

def rows174 : List (List ℕ) := [[5,349,5],[5,107367629,5],[5,3,107367629,3],[5,3,536903681,3],[13,7,349,7],[107367629,3,421,211,53,3]]
theorem valid174 : Valid 174 rows174 := by
  apply valid_cons (row:=[5,349,5]) ⟨prime5,⟨prime349,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,107367629,5]) ⟨prime5,⟨prime107367629,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,107367629,3]) ⟨prime5,⟨prime3,⟨prime107367629,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,536903681,3]) ⟨prime5,⟨prime3,⟨prime536903681,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,349,7]) ⟨prime13,⟨prime7,⟨prime349,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[107367629,3,421,211,53,3]) ⟨prime107367629,⟨prime3,⟨prime421,⟨prime211,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound174 : Holds (174,3) := by
  intro n h rem
  exact lower h (by decide : 2≤174) rfl rem rows174 valid174 (by decide +kernel : cover 2 rows174 []=true)

def rows182 : List (List ℕ) := [[1093,1093],[5,29,5],[53,3,3],[5,3,29,3],[5,3,53,3],[5,3,113,3],[5,113,19,5]]
theorem valid182 : Valid 182 rows182 := by
  apply valid_cons (row:=[1093,1093]) ⟨prime1093,⟨prime1093,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,29,5]) ⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[53,3,3]) ⟨prime53,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,53,3]) ⟨prime5,⟨prime3,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,113,19,5]) ⟨prime5,⟨prime113,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound182 : Holds (182,3) := by
  intro n h rem
  exact lower h (by decide : 2≤182) rfl rem rows182 valid182 (by decide +kernel : cover 2 rows182 []=true)

def rows185 : List (List ℕ) := [[3,11,3],[3,1481,3],[1777,7,25781083,7],[25781083,920753,17,17],[1481,13,7,1777,7],[1481,13,7,25781083,7]]
theorem valid185 : Valid 185 rows185 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,1481,3]) ⟨prime3,⟨prime1481,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1777,7,25781083,7]) ⟨prime1777,⟨prime7,⟨prime25781083,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[25781083,920753,17,17]) ⟨prime25781083,⟨prime920753,⟨prime17,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1481,13,7,1777,7]) ⟨prime1481,⟨prime13,⟨prime7,⟨prime1777,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1481,13,7,25781083,7]) ⟨prime1481,⟨prime13,⟨prime7,⟨prime25781083,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound185 : Holds (185,3) := by
  intro n h rem
  exact lower h (by decide : 2≤185) rfl rem rows185 valid185 (by decide +kernel : cover 2 rows185 []=true)

def rows190 : List (List ℕ) := [[5,5],[229,457,229],[41,3,761,3],[41,3,229,23,3]]
theorem valid190 : Valid 190 rows190 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[229,457,229]) ⟨prime229,⟨prime457,⟨prime229,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,761,3]) ⟨prime41,⟨prime3,⟨prime761,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,229,23,3]) ⟨prime41,⟨prime3,⟨prime229,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound190 : Holds (190,3) := by
  intro n h rem
  exact lower h (by decide : 2≤190) rfl rem rows190 valid190 (by decide +kernel : cover 2 rows190 []=true)

def rows196 : List (List ℕ) := [[17,3,3],[15790321,1361,3,227,3],[15790321,5801,967,11,11],[7057,3529,5,3,353,3],[7057,3529,5,353,59,5],[7057,3529,353,3,59,3],[7057,3529,5,3,15790321,1361,3],[7057,3529,5,15790321,1361,227,19,5]]
theorem valid196 : Valid 196 rows196 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,3,227,3]) ⟨prime15790321,⟨prime1361,⟨prime3,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,5801,967,11,11]) ⟨prime15790321,⟨prime5801,⟨prime967,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[7057,3529,5,3,353,3]) ⟨prime7057,⟨prime3529,⟨prime5,⟨prime3,⟨prime353,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[7057,3529,5,353,59,5]) ⟨prime7057,⟨prime3529,⟨prime5,⟨prime353,⟨prime59,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[7057,3529,353,3,59,3]) ⟨prime7057,⟨prime3529,⟨prime353,⟨prime3,⟨prime59,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[7057,3529,5,3,15790321,1361,3]) ⟨prime7057,⟨prime3529,⟨prime5,⟨prime3,⟨prime15790321,⟨prime1361,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[7057,3529,5,15790321,1361,227,19,5]) ⟨prime7057,⟨prime3529,⟨prime5,⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound196 : Holds (196,3) := by
  intro n h rem
  exact lower h (by decide : 2≤196) rfl rem rows196 valid196 (by decide +kernel : cover 2 rows196 []=true)

def rows201 : List (List ℕ) := [[3,3],[9649,5,5],[2011,503,7,7327657,13,7]]
theorem valid201 : Valid 201 rows201 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[9649,5,5]) ⟨prime9649,⟨prime5,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2011,503,7,7327657,13,7]) ⟨prime2011,⟨prime503,⟨prime7,⟨prime7327657,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound201 : Holds (201,3) := by
  intro n h rem
  exact lower h (by decide : 2≤201) rfl rem rows201 valid201 (by decide +kernel : cover 2 rows201 []=true)

def rows213 : List (List ℕ) := [[3,3],[17467,11,56409643,14102411,131,11],[56409643,14102411,131,11,8971,2243,11],[5113,2557,1279,5,17467,397,199,5]]
theorem valid213 : Valid 213 rows213 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17467,11,56409643,14102411,131,11]) ⟨prime17467,⟨prime11,⟨prime56409643,⟨prime14102411,⟨prime131,⟨prime11,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[56409643,14102411,131,11,8971,2243,11]) ⟨prime56409643,⟨prime14102411,⟨prime131,⟨prime11,⟨prime8971,⟨prime2243,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5113,2557,1279,5,17467,397,199,5]) ⟨prime5113,⟨prime2557,⟨prime1279,⟨prime5,⟨prime17467,⟨prime397,⟨prime199,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound213 : Holds (213,3) := by
  intro n h rem
  exact lower h (by decide : 2≤213) rfl rem rows213 valid213 (by decide +kernel : cover 2 rows213 []=true)

def rows220 : List (List ℕ) := [[17,3,3],[353,3,59,3],[2931542417,23,367,23],[61681,30841,7,2931542417,7],[61681,30841,2203,19,5,29,5],[353,59,5,61681,30841,2203,19,5],[61681,30841,2203,19,5,3,29,3]]
theorem valid220 : Valid 220 rows220 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[353,3,59,3]) ⟨prime353,⟨prime3,⟨prime59,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2931542417,23,367,23]) ⟨prime2931542417,⟨prime23,⟨prime367,⟨prime23,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,7,2931542417,7]) ⟨prime61681,⟨prime30841,⟨prime7,⟨prime2931542417,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,29,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[353,59,5,61681,30841,2203,19,5]) ⟨prime353,⟨prime59,⟨prime5,⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,3,29,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound220 : Holds (220,3) := by
  intro n h rem
  exact lower h (by decide : 2≤220) rfl rem rows220 valid220 (by decide +kernel : cover 2 rows220 []=true)

def rows228 : List (List ℕ) := [[17,3,3],[241,11,11],[1217,3,29,3],[1217,29,5,148961,37,19,5]]
theorem valid228 : Valid 228 rows228 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1217,3,29,3]) ⟨prime1217,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1217,29,5,148961,37,19,5]) ⟨prime1217,⟨prime29,⟨prime5,⟨prime148961,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound228 : Holds (228,3) := by
  intro n h rem
  exact lower h (by decide : 2≤228) rfl rem rows228 valid228 (by decide +kernel : cover 2 rows228 []=true)

def rows232 : List (List ℕ) := [[257,3,929,3],[929,3,5,3],[929,5,5569,5],[257,3,43,11,3],[257,3,5569,5,3],[929,3,5569,557,3],[929,31,5569,557,31],[5569,5,3,557,3],[929,5,8353,4177,2089,5],[5569,5,8353,4177,2089,5]]
theorem valid232 : Valid 232 rows232 := by
  apply valid_cons (row:=[257,3,929,3]) ⟨prime257,⟨prime3,⟨prime929,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[929,3,5,3]) ⟨prime929,⟨prime3,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[929,5,5569,5]) ⟨prime929,⟨prime5,⟨prime5569,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,5569,5,3]) ⟨prime257,⟨prime3,⟨prime5569,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[929,3,5569,557,3]) ⟨prime929,⟨prime3,⟨prime5569,⟨prime557,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[929,31,5569,557,31]) ⟨prime929,⟨prime31,⟨prime5569,⟨prime557,⟨prime31,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5569,5,3,557,3]) ⟨prime5569,⟨prime5,⟨prime3,⟨prime557,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[929,5,8353,4177,2089,5]) ⟨prime929,⟨prime5,⟨prime8353,⟨prime4177,⟨prime2089,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5569,5,8353,4177,2089,5]) ⟨prime5569,⟨prime5,⟨prime8353,⟨prime4177,⟨prime2089,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound232 : Holds (232,3) := by
  intro n h rem
  exact lower h (by decide : 2≤232) rfl rem rows232 valid232 (by decide +kernel : cover 2 rows232 []=true)

def rows238 : List (List ℕ) := [[5,29,5],[5,3,29,3],[5,3,113,3],[5,3,137,3],[5,113,19,5],[29,3,113,3],[113,3,137,3],[137,23,9521,23]]
theorem valid238 : Valid 238 rows238 := by
  apply valid_cons (row:=[5,29,5]) ⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,137,3]) ⟨prime5,⟨prime3,⟨prime137,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,113,19,5]) ⟨prime5,⟨prime113,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,137,3]) ⟨prime113,⟨prime3,⟨prime137,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[137,23,9521,23]) ⟨prime137,⟨prime23,⟨prime9521,⟨prime23,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound238 : Holds (238,3) := by
  intro n h rem
  exact lower h (by decide : 2≤238) rfl rem rows238 valid238 (by decide +kernel : cover 2 rows238 []=true)

def rows240 : List (List ℕ) := [[65537,3,3],[193,97,7,7],[65537,11,414721,11],[23041,41,3,281,3],[23041,41,7,65537,331,83,7]]
theorem valid240 : Valid 240 rows240 := by
  apply valid_cons (row:=[65537,3,3]) ⟨prime65537,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[193,97,7,7]) ⟨prime193,⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[65537,11,414721,11]) ⟨prime65537,⟨prime11,⟨prime414721,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[23041,41,3,281,3]) ⟨prime23041,⟨prime41,⟨prime3,⟨prime281,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[23041,41,7,65537,331,83,7]) ⟨prime23041,⟨prime41,⟨prime7,⟨prime65537,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound240 : Holds (240,3) := by
  intro n h rem
  exact lower h (by decide : 2≤240) rfl rem rows240 valid240 (by decide +kernel : cover 2 rows240 []=true)

def rows245 : List (List ℕ) := [[3,11,3],[3,281,3],[3,491,3],[11,43,11],[43,86171,43],[491,41,7,86171,167,7]]
theorem valid245 : Valid 245 rows245 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,281,3]) ⟨prime3,⟨prime281,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,491,3]) ⟨prime3,⟨prime491,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,43,11]) ⟨prime11,⟨prime43,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,86171,43]) ⟨prime43,⟨prime86171,⟨prime43,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[491,41,7,86171,167,7]) ⟨prime491,⟨prime41,⟨prime7,⟨prime86171,⟨prime167,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound245 : Holds (245,3) := by
  intro n h rem
  exact lower h (by decide : 2≤245) rfl rem rows245 valid245 (by decide +kernel : cover 2 rows245 []=true)

def rows254 : List (List ℕ) := [[5,509,5],[5,3,509,3],[5,3,18797,3],[5,3,26417,3],[509,3,17,3],[18797,241,11,11]]
theorem valid254 : Valid 254 rows254 := by
  apply valid_cons (row:=[5,509,5]) ⟨prime5,⟨prime509,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,509,3]) ⟨prime5,⟨prime3,⟨prime509,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,18797,3]) ⟨prime5,⟨prime3,⟨prime18797,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,26417,3]) ⟨prime5,⟨prime3,⟨prime26417,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[509,3,17,3]) ⟨prime509,⟨prime3,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[18797,241,11,11]) ⟨prime18797,⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound254 : Holds (254,3) := by
  intro n h rem
  exact lower h (by decide : 2≤254) rfl rem rows254 valid254 (by decide +kernel : cover 2 rows254 []=true)

def rows266 : List (List ℕ) := [[5,29,5],[5,229,5],[229,457,229],[5,3,29,3],[5,3,113,3],[29,3,113,3],[113,3,229,23,3]]
theorem valid266 : Valid 266 rows266 := by
  apply valid_cons (row:=[5,29,5]) ⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,229,5]) ⟨prime5,⟨prime229,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[229,457,229]) ⟨prime229,⟨prime457,⟨prime229,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,229,23,3]) ⟨prime113,⟨prime3,⟨prime229,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound266 : Holds (266,3) := by
  intro n h rem
  exact lower h (by decide : 2≤266) rfl rem rows266 valid266 (by decide +kernel : cover 2 rows266 []=true)

def rows282 : List (List ℕ) := [[5,1129,5],[5,3,3761,3],[13,7,5641,7],[1129,113,3,3761,3]]
theorem valid282 : Valid 282 rows282 := by
  apply valid_cons (row:=[5,1129,5]) ⟨prime5,⟨prime1129,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,3761,3]) ⟨prime5,⟨prime3,⟨prime3761,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,5641,7]) ⟨prime13,⟨prime7,⟨prime5641,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1129,113,3,3761,3]) ⟨prime1129,⟨prime113,⟨prime3,⟨prime3761,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound282 : Holds (282,3) := by
  intro n h rem
  exact lower h (by decide : 2≤282) rfl rem rows282 valid282 (by decide +kernel : cover 2 rows282 []=true)

def rows286 : List (List ℕ) := [[5,3,53,3],[5,157,79,5],[53,25741,211,53],[1613,3,269,3]]
theorem valid286 : Valid 286 rows286 := by
  apply valid_cons (row:=[5,3,53,3]) ⟨prime5,⟨prime3,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,157,79,5]) ⟨prime5,⟨prime157,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[53,25741,211,53]) ⟨prime53,⟨prime25741,⟨prime211,⟨prime53,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1613,3,269,3]) ⟨prime1613,⟨prime3,⟨prime269,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound286 : Holds (286,3) := by
  intro n h rem
  exact lower h (by decide : 2≤286) rfl rem rows286 valid286 (by decide +kernel : cover 2 rows286 []=true)

def rows288 : List (List ℕ) := [[641,3,107,3],[3457,7,13,7],[641,3,6700417,3350209,5,3],[6700417,3350209,5,3,335021,3],[6700417,3350209,5,335021,55837,27919,5]]
theorem valid288 : Valid 288 rows288 := by
  apply valid_cons (row:=[641,3,107,3]) ⟨prime641,⟨prime3,⟨prime107,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3457,7,13,7]) ⟨prime3457,⟨prime7,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[641,3,6700417,3350209,5,3]) ⟨prime641,⟨prime3,⟨prime6700417,⟨prime3350209,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[6700417,3350209,5,3,335021,3]) ⟨prime6700417,⟨prime3350209,⟨prime5,⟨prime3,⟨prime335021,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[6700417,3350209,5,335021,55837,27919,5]) ⟨prime6700417,⟨prime3350209,⟨prime5,⟨prime335021,⟨prime55837,⟨prime27919,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound288 : Holds (288,3) := by
  intro n h rem
  exact lower h (by decide : 2≤288) rfl rem rows288 valid288 (by decide +kernel : cover 2 rows288 []=true)

def rows308 : List (List ℕ) := [[17,3,3],[13553,3,3],[353,3,59,3],[13553,251,7,2931542417,7],[15790321,5801,967,11,11],[353,59,5,15790321,1361,227,19,5]]
theorem valid308 : Valid 308 rows308 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13553,3,3]) ⟨prime13553,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[353,3,59,3]) ⟨prime353,⟨prime3,⟨prime59,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13553,251,7,2931542417,7]) ⟨prime13553,⟨prime251,⟨prime7,⟨prime2931542417,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,5801,967,11,11]) ⟨prime15790321,⟨prime5801,⟨prime967,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[353,59,5,15790321,1361,227,19,5]) ⟨prime353,⟨prime59,⟨prime5,⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound308 : Holds (308,3) := by
  intro n h rem
  exact lower h (by decide : 2≤308) rfl rem rows308 valid308 (by decide +kernel : cover 2 rows308 []=true)

def rows329 : List (List ℕ) := [[3,659,3],[165768537521,7,7],[3,43,11,3],[3,283,71,3],[43,11,659,11]]
theorem valid329 : Valid 329 rows329 := by
  apply valid_cons (row:=[3,659,3]) ⟨prime3,⟨prime659,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[165768537521,7,7]) ⟨prime165768537521,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,43,11,3]) ⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,283,71,3]) ⟨prime3,⟨prime283,⟨prime71,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,11,659,11]) ⟨prime43,⟨prime11,⟨prime659,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound329 : Holds (329,3) := by
  intro n h rem
  exact lower h (by decide : 2≤329) rfl rem rows329 valid329 (by decide +kernel : cover 2 rows329 []=true)

def rows336 : List (List ℕ) := [[449,3,3],[449,5,5],[193,97,7,7],[2689,5,3,269,3]]
theorem valid336 : Valid 336 rows336 := by
  apply valid_cons (row:=[449,3,3]) ⟨prime449,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[449,5,5]) ⟨prime449,⟨prime5,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[193,97,7,7]) ⟨prime193,⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2689,5,3,269,3]) ⟨prime2689,⟨prime5,⟨prime3,⟨prime269,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound336 : Holds (336,3) := by
  intro n h rem
  exact lower h (by decide : 2≤336) rfl rem rows336 valid336 (by decide +kernel : cover 2 rows336 []=true)

def rows351 : List (List ℕ) := [[3,3],[19,2731,683,19],[19,5,87211,21803,79,5],[87211,21803,79,5,22366891,10039,5]]
theorem valid351 : Valid 351 rows351 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,2731,683,19]) ⟨prime19,⟨prime2731,⟨prime683,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,87211,21803,79,5]) ⟨prime19,⟨prime5,⟨prime87211,⟨prime21803,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[87211,21803,79,5,22366891,10039,5]) ⟨prime87211,⟨prime21803,⟨prime79,⟨prime5,⟨prime22366891,⟨prime10039,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound351 : Holds (351,3) := by
  intro n h rem
  exact lower h (by decide : 2≤351) rfl rem rows351 valid351 (by decide +kernel : cover 2 rows351 []=true)

def rows372 : List (List ℕ) := [[17,3,3],[241,11,11],[1489,5,149,5],[1489,5,3,149,3]]
theorem valid372 : Valid 372 rows372 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1489,5,149,5]) ⟨prime1489,⟨prime5,⟨prime149,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1489,5,3,149,3]) ⟨prime1489,⟨prime5,⟨prime3,⟨prime149,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound372 : Holds (372,3) := by
  intro n h rem
  exact lower h (by decide : 2≤372) rfl rem rows372 valid372 (by decide +kernel : cover 2 rows372 []=true)

def rows374 : List (List ℕ) := [[953,3,3],[5,3,137,3],[5,397,199,5],[2113,7,5237,97,7]]
theorem valid374 : Valid 374 rows374 := by
  apply valid_cons (row:=[953,3,3]) ⟨prime953,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,137,3]) ⟨prime5,⟨prime3,⟨prime137,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,397,199,5]) ⟨prime5,⟨prime397,⟨prime199,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2113,7,5237,97,7]) ⟨prime2113,⟨prime7,⟨prime5237,⟨prime97,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound374 : Holds (374,3) := by
  intro n h rem
  exact lower h (by decide : 2≤374) rfl rem rows374 valid374 (by decide +kernel : cover 2 rows374 []=true)

def rows380 : List (List ℕ) := [[17,3,3],[1217,3,29,3],[1217,7,61681,30841,7],[1217,29,5,148961,37,19,5],[61681,30841,2203,19,5,29,5],[61681,30841,2203,19,5,3,29,3]]
theorem valid380 : Valid 380 rows380 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1217,3,29,3]) ⟨prime1217,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1217,7,61681,30841,7]) ⟨prime1217,⟨prime7,⟨prime61681,⟨prime30841,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1217,29,5,148961,37,19,5]) ⟨prime1217,⟨prime29,⟨prime5,⟨prime148961,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,29,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,3,29,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound380 : Holds (380,3) := by
  intro n h rem
  exact lower h (by decide : 2≤380) rfl rem rows380 valid380 (by decide +kernel : cover 2 rows380 []=true)

def rows391 : List (List ℕ) := [[3,43691,3],[3,2796203,3],[3,2347,587,3],[2347,587,7,7],[43691,11,2796203,43,11]]
theorem valid391 : Valid 391 rows391 := by
  apply valid_cons (row:=[3,43691,3]) ⟨prime3,⟨prime43691,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,2796203,3]) ⟨prime3,⟨prime2796203,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,2347,587,3]) ⟨prime3,⟨prime2347,⟨prime587,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2347,587,7,7]) ⟨prime2347,⟨prime587,⟨prime7,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43691,11,2796203,43,11]) ⟨prime43691,⟨prime11,⟨prime2796203,⟨prime43,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound391 : Holds (391,3) := by
  intro n h rem
  exact lower h (by decide : 2≤391) rfl rem rows391 valid391 (by decide +kernel : cover 2 rows391 []=true)

def rows402 : List (List ℕ) := [[5,269,5],[269,3,3],[5,3,269,3],[5,3217,1609,5],[13,7,3217,1609,7],[5,3,10453,5227,1307,3]]
theorem valid402 : Valid 402 rows402 := by
  apply valid_cons (row:=[5,269,5]) ⟨prime5,⟨prime269,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[269,3,3]) ⟨prime269,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,269,3]) ⟨prime5,⟨prime3,⟨prime269,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3217,1609,5]) ⟨prime5,⟨prime3217,⟨prime1609,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,3217,1609,7]) ⟨prime13,⟨prime7,⟨prime3217,⟨prime1609,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,10453,5227,1307,3]) ⟨prime5,⟨prime3,⟨prime10453,⟨prime5227,⟨prime1307,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound402 : Holds (402,3) := by
  intro n h rem
  exact lower h (by decide : 2≤402) rfl rem rows402 valid402 (by decide +kernel : cover 2 rows402 []=true)

def rows403 : List (List ℕ) := [[3,6449,3],[3,18539,3],[6449,5,5],[3,2731,683,3],[2731,683,19,5,18539,5],[18539,103,13,7,715827883,3033169,7]]
theorem valid403 : Valid 403 rows403 := by
  apply valid_cons (row:=[3,6449,3]) ⟨prime3,⟨prime6449,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,18539,3]) ⟨prime3,⟨prime18539,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[6449,5,5]) ⟨prime6449,⟨prime5,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,2731,683,3]) ⟨prime3,⟨prime2731,⟨prime683,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2731,683,19,5,18539,5]) ⟨prime2731,⟨prime683,⟨prime19,⟨prime5,⟨prime18539,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[18539,103,13,7,715827883,3033169,7]) ⟨prime18539,⟨prime103,⟨prime13,⟨prime7,⟨prime715827883,⟨prime3033169,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound403 : Holds (403,3) := by
  intro n h rem
  exact lower h (by decide : 2≤403) rfl rem rows403 valid403 (by decide +kernel : cover 2 rows403 []=true)

def rows407 : List (List ℕ) := [[3,683,3],[3,15467,3],[1777,7,25781083,7],[683,19,5,15467,1289,5]]
theorem valid407 : Valid 407 rows407 := by
  apply valid_cons (row:=[3,683,3]) ⟨prime3,⟨prime683,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,15467,3]) ⟨prime3,⟨prime15467,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1777,7,25781083,7]) ⟨prime1777,⟨prime7,⟨prime25781083,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,15467,1289,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime15467,⟨prime1289,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound407 : Holds (407,3) := by
  intro n h rem
  exact lower h (by decide : 2≤407) rfl rem rows407 valid407 (by decide +kernel : cover 2 rows407 []=true)

def rows410 : List (List ℕ) := [[5,5],[41,41],[821,3,137,3]]
theorem valid410 : Valid 410 rows410 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,41]) ⟨prime41,⟨prime41,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[821,3,137,3]) ⟨prime821,⟨prime3,⟨prime137,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound410 : Holds (410,3) := by
  intro n h rem
  exact lower h (by decide : 2≤410) rfl rem rows410 valid410 (by decide +kernel : cover 2 rows410 []=true)

def rows425 : List (List ℕ) := [[3,11,3],[3,251,3],[11,43691,11],[3,4051,1013,3],[4051,1013,13,13],[251,7,4051,1013,13,7]]
theorem valid425 : Valid 425 rows425 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,251,3]) ⟨prime3,⟨prime251,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,43691,11]) ⟨prime11,⟨prime43691,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,4051,1013,3]) ⟨prime3,⟨prime4051,⟨prime1013,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4051,1013,13,13]) ⟨prime4051,⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,4051,1013,13,7]) ⟨prime251,⟨prime7,⟨prime4051,⟨prime1013,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound425 : Holds (425,3) := by
  intro n h rem
  exact lower h (by decide : 2≤425) rfl rem rows425 valid425 (by decide +kernel : cover 2 rows425 []=true)

def rows438 : List (List ℕ) := [[5,3,293,3],[5,3,9929,3],[5,877,439,5],[13,7,293,7],[877,439,11,3,9929,3]]
theorem valid438 : Valid 438 rows438 := by
  apply valid_cons (row:=[5,3,293,3]) ⟨prime5,⟨prime3,⟨prime293,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,9929,3]) ⟨prime5,⟨prime3,⟨prime9929,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,877,439,5]) ⟨prime5,⟨prime877,⟨prime439,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,293,7]) ⟨prime13,⟨prime7,⟨prime293,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[877,439,11,3,9929,3]) ⟨prime877,⟨prime439,⟨prime11,⟨prime3,⟨prime9929,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound438 : Holds (438,3) := by
  intro n h rem
  exact lower h (by decide : 2≤438) rfl rem rows438 valid438 (by decide +kernel : cover 2 rows438 []=true)

def rows442 : List (List ℕ) := [[53,953,53],[5,3,53,3],[5,3,137,3],[5,157,79,5],[137,3,23,3]]
theorem valid442 : Valid 442 rows442 := by
  apply valid_cons (row:=[53,953,53]) ⟨prime53,⟨prime953,⟨prime53,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,53,3]) ⟨prime5,⟨prime3,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,137,3]) ⟨prime5,⟨prime3,⟨prime137,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,157,79,5]) ⟨prime5,⟨prime157,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[137,3,23,3]) ⟨prime137,⟨prime3,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound442 : Holds (442,3) := by
  intro n h rem
  exact lower h (by decide : 2≤442) rfl rem rows442 valid442 (by decide +kernel : cover 2 rows442 []=true)

def rows451 : List (List ℕ) := [[3,83,3],[3,683,3],[20747,7,13,7],[683,19,5,8831418697,252283,59,5]]
theorem valid451 : Valid 451 rows451 := by
  apply valid_cons (row:=[3,83,3]) ⟨prime3,⟨prime83,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,683,3]) ⟨prime3,⟨prime683,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[20747,7,13,7]) ⟨prime20747,⟨prime7,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,8831418697,252283,59,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime8831418697,⟨prime252283,⟨prime59,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound451 : Holds (451,3) := by
  intro n h rem
  exact lower h (by decide : 2≤451) rfl rem rows451 valid451 (by decide +kernel : cover 2 rows451 []=true)

def rows476 : List (List ℕ) := [[17,17],[17,3,3],[354689,3,3],[15790321,1361,3,227,3],[354689,5,15790321,1361,227,19,5]]
theorem valid476 : Valid 476 rows476 := by
  apply valid_cons (row:=[17,17]) ⟨prime17,⟨prime17,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[354689,3,3]) ⟨prime354689,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,3,227,3]) ⟨prime15790321,⟨prime1361,⟨prime3,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[354689,5,15790321,1361,227,19,5]) ⟨prime354689,⟨prime5,⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound476 : Holds (476,3) := by
  intro n h rem
  exact lower h (by decide : 2≤476) rfl rem rows476 valid476 (by decide +kernel : cover 2 rows476 []=true)

def rows494 : List (List ℕ) := [[53,3,3],[229,457,229],[5,3,53,3],[5,157,79,5]]
theorem valid494 : Valid 494 rows494 := by
  apply valid_cons (row:=[53,3,3]) ⟨prime53,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[229,457,229]) ⟨prime229,⟨prime457,⟨prime229,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,53,3]) ⟨prime5,⟨prime3,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,157,79,5]) ⟨prime5,⟨prime157,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound494 : Holds (494,3) := by
  intro n h rem
  exact lower h (by decide : 2≤494) rfl rem rows494 valid494 (by decide +kernel : cover 2 rows494 []=true)

def rows500 : List (List ℕ) := [[17,3,3],[17,401,67,17],[401,3,4001,3],[4001,3,23,3],[401,3,61681,30841,2203,19,5,3],[4001,29,5,61681,30841,2203,19,5]]
theorem valid500 : Valid 500 rows500 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17,401,67,17]) ⟨prime17,⟨prime401,⟨prime67,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[401,3,4001,3]) ⟨prime401,⟨prime3,⟨prime4001,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4001,3,23,3]) ⟨prime4001,⟨prime3,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[401,3,61681,30841,2203,19,5,3]) ⟨prime401,⟨prime3,⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4001,29,5,61681,30841,2203,19,5]) ⟨prime4001,⟨prime29,⟨prime5,⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound500 : Holds (500,3) := by
  intro n h rem
  exact lower h (by decide : 2≤500) rfl rem rows500 valid500 (by decide +kernel : cover 2 rows500 []=true)

def entries : List Entry := [(24,3),(30,3),(36,3),(50,3),(52,3),(54,3),(55,3),(56,3),(57,3),(59,3),(63,3),(65,3),(69,3),(74,3),(75,3),(77,3),(83,3),(95,3),(99,3),(140,3),(144,3),(154,3),(155,3),(170,3),(174,3),(182,3),(185,3),(190,3),(196,3),(201,3),(213,3),(220,3),(228,3),(232,3),(238,3),(240,3),(245,3),(254,3),(266,3),(282,3),(286,3),(288,3),(308,3),(329,3),(336,3),(351,3),(372,3),(374,3),(380,3),(391,3),(402,3),(403,3),(407,3),(410,3),(425,3),(438,3),(442,3),(451,3),(476,3),(494,3),(500,3)]
theorem checked : Verified entries :=
  ⟨bound24,⟨bound30,⟨bound36,⟨bound50,⟨bound52,⟨bound54,⟨bound55,⟨bound56,⟨bound57,⟨bound59,⟨bound63,⟨bound65,⟨bound69,⟨bound74,⟨bound75,⟨bound77,⟨bound83,⟨bound95,⟨bound99,⟨bound140,⟨bound144,⟨bound154,⟨bound155,⟨bound170,⟨bound174,⟨bound182,⟨bound185,⟨bound190,⟨bound196,⟨bound201,⟨bound213,⟨bound220,⟨bound228,⟨bound232,⟨bound238,⟨bound240,⟨bound245,⟨bound254,⟨bound266,⟨bound282,⟨bound286,⟨bound288,⟨bound308,⟨bound329,⟨bound336,⟨bound351,⟨bound372,⟨bound374,⟨bound380,⟨bound391,⟨bound402,⟨bound403,⟨bound407,⟨bound410,⟨bound425,⟨bound438,⟨bound442,⟨bound451,⟨bound476,⟨bound494,⟨bound500,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end RepeatedTraces3
#print axioms RepeatedTraces3.checked
