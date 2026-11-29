import RepeatedTracePrimes
import RepeatedPrimeTraces

/-! Binary exponent progressions forcing 5 squared odd primes. -/
namespace RepeatedTraces5
open RepeatedPrimeTraces RepeatedTracePrimes
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def rows72 : List (List ℕ) := [[97,7,7],[577,17,17],[577,17,3,3],[673,337,13,13],[487824887233,17,3,3],[257,3,43,11,3],[257,3,577,17,3],[257,3,487824887233,17,3],[257,3,487824887233,19181,3],[487824887233,19181,3,23,3],[257,43,11,487824887233,748021,11]]
theorem valid72 : Valid 72 rows72 := by
  apply valid_cons (row:=[97,7,7]) ⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[577,17,17]) ⟨prime577,⟨prime17,⟨prime17,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[577,17,3,3]) ⟨prime577,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[673,337,13,13]) ⟨prime673,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[487824887233,17,3,3]) ⟨prime487824887233,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,577,17,3]) ⟨prime257,⟨prime3,⟨prime577,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,487824887233,17,3]) ⟨prime257,⟨prime3,⟨prime487824887233,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,487824887233,19181,3]) ⟨prime257,⟨prime3,⟨prime487824887233,⟨prime19181,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[487824887233,19181,3,23,3]) ⟨prime487824887233,⟨prime19181,⟨prime3,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,11,487824887233,748021,11]) ⟨prime257,⟨prime43,⟨prime11,⟨prime487824887233,⟨prime748021,⟨prime11,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound72 : Holds (72,5) := by
  intro n h rem
  exact lower h (by decide : 2≤72) rfl rem rows72 valid72 (by decide +kernel : cover 4 rows72 []=true)

def rows78 : List (List ℕ) := [[13,13],[5,1249,5],[157,313,157],[5,3,53,3],[5,157,79,5],[1613,3,269,3],[3121,7,223,7]]
theorem valid78 : Valid 78 rows78 := by
  apply valid_cons (row:=[13,13]) ⟨prime13,⟨prime13,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,1249,5]) ⟨prime5,⟨prime1249,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[157,313,157]) ⟨prime157,⟨prime313,⟨prime157,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,53,3]) ⟨prime5,⟨prime3,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,157,79,5]) ⟨prime5,⟨prime157,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1613,3,269,3]) ⟨prime1613,⟨prime3,⟨prime269,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3121,7,223,7]) ⟨prime3121,⟨prime7,⟨prime223,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound78 : Holds (78,5) := by
  intro n h rem
  exact lower h (by decide : 2≤78) rfl rem rows78 valid78 (by decide +kernel : cover 4 rows78 []=true)

def rows105 : List (List ℕ) := [[3,3],[11,43,11],[43,86171,43],[11,664441,332221,11],[331,83,7,86171,167,7],[5419,5,664441,332221,15101,839,5],[331,83,7,664441,332221,15101,839,7],[5419,5,1564921,782461,391231,6113,1019,5]]
theorem valid105 : Valid 105 rows105 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,43,11]) ⟨prime11,⟨prime43,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,86171,43]) ⟨prime43,⟨prime86171,⟨prime43,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,664441,332221,11]) ⟨prime11,⟨prime664441,⟨prime332221,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,86171,167,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime86171,⟨prime167,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5419,5,664441,332221,15101,839,5]) ⟨prime5419,⟨prime5,⟨prime664441,⟨prime332221,⟨prime15101,⟨prime839,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,664441,332221,15101,839,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime664441,⟨prime332221,⟨prime15101,⟨prime839,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5419,5,1564921,782461,391231,6113,1019,5]) ⟨prime5419,⟨prime5,⟨prime1564921,⟨prime782461,⟨prime391231,⟨prime6113,⟨prime1019,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound105 : Holds (105,5) := by
  intro n h rem
  exact lower h (by decide : 2≤105) rfl rem rows105 valid105 (by decide +kernel : cover 4 rows105 []=true)

def rows114 : List (List ℕ) := [[5,229,5],[5,160969,5],[229,457,229],[13,7,275415303169,7],[5,525313,262657,11939,5],[131101,65551,17,3,3],[131101,65551,241,11,11],[5,3,131101,65551,17,3],[160969,16097,2683,11,525313,262657,11]]
theorem valid114 : Valid 114 rows114 := by
  apply valid_cons (row:=[5,229,5]) ⟨prime5,⟨prime229,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,160969,5]) ⟨prime5,⟨prime160969,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[229,457,229]) ⟨prime229,⟨prime457,⟨prime229,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,275415303169,7]) ⟨prime13,⟨prime7,⟨prime275415303169,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,525313,262657,11939,5]) ⟨prime5,⟨prime525313,⟨prime262657,⟨prime11939,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[131101,65551,17,3,3]) ⟨prime131101,⟨prime65551,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[131101,65551,241,11,11]) ⟨prime131101,⟨prime65551,⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,131101,65551,17,3]) ⟨prime5,⟨prime3,⟨prime131101,⟨prime65551,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[160969,16097,2683,11,525313,262657,11]) ⟨prime160969,⟨prime16097,⟨prime2683,⟨prime11,⟨prime525313,⟨prime262657,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound114 : Holds (114,5) := by
  intro n h rem
  exact lower h (by decide : 2≤114) rfl rem rows114 valid114 (by decide +kernel : cover 4 rows114 []=true)

def rows135 : List (List ℕ) := [[3,3],[11,18837001,67759,11],[19,15121,7561,19],[331,83,7,811,7],[811,7,18837001,139,7],[15121,7561,199,5,5],[19,5,87211,21803,79,5],[331,83,7,18837001,139,7]]
theorem valid135 : Valid 135 rows135 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,18837001,67759,11]) ⟨prime11,⟨prime18837001,⟨prime67759,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,15121,7561,19]) ⟨prime19,⟨prime15121,⟨prime7561,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,811,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime811,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[811,7,18837001,139,7]) ⟨prime811,⟨prime7,⟨prime18837001,⟨prime139,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15121,7561,199,5,5]) ⟨prime15121,⟨prime7561,⟨prime199,⟨prime5,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,87211,21803,79,5]) ⟨prime19,⟨prime5,⟨prime87211,⟨prime21803,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,18837001,139,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime18837001,⟨prime139,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound135 : Holds (135,5) := by
  intro n h rem
  exact lower h (by decide : 2≤135) rfl rem rows135 valid135 (by decide +kernel : cover 4 rows135 []=true)

def rows168 : List (List ℕ) := [[97,7,7],[257,3,5153,3],[673,337,13,13],[257,3,43,11,3],[257,43,5153,859,43],[5153,3,859,5,3],[257,3,2017,1009,5,3],[2017,1009,5,3,101,3],[2017,1009,5,5153,859,5],[2017,1009,101,3,17,3],[2017,1009,5,54410972897,9068495483,19,5]]
theorem valid168 : Valid 168 rows168 := by
  apply valid_cons (row:=[97,7,7]) ⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,5153,3]) ⟨prime257,⟨prime3,⟨prime5153,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[673,337,13,13]) ⟨prime673,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,5153,859,43]) ⟨prime257,⟨prime43,⟨prime5153,⟨prime859,⟨prime43,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5153,3,859,5,3]) ⟨prime5153,⟨prime3,⟨prime859,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,2017,1009,5,3]) ⟨prime257,⟨prime3,⟨prime2017,⟨prime1009,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,5,3,101,3]) ⟨prime2017,⟨prime1009,⟨prime5,⟨prime3,⟨prime101,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,5,5153,859,5]) ⟨prime2017,⟨prime1009,⟨prime5,⟨prime5153,⟨prime859,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,101,3,17,3]) ⟨prime2017,⟨prime1009,⟨prime101,⟨prime3,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,5,54410972897,9068495483,19,5]) ⟨prime2017,⟨prime1009,⟨prime5,⟨prime54410972897,⟨prime9068495483,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound168 : Holds (168,5) := by
  intro n h rem
  exact lower h (by decide : 2≤168) rfl rem rows168 valid168 (by decide +kernel : cover 4 rows168 []=true)

def rows180 : List (List ℕ) := [[17,3,3],[241,11,11],[433,7,38737,7],[433,7,61681,30841,7],[38737,7,61681,30841,7],[4562284561,11,3,207376571,3],[433,7,4562284561,207376571,13,7],[38737,7,4562284561,207376571,13,7],[38737,2767,173,3,29,3],[61681,30841,2203,19,5,29,5],[38737,2767,173,29,61681,30841,2203,29],[61681,30841,2203,19,5,3,29,3],[38737,2767,173,3,61681,30841,2203,19,5,3],[38737,2767,173,29,5,61681,30841,2203,19,5],[38737,2767,173,29,5,4562284561,207376571,1329337,664669,5],[61681,30841,2203,19,5,4562284561,207376571,1329337,664669,5]]
theorem valid180 : Valid 180 rows180 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,38737,7]) ⟨prime433,⟨prime7,⟨prime38737,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,61681,30841,7]) ⟨prime433,⟨prime7,⟨prime61681,⟨prime30841,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,7,61681,30841,7]) ⟨prime38737,⟨prime7,⟨prime61681,⟨prime30841,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4562284561,11,3,207376571,3]) ⟨prime4562284561,⟨prime11,⟨prime3,⟨prime207376571,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,4562284561,207376571,13,7]) ⟨prime433,⟨prime7,⟨prime4562284561,⟨prime207376571,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,7,4562284561,207376571,13,7]) ⟨prime38737,⟨prime7,⟨prime4562284561,⟨prime207376571,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,3,29,3]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,29,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,29,61681,30841,2203,29]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime61681,⟨prime30841,⟨prime2203,⟨prime29,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,3,29,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,3,61681,30841,2203,19,5,3]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime3,⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,29,5,61681,30841,2203,19,5]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime5,⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,29,5,4562284561,207376571,1329337,664669,5]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime5,⟨prime4562284561,⟨prime207376571,⟨prime1329337,⟨prime664669,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,4562284561,207376571,1329337,664669,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime4562284561,⟨prime207376571,⟨prime1329337,⟨prime664669,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound180 : Holds (180,5) := by
  intro n h rem
  exact lower h (by decide : 2≤180) rfl rem rows180 valid180 (by decide +kernel : cover 4 rows180 []=true)

def rows195 : List (List ℕ) := [[3,3],[11,131,11],[331,83,7,409891,7],[409891,7,7623851,3011,251,7],[331,83,7,7623851,3011,251,7],[2731,683,19,5,409891,14639,5],[2731,683,19,5,22366891,10039,5],[409891,14639,61,31,22366891,557,31]]
theorem valid195 : Valid 195 rows195 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,131,11]) ⟨prime11,⟨prime131,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,409891,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime409891,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[409891,7,7623851,3011,251,7]) ⟨prime409891,⟨prime7,⟨prime7623851,⟨prime3011,⟨prime251,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,7623851,3011,251,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime7623851,⟨prime3011,⟨prime251,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2731,683,19,5,409891,14639,5]) ⟨prime2731,⟨prime683,⟨prime19,⟨prime5,⟨prime409891,⟨prime14639,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2731,683,19,5,22366891,10039,5]) ⟨prime2731,⟨prime683,⟨prime19,⟨prime5,⟨prime22366891,⟨prime10039,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[409891,14639,61,31,22366891,557,31]) ⟨prime409891,⟨prime14639,⟨prime61,⟨prime31,⟨prime22366891,⟨prime557,⟨prime31,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound195 : Holds (195,5) := by
  intro n h rem
  exact lower h (by decide : 2≤195) rfl rem rows195 valid195 (by decide +kernel : cover 4 rows195 []=true)

def rows231 : List (List ℕ) := [[3,3],[67,17,78233,17],[67,17,5419,271,17],[617,103,13,78233,13],[683,19,5,5419,5],[683,19,35532364099,113,19],[14323,3581,199,5,5],[20857,10429,7,78233,13,7],[617,103,13,7,20857,10429,7]]
theorem valid231 : Valid 231 rows231 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[67,17,78233,17]) ⟨prime67,⟨prime17,⟨prime78233,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[67,17,5419,271,17]) ⟨prime67,⟨prime17,⟨prime5419,⟨prime271,⟨prime17,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[617,103,13,78233,13]) ⟨prime617,⟨prime103,⟨prime13,⟨prime78233,⟨prime13,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,5419,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,35532364099,113,19]) ⟨prime683,⟨prime19,⟨prime35532364099,⟨prime113,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[14323,3581,199,5,5]) ⟨prime14323,⟨prime3581,⟨prime199,⟨prime5,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[20857,10429,7,78233,13,7]) ⟨prime20857,⟨prime10429,⟨prime7,⟨prime78233,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[617,103,13,7,20857,10429,7]) ⟨prime617,⟨prime103,⟨prime13,⟨prime7,⟨prime20857,⟨prime10429,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound231 : Holds (231,5) := by
  intro n h rem
  exact lower h (by decide : 2≤231) rfl rem rows231 valid231 (by decide +kernel : cover 4 rows231 []=true)

def rows255 : List (List ℕ) := [[3,3],[11,307,11],[11,43691,11],[331,43691,331],[11,2857,1429,11],[6529,5,653,109,5],[307,7,2857,1429,13,7],[331,83,7,2857,1429,13,7]]
theorem valid255 : Valid 255 rows255 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,307,11]) ⟨prime11,⟨prime307,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,43691,11]) ⟨prime11,⟨prime43691,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,43691,331]) ⟨prime331,⟨prime43691,⟨prime331,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,2857,1429,11]) ⟨prime11,⟨prime2857,⟨prime1429,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[6529,5,653,109,5]) ⟨prime6529,⟨prime5,⟨prime653,⟨prime109,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[307,7,2857,1429,13,7]) ⟨prime307,⟨prime7,⟨prime2857,⟨prime1429,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,2857,1429,13,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime2857,⟨prime1429,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound255 : Holds (255,5) := by
  intro n h rem
  exact lower h (by decide : 2≤255) rfl rem rows255 valid255 (by decide +kernel : cover 4 rows255 []=true)

def rows273 : List (List ℕ) := [[3,3],[43,11,1210483,11],[43,11,25829691707,11269499,11],[224771,18731,7,223,7],[2731,683,19,5,5419,5],[1210483,61,31,22366891,557,31]]
theorem valid273 : Valid 273 rows273 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,11,1210483,11]) ⟨prime43,⟨prime11,⟨prime1210483,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,11,25829691707,11269499,11]) ⟨prime43,⟨prime11,⟨prime25829691707,⟨prime11269499,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[224771,18731,7,223,7]) ⟨prime224771,⟨prime18731,⟨prime7,⟨prime223,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2731,683,19,5,5419,5]) ⟨prime2731,⟨prime683,⟨prime19,⟨prime5,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1210483,61,31,22366891,557,31]) ⟨prime1210483,⟨prime61,⟨prime31,⟨prime22366891,⟨prime557,⟨prime31,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound273 : Holds (273,5) := by
  intro n h rem
  exact lower h (by decide : 2≤273) rfl rem rows273 valid273 (by decide +kernel : cover 4 rows273 []=true)

def rows285 : List (List ℕ) := [[3,3],[11,571,11],[331,160465489,331],[11,174763,43691,11],[331,174763,43691,331],[160465489,5,48479,5],[331,83,7,2281,7],[2281,7,163,41,7]]
theorem valid285 : Valid 285 rows285 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,571,11]) ⟨prime11,⟨prime571,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,160465489,331]) ⟨prime331,⟨prime160465489,⟨prime331,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,174763,43691,11]) ⟨prime11,⟨prime174763,⟨prime43691,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,174763,43691,331]) ⟨prime331,⟨prime174763,⟨prime43691,⟨prime331,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[160465489,5,48479,5]) ⟨prime160465489,⟨prime5,⟨prime48479,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,2281,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime2281,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2281,7,163,41,7]) ⟨prime2281,⟨prime7,⟨prime163,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound285 : Holds (285,5) := by
  intro n h rem
  exact lower h (by decide : 2≤285) rfl rem rows285 valid285 (by decide +kernel : cover 4 rows285 []=true)

def rows322 : List (List ℕ) := [[5,29,5],[1013,13,13],[5,3,29,3],[5,3,113,3],[5,3,1013,3],[5,277,139,5],[5,1657,829,5],[29,3,113,3],[113,3,1013,3],[1933,967,11,11],[113,3,1657,829,83,3],[113,3,1933,967,11,3],[1013,3,1657,829,83,3],[277,139,7,1657,829,83,7]]
theorem valid322 : Valid 322 rows322 := by
  apply valid_cons (row:=[5,29,5]) ⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1013,13,13]) ⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,1013,3]) ⟨prime5,⟨prime3,⟨prime1013,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,277,139,5]) ⟨prime5,⟨prime277,⟨prime139,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,1657,829,5]) ⟨prime5,⟨prime1657,⟨prime829,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,1013,3]) ⟨prime113,⟨prime3,⟨prime1013,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1933,967,11,11]) ⟨prime1933,⟨prime967,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,1657,829,83,3]) ⟨prime113,⟨prime3,⟨prime1657,⟨prime829,⟨prime83,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,1933,967,11,3]) ⟨prime113,⟨prime3,⟨prime1933,⟨prime967,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1013,3,1657,829,83,3]) ⟨prime1013,⟨prime3,⟨prime1657,⟨prime829,⟨prime83,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[277,139,7,1657,829,83,7]) ⟨prime277,⟨prime139,⟨prime7,⟨prime1657,⟨prime829,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound322 : Holds (322,5) := by
  intro n h rem
  exact lower h (by decide : 2≤322) rfl rem rows322 valid322 (by decide +kernel : cover 4 rows322 []=true)

def rows324 : List (List ℕ) := [[17,3,3],[241,11,11],[433,7,38737,7],[433,31,33975937,31],[3889,5,389,5],[1297,11,3,59,3],[1297,59,3,5,3],[1297,59,5,3889,5],[433,7,3889,389,13,7],[1297,59,3,3889,389,3],[3889,389,13,7,38737,7],[1297,59,5,38737,2767,173,29,5]]
theorem valid324 : Valid 324 rows324 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,38737,7]) ⟨prime433,⟨prime7,⟨prime38737,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,31,33975937,31]) ⟨prime433,⟨prime31,⟨prime33975937,⟨prime31,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3889,5,389,5]) ⟨prime3889,⟨prime5,⟨prime389,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1297,11,3,59,3]) ⟨prime1297,⟨prime11,⟨prime3,⟨prime59,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1297,59,3,5,3]) ⟨prime1297,⟨prime59,⟨prime3,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1297,59,5,3889,5]) ⟨prime1297,⟨prime59,⟨prime5,⟨prime3889,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,3889,389,13,7]) ⟨prime433,⟨prime7,⟨prime3889,⟨prime389,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1297,59,3,3889,389,3]) ⟨prime1297,⟨prime59,⟨prime3,⟨prime3889,⟨prime389,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3889,389,13,7,38737,7]) ⟨prime3889,⟨prime389,⟨prime13,⟨prime7,⟨prime38737,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1297,59,5,38737,2767,173,29,5]) ⟨prime1297,⟨prime59,⟨prime5,⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound324 : Holds (324,5) := by
  intro n h rem
  exact lower h (by decide : 2≤324) rfl rem rows324 valid324 (by decide +kernel : cover 4 rows324 []=true)

def rows325 : List (List ℕ) := [[3,11,3],[3,131,3],[11,131,11],[251,7623851,3011,251],[4051,1013,13,13],[251,7,4051,1013,13,7],[2731,683,19,5,409891,14639,5]]
theorem valid325 : Valid 325 rows325 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,131,3]) ⟨prime3,⟨prime131,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,131,11]) ⟨prime11,⟨prime131,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7623851,3011,251]) ⟨prime251,⟨prime7623851,⟨prime3011,⟨prime251,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4051,1013,13,13]) ⟨prime4051,⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[251,7,4051,1013,13,7]) ⟨prime251,⟨prime7,⟨prime4051,⟨prime1013,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2731,683,19,5,409891,14639,5]) ⟨prime2731,⟨prime683,⟨prime19,⟨prime5,⟨prime409891,⟨prime14639,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound325 : Holds (325,5) := by
  intro n h rem
  exact lower h (by decide : 2≤325) rfl rem rows325 valid325 (by decide +kernel : cover 4 rows325 []=true)

def rows350 : List (List ℕ) := [[5,5],[29,3,41,3],[29,3,101,3],[29,3,113,3],[29,3,701,3],[701,13,268501,13],[41,7,7416361,643,7],[113,19,47392381,23696191,19],[113,19,7416361,73,37,19],[701,13,8101,4051,1013,13]]
theorem valid350 : Valid 350 rows350 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,41,3]) ⟨prime29,⟨prime3,⟨prime41,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,101,3]) ⟨prime29,⟨prime3,⟨prime101,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,701,3]) ⟨prime29,⟨prime3,⟨prime701,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[701,13,268501,13]) ⟨prime701,⟨prime13,⟨prime268501,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,7416361,643,7]) ⟨prime41,⟨prime7,⟨prime7416361,⟨prime643,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,19,47392381,23696191,19]) ⟨prime113,⟨prime19,⟨prime47392381,⟨prime23696191,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,19,7416361,73,37,19]) ⟨prime113,⟨prime19,⟨prime7416361,⟨prime73,⟨prime37,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[701,13,8101,4051,1013,13]) ⟨prime701,⟨prime13,⟨prime8101,⟨prime4051,⟨prime1013,⟨prime13,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound350 : Holds (350,5) := by
  intro n h rem
  exact lower h (by decide : 2≤350) rfl rem rows350 valid350 (by decide +kernel : cover 4 rows350 []=true)

def rows396 : List (List ℕ) := [[17,3,3],[241,11,11],[353,3,59,3],[433,7,38737,7],[433,7,2931542417,7],[7393,3697,43,43],[353,59,5,38737,2767,173,29,5]]
theorem valid396 : Valid 396 rows396 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[353,3,59,3]) ⟨prime353,⟨prime3,⟨prime59,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,38737,7]) ⟨prime433,⟨prime7,⟨prime38737,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,2931542417,7]) ⟨prime433,⟨prime7,⟨prime2931542417,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[7393,3697,43,43]) ⟨prime7393,⟨prime3697,⟨prime43,⟨prime43,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[353,59,5,38737,2767,173,29,5]) ⟨prime353,⟨prime59,⟨prime5,⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound396 : Holds (396,5) := by
  intro n h rem
  exact lower h (by decide : 2≤396) rfl rem rows396 valid396 (by decide +kernel : cover 4 rows396 []=true)

def rows399 : List (List ℕ) := [[3,3],[43,11,571,11],[571,13,4523,13],[5419,5,160465489,5],[43,11,174763,43691,11],[4523,29,5,5419,5],[4523,29,5,160465489,5],[174763,43691,331,160465489,331],[4523,13,7,160465489,331,83,7],[571,13,7,174763,43691,331,83,7],[4523,13,7,174763,43691,331,83,7]]
theorem valid399 : Valid 399 rows399 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,11,571,11]) ⟨prime43,⟨prime11,⟨prime571,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[571,13,4523,13]) ⟨prime571,⟨prime13,⟨prime4523,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5419,5,160465489,5]) ⟨prime5419,⟨prime5,⟨prime160465489,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,11,174763,43691,11]) ⟨prime43,⟨prime11,⟨prime174763,⟨prime43691,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4523,29,5,5419,5]) ⟨prime4523,⟨prime29,⟨prime5,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4523,29,5,160465489,5]) ⟨prime4523,⟨prime29,⟨prime5,⟨prime160465489,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[174763,43691,331,160465489,331]) ⟨prime174763,⟨prime43691,⟨prime331,⟨prime160465489,⟨prime331,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4523,13,7,160465489,331,83,7]) ⟨prime4523,⟨prime13,⟨prime7,⟨prime160465489,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[571,13,7,174763,43691,331,83,7]) ⟨prime571,⟨prime13,⟨prime7,⟨prime174763,⟨prime43691,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4523,13,7,174763,43691,331,83,7]) ⟨prime4523,⟨prime13,⟨prime7,⟨prime174763,⟨prime43691,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound399 : Holds (399,5) := by
  intro n h rem
  exact lower h (by decide : 2≤399) rfl rem rows399 valid399 (by decide +kernel : cover 4 rows399 []=true)

def rows434 : List (List ℕ) := [[5,29,5],[5,3,29,3],[5,3,113,3],[5,3,8681,3],[5,113,19,5],[29,3,113,3],[29,49477,173,29],[113,3,8681,3],[113,3,384773,3],[5,3,49477,11,3],[5,5581,2791,349,5],[113,3,49477,11,3],[8681,3,49477,11,3],[8681,1447,181,7,13,7],[8681,1447,181,13,49477,13],[8681,1447,181,13,384773,13],[5581,2791,349,7,49477,13,7],[5581,2791,349,7,384773,13,7],[5581,2791,349,7,8681,1447,181,7]]
theorem valid434 : Valid 434 rows434 := by
  apply valid_cons (row:=[5,29,5]) ⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,8681,3]) ⟨prime5,⟨prime3,⟨prime8681,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,113,19,5]) ⟨prime5,⟨prime113,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,49477,173,29]) ⟨prime29,⟨prime49477,⟨prime173,⟨prime29,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,8681,3]) ⟨prime113,⟨prime3,⟨prime8681,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,384773,3]) ⟨prime113,⟨prime3,⟨prime384773,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,49477,11,3]) ⟨prime5,⟨prime3,⟨prime49477,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,5581,2791,349,5]) ⟨prime5,⟨prime5581,⟨prime2791,⟨prime349,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,49477,11,3]) ⟨prime113,⟨prime3,⟨prime49477,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8681,3,49477,11,3]) ⟨prime8681,⟨prime3,⟨prime49477,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8681,1447,181,7,13,7]) ⟨prime8681,⟨prime1447,⟨prime181,⟨prime7,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8681,1447,181,13,49477,13]) ⟨prime8681,⟨prime1447,⟨prime181,⟨prime13,⟨prime49477,⟨prime13,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8681,1447,181,13,384773,13]) ⟨prime8681,⟨prime1447,⟨prime181,⟨prime13,⟨prime384773,⟨prime13,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5581,2791,349,7,49477,13,7]) ⟨prime5581,⟨prime2791,⟨prime349,⟨prime7,⟨prime49477,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5581,2791,349,7,384773,13,7]) ⟨prime5581,⟨prime2791,⟨prime349,⟨prime7,⟨prime384773,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5581,2791,349,7,8681,1447,181,7]) ⟨prime5581,⟨prime2791,⟨prime349,⟨prime7,⟨prime8681,⟨prime1447,⟨prime181,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound434 : Holds (434,5) := by
  intro n h rem
  exact lower h (by decide : 2≤434) rfl rem rows434 valid434 (by decide +kernel : cover 4 rows434 []=true)

def rows441 : List (List ℕ) := [[3,3],[19,5,3529,5],[19,5,5419,5],[19,5,77158673929,5],[19,22051,37,19],[883,13,77158673929,13],[22051,149,5,5],[77158673929,13,311,13],[883,17,5419,271,17]]
theorem valid441 : Valid 441 rows441 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,3529,5]) ⟨prime19,⟨prime5,⟨prime3529,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,5419,5]) ⟨prime19,⟨prime5,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,77158673929,5]) ⟨prime19,⟨prime5,⟨prime77158673929,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,22051,37,19]) ⟨prime19,⟨prime22051,⟨prime37,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[883,13,77158673929,13]) ⟨prime883,⟨prime13,⟨prime77158673929,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[22051,149,5,5]) ⟨prime22051,⟨prime149,⟨prime5,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[77158673929,13,311,13]) ⟨prime77158673929,⟨prime13,⟨prime311,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[883,17,5419,271,17]) ⟨prime883,⟨prime17,⟨prime5419,⟨prime271,⟨prime17,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound441 : Holds (441,5) := by
  intro n h rem
  exact lower h (by decide : 2≤441) rfl rem rows441 valid441 (by decide +kernel : cover 4 rows441 []=true)

def rows462 : List (List ℕ) := [[13,1429,13],[14449,17,17],[5,3,29,3],[5,3,113,3],[5,397,199,5],[13,7,2113,7],[13,8317,4159,13],[29,3,113,3],[29,3,1429,11,3],[113,19,2113,151,19],[1429,11,3,14449,17,3]]
theorem valid462 : Valid 462 rows462 := by
  apply valid_cons (row:=[13,1429,13]) ⟨prime13,⟨prime1429,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[14449,17,17]) ⟨prime14449,⟨prime17,⟨prime17,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,397,199,5]) ⟨prime5,⟨prime397,⟨prime199,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,2113,7]) ⟨prime13,⟨prime7,⟨prime2113,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,8317,4159,13]) ⟨prime13,⟨prime8317,⟨prime4159,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,1429,11,3]) ⟨prime29,⟨prime3,⟨prime1429,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,19,2113,151,19]) ⟨prime113,⟨prime19,⟨prime2113,⟨prime151,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1429,11,3,14449,17,3]) ⟨prime1429,⟨prime11,⟨prime3,⟨prime14449,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound462 : Holds (462,5) := by
  intro n h rem
  exact lower h (by decide : 2≤462) rfl rem rows462 valid462 (by decide +kernel : cover 4 rows462 []=true)

def rows486 : List (List ℕ) := [[5,109,5],[13,4861,13],[5,37,19,5],[5,2917,1459,5],[109,11,4861,11],[5,3,4861,11,3],[13,7,279073,139537,7],[37,2917,1459,73,37],[4861,11,3,17,3],[279073,139537,7,9967,7],[13,246241,123121,61561,30781,15391,13]]
theorem valid486 : Valid 486 rows486 := by
  apply valid_cons (row:=[5,109,5]) ⟨prime5,⟨prime109,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,4861,13]) ⟨prime13,⟨prime4861,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,37,19,5]) ⟨prime5,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,2917,1459,5]) ⟨prime5,⟨prime2917,⟨prime1459,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,4861,11]) ⟨prime109,⟨prime11,⟨prime4861,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,4861,11,3]) ⟨prime5,⟨prime3,⟨prime4861,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,279073,139537,7]) ⟨prime13,⟨prime7,⟨prime279073,⟨prime139537,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37,2917,1459,73,37]) ⟨prime37,⟨prime2917,⟨prime1459,⟨prime73,⟨prime37,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4861,11,3,17,3]) ⟨prime4861,⟨prime11,⟨prime3,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[279073,139537,7,9967,7]) ⟨prime279073,⟨prime139537,⟨prime7,⟨prime9967,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,246241,123121,61561,30781,15391,13]) ⟨prime13,⟨prime246241,⟨prime123121,⟨prime61561,⟨prime30781,⟨prime15391,⟨prime13,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound486 : Holds (486,5) := by
  intro n h rem
  exact lower h (by decide : 2≤486) rfl rem rows486 valid486 (by decide +kernel : cover 4 rows486 []=true)

def rows495 : List (List ℕ) := [[3,3],[11,11],[19,683,19],[331,83,7,5347,7],[5347,7,20857,10429,7],[20857,10429,5,149,5],[331,83,7,20857,10429,7]]
theorem valid495 : Valid 495 rows495 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,11]) ⟨prime11,⟨prime11,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,683,19]) ⟨prime19,⟨prime683,⟨prime19,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,5347,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime5347,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5347,7,20857,10429,7]) ⟨prime5347,⟨prime7,⟨prime20857,⟨prime10429,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[20857,10429,5,149,5]) ⟨prime20857,⟨prime10429,⟨prime5,⟨prime149,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,20857,10429,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime20857,⟨prime10429,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound495 : Holds (495,5) := by
  intro n h rem
  exact lower h (by decide : 2≤495) rfl rem rows495 valid495 (by decide +kernel : cover 4 rows495 []=true)

def rows506 : List (List ℕ) := [[1013,13,13],[5,277,139,5],[5,397,199,5],[1013,3,25301,3],[25301,3,4217,3],[277,139,7,2113,7],[1013,3,1657,829,83,3],[1657,829,83,3,25301,3],[1657,829,83,3,30269,3],[1657,829,83,7,2113,7],[2113,151,19,25301,4217,19],[277,139,7,1657,829,83,7]]
theorem valid506 : Valid 506 rows506 := by
  apply valid_cons (row:=[1013,13,13]) ⟨prime1013,⟨prime13,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,277,139,5]) ⟨prime5,⟨prime277,⟨prime139,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,397,199,5]) ⟨prime5,⟨prime397,⟨prime199,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1013,3,25301,3]) ⟨prime1013,⟨prime3,⟨prime25301,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[25301,3,4217,3]) ⟨prime25301,⟨prime3,⟨prime4217,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[277,139,7,2113,7]) ⟨prime277,⟨prime139,⟨prime7,⟨prime2113,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1013,3,1657,829,83,3]) ⟨prime1013,⟨prime3,⟨prime1657,⟨prime829,⟨prime83,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1657,829,83,3,25301,3]) ⟨prime1657,⟨prime829,⟨prime83,⟨prime3,⟨prime25301,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1657,829,83,3,30269,3]) ⟨prime1657,⟨prime829,⟨prime83,⟨prime3,⟨prime30269,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1657,829,83,7,2113,7]) ⟨prime1657,⟨prime829,⟨prime83,⟨prime7,⟨prime2113,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2113,151,19,25301,4217,19]) ⟨prime2113,⟨prime151,⟨prime19,⟨prime25301,⟨prime4217,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[277,139,7,1657,829,83,7]) ⟨prime277,⟨prime139,⟨prime7,⟨prime1657,⟨prime829,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound506 : Holds (506,5) := by
  intro n h rem
  exact lower h (by decide : 2≤506) rfl rem rows506 valid506 (by decide +kernel : cover 4 rows506 []=true)

def entries : List Entry := [(72,5),(78,5),(105,5),(114,5),(135,5),(168,5),(180,5),(195,5),(231,5),(255,5),(273,5),(285,5),(322,5),(324,5),(325,5),(350,5),(396,5),(399,5),(434,5),(441,5),(462,5),(486,5),(495,5),(506,5)]
theorem checked : Verified entries :=
  ⟨bound72,⟨bound78,⟨bound105,⟨bound114,⟨bound135,⟨bound168,⟨bound180,⟨bound195,⟨bound231,⟨bound255,⟨bound273,⟨bound285,⟨bound322,⟨bound324,⟨bound325,⟨bound350,⟨bound396,⟨bound399,⟨bound434,⟨bound441,⟨bound462,⟨bound486,⟨bound495,⟨bound506,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end RepeatedTraces5
#print axioms RepeatedTraces5.checked
