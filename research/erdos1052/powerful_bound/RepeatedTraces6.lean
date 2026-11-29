import RepeatedTracePrimes
import RepeatedPrimeTraces

/-! Binary exponent progressions forcing 6 squared odd primes. -/
namespace RepeatedTraces6
open RepeatedPrimeTraces RepeatedTracePrimes
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def rows90 : List (List ℕ) := [[5,5],[13,181,13],[13,54001,13],[13,7,41,7],[13,7,181,7],[61,31,54001,31],[41,3,109,11,3],[61,29247661,14623831,853,61],[13,7,29247661,14623831,853,7],[181,7,29247661,14623831,853,7],[54001,67,29247661,14623831,2143,67],[13,7,1321,661,331,83,7],[181,7,1321,661,331,83,7],[109,11,3,1321,661,331,83,3]]
theorem valid90 : Valid 90 rows90 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,181,13]) ⟨prime13,⟨prime181,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,54001,13]) ⟨prime13,⟨prime54001,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,41,7]) ⟨prime13,⟨prime7,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,181,7]) ⟨prime13,⟨prime7,⟨prime181,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61,31,54001,31]) ⟨prime61,⟨prime31,⟨prime54001,⟨prime31,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,109,11,3]) ⟨prime41,⟨prime3,⟨prime109,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61,29247661,14623831,853,61]) ⟨prime61,⟨prime29247661,⟨prime14623831,⟨prime853,⟨prime61,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,29247661,14623831,853,7]) ⟨prime13,⟨prime7,⟨prime29247661,⟨prime14623831,⟨prime853,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[181,7,29247661,14623831,853,7]) ⟨prime181,⟨prime7,⟨prime29247661,⟨prime14623831,⟨prime853,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[54001,67,29247661,14623831,2143,67]) ⟨prime54001,⟨prime67,⟨prime29247661,⟨prime14623831,⟨prime2143,⟨prime67,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,1321,661,331,83,7]) ⟨prime13,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[181,7,1321,661,331,83,7]) ⟨prime181,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,3,1321,661,331,83,3]) ⟨prime109,⟨prime11,⟨prime3,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound90 : Holds (90,6) := by
  intro n h rem
  exact lower h (by decide : 2≤90) rfl rem rows90 valid90 (by decide +kernel : cover 5 rows90 []=true)

def rows120 : List (List ℕ) := [[97,7,7],[673,337,13,13],[257,3,43,11,3],[257,3,394783681,197391841,23,3],[394783681,197391841,23,3,359,3],[4278255361,2139127681,101,3,17,3],[4278255361,2139127681,101,17,10589741,17],[257,3,46908728641,23454364321,439,5,3],[257,43,11,46908728641,23454364321,439,11],[394783681,197391841,359,5,11953,139,5],[46908728641,23454364321,439,5,3,11,3]]
theorem valid120 : Valid 120 rows120 := by
  apply valid_cons (row:=[97,7,7]) ⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[673,337,13,13]) ⟨prime673,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,394783681,197391841,23,3]) ⟨prime257,⟨prime3,⟨prime394783681,⟨prime197391841,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[394783681,197391841,23,3,359,3]) ⟨prime394783681,⟨prime197391841,⟨prime23,⟨prime3,⟨prime359,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,101,3,17,3]) ⟨prime4278255361,⟨prime2139127681,⟨prime101,⟨prime3,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,101,17,10589741,17]) ⟨prime4278255361,⟨prime2139127681,⟨prime101,⟨prime17,⟨prime10589741,⟨prime17,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,46908728641,23454364321,439,5,3]) ⟨prime257,⟨prime3,⟨prime46908728641,⟨prime23454364321,⟨prime439,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,11,46908728641,23454364321,439,11]) ⟨prime257,⟨prime43,⟨prime11,⟨prime46908728641,⟨prime23454364321,⟨prime439,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[394783681,197391841,359,5,11953,139,5]) ⟨prime394783681,⟨prime197391841,⟨prime359,⟨prime5,⟨prime11953,⟨prime139,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[46908728641,23454364321,439,5,3,11,3]) ⟨prime46908728641,⟨prime23454364321,⟨prime439,⟨prime5,⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound120 : Holds (120,6) := by
  intro n h rem
  exact lower h (by decide : 2≤120) rfl rem rows120 valid120 (by decide +kernel : cover 5 rows120 []=true)

def rows210 : List (List ℕ) := [[5,5],[13,1429,13],[14449,17,17],[29,3,41,3],[29,3,113,3],[29,3,421,211,53,3],[113,19,7416361,73,37,19],[13,7,1321,661,331,83,7],[41,7,1321,661,331,83,7]]
theorem valid210 : Valid 210 rows210 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,1429,13]) ⟨prime13,⟨prime1429,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[14449,17,17]) ⟨prime14449,⟨prime17,⟨prime17,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,41,3]) ⟨prime29,⟨prime3,⟨prime41,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,113,3]) ⟨prime29,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,421,211,53,3]) ⟨prime29,⟨prime3,⟨prime421,⟨prime211,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,19,7416361,73,37,19]) ⟨prime113,⟨prime19,⟨prime7416361,⟨prime73,⟨prime37,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,1321,661,331,83,7]) ⟨prime13,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,1321,661,331,83,7]) ⟨prime41,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound210 : Holds (210,6) := by
  intro n h rem
  exact lower h (by decide : 2≤210) rfl rem rows210 valid210 (by decide +kernel : cover 5 rows210 []=true)

def rows234 : List (List ℕ) := [[13,13],[5,109,5],[5,1249,5],[53,3,3],[157,313,157],[5,3,53,3],[5,37,19,5],[5,157,79,5],[3121,7,223,7],[109,11,3,1613,3],[109,11,21061,10531,2633,439,11]]
theorem valid234 : Valid 234 rows234 := by
  apply valid_cons (row:=[13,13]) ⟨prime13,⟨prime13,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,109,5]) ⟨prime5,⟨prime109,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,1249,5]) ⟨prime5,⟨prime1249,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[53,3,3]) ⟨prime53,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[157,313,157]) ⟨prime157,⟨prime313,⟨prime157,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,53,3]) ⟨prime5,⟨prime3,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,37,19,5]) ⟨prime5,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,157,79,5]) ⟨prime5,⟨prime157,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3121,7,223,7]) ⟨prime3121,⟨prime7,⟨prime223,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,3,1613,3]) ⟨prime109,⟨prime11,⟨prime3,⟨prime1613,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,21061,10531,2633,439,11]) ⟨prime109,⟨prime11,⟨prime21061,⟨prime10531,⟨prime2633,⟨prime439,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound234 : Holds (234,6) := by
  intro n h rem
  exact lower h (by decide : 2≤234) rfl rem rows234 valid234 (by decide +kernel : cover 5 rows234 []=true)

def rows306 : List (List ℕ) := [[5,109,5],[5,409,5],[5,13669,5],[5,3,137,3],[5,3,953,3],[5,37,19,5],[137,3,23,3],[13,7,409,41,7],[13,7,613,307,7],[37,19,13669,1367,19],[109,11,3,137,3],[109,11,613,307,11],[409,41,7,613,307,7],[409,41,3,613,307,11,3],[1326700741,433,31,1531987,853,61,31]]
theorem valid306 : Valid 306 rows306 := by
  apply valid_cons (row:=[5,109,5]) ⟨prime5,⟨prime109,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,409,5]) ⟨prime5,⟨prime409,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,13669,5]) ⟨prime5,⟨prime13669,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,137,3]) ⟨prime5,⟨prime3,⟨prime137,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,953,3]) ⟨prime5,⟨prime3,⟨prime953,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,37,19,5]) ⟨prime5,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[137,3,23,3]) ⟨prime137,⟨prime3,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,409,41,7]) ⟨prime13,⟨prime7,⟨prime409,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,613,307,7]) ⟨prime13,⟨prime7,⟨prime613,⟨prime307,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37,19,13669,1367,19]) ⟨prime37,⟨prime19,⟨prime13669,⟨prime1367,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,3,137,3]) ⟨prime109,⟨prime11,⟨prime3,⟨prime137,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,613,307,11]) ⟨prime109,⟨prime11,⟨prime613,⟨prime307,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[409,41,7,613,307,7]) ⟨prime409,⟨prime41,⟨prime7,⟨prime613,⟨prime307,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[409,41,3,613,307,11,3]) ⟨prime409,⟨prime41,⟨prime3,⟨prime613,⟨prime307,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1326700741,433,31,1531987,853,61,31]) ⟨prime1326700741,⟨prime433,⟨prime31,⟨prime1531987,⟨prime853,⟨prime61,⟨prime31,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound306 : Holds (306,6) := by
  intro n h rem
  exact lower h (by decide : 2≤306) rfl rem rows306 valid306 (by decide +kernel : cover 5 rows306 []=true)

def rows330 : List (List ℕ) := [[5,5],[13,3301,13],[661,1321,661],[13,7,41,7],[41,7,2113,7],[41,7,8581,7],[2113,7,8581,7],[13,7,661,331,83,7],[41,7,661,331,83,7],[41,312709,31271,1303,163,41],[661,331,83,7,2113,7],[312709,31271,3,4327489,432749,3],[41,3,8581,613,307,11,3],[8581,613,307,11,3,312709,31271,3],[661,331,83,3,8581,613,307,11,3]]
theorem valid330 : Valid 330 rows330 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,3301,13]) ⟨prime13,⟨prime3301,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[661,1321,661]) ⟨prime661,⟨prime1321,⟨prime661,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,41,7]) ⟨prime13,⟨prime7,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,2113,7]) ⟨prime41,⟨prime7,⟨prime2113,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,8581,7]) ⟨prime41,⟨prime7,⟨prime8581,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2113,7,8581,7]) ⟨prime2113,⟨prime7,⟨prime8581,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,661,331,83,7]) ⟨prime13,⟨prime7,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,661,331,83,7]) ⟨prime41,⟨prime7,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,312709,31271,1303,163,41]) ⟨prime41,⟨prime312709,⟨prime31271,⟨prime1303,⟨prime163,⟨prime41,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[661,331,83,7,2113,7]) ⟨prime661,⟨prime331,⟨prime83,⟨prime7,⟨prime2113,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[312709,31271,3,4327489,432749,3]) ⟨prime312709,⟨prime31271,⟨prime3,⟨prime4327489,⟨prime432749,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,8581,613,307,11,3]) ⟨prime41,⟨prime3,⟨prime8581,⟨prime613,⟨prime307,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[8581,613,307,11,3,312709,31271,3]) ⟨prime8581,⟨prime613,⟨prime307,⟨prime11,⟨prime3,⟨prime312709,⟨prime31271,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[661,331,83,3,8581,613,307,11,3]) ⟨prime661,⟨prime331,⟨prime83,⟨prime3,⟨prime8581,⟨prime613,⟨prime307,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound330 : Holds (330,6) := by
  intro n h rem
  exact lower h (by decide : 2≤330) rfl rem rows330 valid330 (by decide +kernel : cover 5 rows330 []=true)

def rows385 : List (List ℕ) := [[11,11],[3,11,3],[3,281,3],[3,617,3],[3,683,3],[43,86171,43],[3,2971,743,3],[617,103,13,78233,13],[683,19,35532364099,113,19],[48912491,709,5,5749,5],[683,19,5,78233,59,5],[683,19,5,48912491,709,5],[78233,13,7,86171,167,7],[78233,59,5,48912491,709,5],[617,103,13,7,86171,167,7]]
theorem valid385 : Valid 385 rows385 := by
  apply valid_cons (row:=[11,11]) ⟨prime11,⟨prime11,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,281,3]) ⟨prime3,⟨prime281,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,617,3]) ⟨prime3,⟨prime617,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,683,3]) ⟨prime3,⟨prime683,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,86171,43]) ⟨prime43,⟨prime86171,⟨prime43,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,2971,743,3]) ⟨prime3,⟨prime2971,⟨prime743,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[617,103,13,78233,13]) ⟨prime617,⟨prime103,⟨prime13,⟨prime78233,⟨prime13,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,35532364099,113,19]) ⟨prime683,⟨prime19,⟨prime35532364099,⟨prime113,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[48912491,709,5,5749,5]) ⟨prime48912491,⟨prime709,⟨prime5,⟨prime5749,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,78233,59,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime78233,⟨prime59,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[683,19,5,48912491,709,5]) ⟨prime683,⟨prime19,⟨prime5,⟨prime48912491,⟨prime709,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[78233,13,7,86171,167,7]) ⟨prime78233,⟨prime13,⟨prime7,⟨prime86171,⟨prime167,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[78233,59,5,48912491,709,5]) ⟨prime78233,⟨prime59,⟨prime5,⟨prime48912491,⟨prime709,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[617,103,13,7,86171,167,7]) ⟨prime617,⟨prime103,⟨prime13,⟨prime7,⟨prime86171,⟨prime167,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound385 : Holds (385,6) := by
  intro n h rem
  exact lower h (by decide : 2≤385) rfl rem rows385 valid385 (by decide +kernel : cover 5 rows385 []=true)

def rows390 : List (List ℕ) := [[5,5],[13,13],[53,3,3],[157,313,157],[41,3,53,3],[41,21841,163,41],[41,7,1321,661,331,83,7],[1321,661,331,83,7,2341,1171,293,7]]
theorem valid390 : Valid 390 rows390 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,13]) ⟨prime13,⟨prime13,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[53,3,3]) ⟨prime53,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[157,313,157]) ⟨prime157,⟨prime313,⟨prime157,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,53,3]) ⟨prime41,⟨prime3,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,21841,163,41]) ⟨prime41,⟨prime21841,⟨prime163,⟨prime41,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,1321,661,331,83,7]) ⟨prime41,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1321,661,331,83,7,2341,1171,293,7]) ⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,⟨prime2341,⟨prime1171,⟨prime293,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound390 : Holds (390,6) := by
  intro n h rem
  exact lower h (by decide : 2≤390) rfl rem rows390 valid390 (by decide +kernel : cover 5 rows390 []=true)

def rows414 : List (List ℕ) := [[5,109,5],[5,829,5],[13,1013,13],[1657,3313,1657],[5,3,1013,3],[5,37,19,5],[5,277,139,5],[13,7,277,139,7],[13,7,829,83,7],[109,11,3,1013,3],[829,83,3,1013,3],[37,19,18217,9109,911,19],[109,11,3,829,83,3],[277,139,7,829,83,7],[109,11,3,18217,9109,911,3]]
theorem valid414 : Valid 414 rows414 := by
  apply valid_cons (row:=[5,109,5]) ⟨prime5,⟨prime109,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,829,5]) ⟨prime5,⟨prime829,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,1013,13]) ⟨prime13,⟨prime1013,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1657,3313,1657]) ⟨prime1657,⟨prime3313,⟨prime1657,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,1013,3]) ⟨prime5,⟨prime3,⟨prime1013,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,37,19,5]) ⟨prime5,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,277,139,5]) ⟨prime5,⟨prime277,⟨prime139,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,277,139,7]) ⟨prime13,⟨prime7,⟨prime277,⟨prime139,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,829,83,7]) ⟨prime13,⟨prime7,⟨prime829,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,3,1013,3]) ⟨prime109,⟨prime11,⟨prime3,⟨prime1013,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[829,83,3,1013,3]) ⟨prime829,⟨prime83,⟨prime3,⟨prime1013,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37,19,18217,9109,911,19]) ⟨prime37,⟨prime19,⟨prime18217,⟨prime9109,⟨prime911,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,3,829,83,3]) ⟨prime109,⟨prime11,⟨prime3,⟨prime829,⟨prime83,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[277,139,7,829,83,7]) ⟨prime277,⟨prime139,⟨prime7,⟨prime829,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,3,18217,9109,911,3]) ⟨prime109,⟨prime11,⟨prime3,⟨prime18217,⟨prime9109,⟨prime911,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound414 : Holds (414,6) := by
  intro n h rem
  exact lower h (by decide : 2≤414) rfl rem rows414 valid414 (by decide +kernel : cover 5 rows414 []=true)

def rows420 : List (List ℕ) := [[17,3,3],[241,11,11],[3361,41,41],[15790321,1361,3,227,3],[15790321,5801,967,11,11],[4562284561,11,3,207376571,3],[15790321,1361,227,19,88959882481,19],[15790321,5801,3,4562284561,207376571,3],[61681,30841,7,4562284561,207376571,13,7],[61681,30841,2203,19,5,29,5],[4562284561,207376571,3,1329337,664669,5,3],[61681,30841,2203,19,5,3,29,3],[61681,30841,2203,19,15790321,1361,227,19],[61681,30841,2203,29,3,4562284561,11,3],[61681,30841,2203,29,5,88959882481,2341049539,5],[4562284561,207376571,1329337,664669,5,66467,29,5],[15790321,1361,227,19,5,4562284561,207376571,1329337,664669,5]]
theorem valid420 : Valid 420 rows420 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3361,41,41]) ⟨prime3361,⟨prime41,⟨prime41,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,3,227,3]) ⟨prime15790321,⟨prime1361,⟨prime3,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,5801,967,11,11]) ⟨prime15790321,⟨prime5801,⟨prime967,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4562284561,11,3,207376571,3]) ⟨prime4562284561,⟨prime11,⟨prime3,⟨prime207376571,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,227,19,88959882481,19]) ⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime88959882481,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,5801,3,4562284561,207376571,3]) ⟨prime15790321,⟨prime5801,⟨prime3,⟨prime4562284561,⟨prime207376571,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,7,4562284561,207376571,13,7]) ⟨prime61681,⟨prime30841,⟨prime7,⟨prime4562284561,⟨prime207376571,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,29,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4562284561,207376571,3,1329337,664669,5,3]) ⟨prime4562284561,⟨prime207376571,⟨prime3,⟨prime1329337,⟨prime664669,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,5,3,29,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,19,15790321,1361,227,19]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime19,⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,29,3,4562284561,11,3]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime29,⟨prime3,⟨prime4562284561,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61681,30841,2203,29,5,88959882481,2341049539,5]) ⟨prime61681,⟨prime30841,⟨prime2203,⟨prime29,⟨prime5,⟨prime88959882481,⟨prime2341049539,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4562284561,207376571,1329337,664669,5,66467,29,5]) ⟨prime4562284561,⟨prime207376571,⟨prime1329337,⟨prime664669,⟨prime5,⟨prime66467,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,227,19,5,4562284561,207376571,1329337,664669,5]) ⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime5,⟨prime4562284561,⟨prime207376571,⟨prime1329337,⟨prime664669,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound420 : Holds (420,6) := by
  intro n h rem
  exact lower h (by decide : 2≤420) rfl rem rows420 valid420 (by decide +kernel : cover 5 rows420 []=true)

def rows455 : List (List ℕ) := [[3,11,3],[3,131,3],[11,131,11],[43,86171,43],[86171,167,7,409891,7],[224771,18731,7,223,7],[409891,14639,61,1210483,61],[86171,167,7,224771,18731,7],[86171,167,7,1210483,41,7],[2731,683,19,5,409891,14639,5],[2731,683,19,5,25829691707,11269499,5]]
theorem valid455 : Valid 455 rows455 := by
  apply valid_cons (row:=[3,11,3]) ⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3,131,3]) ⟨prime3,⟨prime131,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,131,11]) ⟨prime11,⟨prime131,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,86171,43]) ⟨prime43,⟨prime86171,⟨prime43,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[86171,167,7,409891,7]) ⟨prime86171,⟨prime167,⟨prime7,⟨prime409891,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[224771,18731,7,223,7]) ⟨prime224771,⟨prime18731,⟨prime7,⟨prime223,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[409891,14639,61,1210483,61]) ⟨prime409891,⟨prime14639,⟨prime61,⟨prime1210483,⟨prime61,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[86171,167,7,224771,18731,7]) ⟨prime86171,⟨prime167,⟨prime7,⟨prime224771,⟨prime18731,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[86171,167,7,1210483,41,7]) ⟨prime86171,⟨prime167,⟨prime7,⟨prime1210483,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2731,683,19,5,409891,14639,5]) ⟨prime2731,⟨prime683,⟨prime19,⟨prime5,⟨prime409891,⟨prime14639,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2731,683,19,5,25829691707,11269499,5]) ⟨prime2731,⟨prime683,⟨prime19,⟨prime5,⟨prime25829691707,⟨prime11269499,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound455 : Holds (455,6) := by
  intro n h rem
  exact lower h (by decide : 2≤455) rfl rem rows455 valid455 (by decide +kernel : cover 5 rows455 []=true)

def rows468 : List (List ℕ) := [[17,3,3],[241,11,11],[433,7,38737,7],[858001,337,13,13],[17,1873,937,67,17],[433,7,1873,937,7],[433,7,308761441,3583,7],[1873,937,7,38737,7],[1873,937,67,858001,67],[308761441,11,3,3917,3],[308761441,3917,3,653,3],[433,7,858001,337,13,7],[1873,937,7,308761441,3583,7],[38737,2767,173,3,29,3],[858001,19,5,3,308761441,11,3],[38737,2767,173,29,5,858001,19,5],[38737,2767,173,29,5,308761441,3917,653,109,5]]
theorem valid468 : Valid 468 rows468 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,38737,7]) ⟨prime433,⟨prime7,⟨prime38737,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,337,13,13]) ⟨prime858001,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17,1873,937,67,17]) ⟨prime17,⟨prime1873,⟨prime937,⟨prime67,⟨prime17,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,1873,937,7]) ⟨prime433,⟨prime7,⟨prime1873,⟨prime937,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,308761441,3583,7]) ⟨prime433,⟨prime7,⟨prime308761441,⟨prime3583,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1873,937,7,38737,7]) ⟨prime1873,⟨prime937,⟨prime7,⟨prime38737,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1873,937,67,858001,67]) ⟨prime1873,⟨prime937,⟨prime67,⟨prime858001,⟨prime67,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[308761441,11,3,3917,3]) ⟨prime308761441,⟨prime11,⟨prime3,⟨prime3917,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[308761441,3917,3,653,3]) ⟨prime308761441,⟨prime3917,⟨prime3,⟨prime653,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,858001,337,13,7]) ⟨prime433,⟨prime7,⟨prime858001,⟨prime337,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1873,937,7,308761441,3583,7]) ⟨prime1873,⟨prime937,⟨prime7,⟨prime308761441,⟨prime3583,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,3,29,3]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[858001,19,5,3,308761441,11,3]) ⟨prime858001,⟨prime19,⟨prime5,⟨prime3,⟨prime308761441,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,29,5,858001,19,5]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime5,⟨prime858001,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,29,5,308761441,3917,653,109,5]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime5,⟨prime308761441,⟨prime3917,⟨prime653,⟨prime109,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound468 : Holds (468,6) := by
  intro n h rem
  exact lower h (by decide : 2≤468) rfl rem rows468 valid468 (by decide +kernel : cover 5 rows468 []=true)

def rows510 : List (List ℕ) := [[5,5],[41,409,41],[953,3,3],[13,7,41,7],[13,7,1021,7],[137,3,23,3],[61,31,1326700741,433,31],[13,7,1321,661,331,83,7],[1021,7,1321,661,331,83,7],[1021,73,37,19,13669,1367,19],[1321,661,331,83,3,3061,1531,383,3]]
theorem valid510 : Valid 510 rows510 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,409,41]) ⟨prime41,⟨prime409,⟨prime41,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[953,3,3]) ⟨prime953,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,41,7]) ⟨prime13,⟨prime7,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,1021,7]) ⟨prime13,⟨prime7,⟨prime1021,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[137,3,23,3]) ⟨prime137,⟨prime3,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61,31,1326700741,433,31]) ⟨prime61,⟨prime31,⟨prime1326700741,⟨prime433,⟨prime31,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,1321,661,331,83,7]) ⟨prime13,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1021,7,1321,661,331,83,7]) ⟨prime1021,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1021,73,37,19,13669,1367,19]) ⟨prime1021,⟨prime73,⟨prime37,⟨prime19,⟨prime13669,⟨prime1367,⟨prime19,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1321,661,331,83,3,3061,1531,383,3]) ⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime3,⟨prime3061,⟨prime1531,⟨prime383,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound510 : Holds (510,6) := by
  intro n h rem
  exact lower h (by decide : 2≤510) rfl rem rows510 valid510 (by decide +kernel : cover 5 rows510 []=true)

def entries : List Entry := [(90,6),(120,6),(210,6),(234,6),(306,6),(330,6),(385,6),(390,6),(414,6),(420,6),(455,6),(468,6),(510,6)]
theorem checked : Verified entries :=
  ⟨bound90,⟨bound120,⟨bound210,⟨bound234,⟨bound306,⟨bound330,⟨bound385,⟨bound390,⟨bound414,⟨bound420,⟨bound455,⟨bound468,⟨bound510,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end RepeatedTraces6
#print axioms RepeatedTraces6.checked
