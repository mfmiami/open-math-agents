import RepeatedTracePrimes
import RepeatedPrimeTraces

/-! Binary exponent progressions forcing 7 squared odd primes. -/
namespace RepeatedTraces7
open RepeatedPrimeTraces RepeatedTracePrimes
set_option exponentiation.threshold 1024
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def rows126 : List (List ℕ) := [[5,109,5],[5,1429,5],[5,40388473189,5],[13,1429,13],[13,40388473189,13],[13,118750098349,13],[14449,17,17],[5,3,29,3],[5,3,113,3],[5,37,19,5],[29,118750098349,8467,29],[37,19,113,19],[37,40388473189,310680563,37],[109,11,1429,11],[14449,17,3,3],[29,3,109,11,3],[109,11,3,113,3],[113,3,1429,11,3],[113,3,40388473189,310680563,3],[1429,11,3,14449,17,3]]
theorem valid126 : Valid 126 rows126 := by
  apply valid_cons (row:=[5,109,5]) ⟨prime5,⟨prime109,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,1429,5]) ⟨prime5,⟨prime1429,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,40388473189,5]) ⟨prime5,⟨prime40388473189,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,1429,13]) ⟨prime13,⟨prime1429,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,40388473189,13]) ⟨prime13,⟨prime40388473189,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,118750098349,13]) ⟨prime13,⟨prime118750098349,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[14449,17,17]) ⟨prime14449,⟨prime17,⟨prime17,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,29,3]) ⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,3,113,3]) ⟨prime5,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5,37,19,5]) ⟨prime5,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,118750098349,8467,29]) ⟨prime29,⟨prime118750098349,⟨prime8467,⟨prime29,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37,19,113,19]) ⟨prime37,⟨prime19,⟨prime113,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37,40388473189,310680563,37]) ⟨prime37,⟨prime40388473189,⟨prime310680563,⟨prime37,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,1429,11]) ⟨prime109,⟨prime11,⟨prime1429,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[14449,17,3,3]) ⟨prime14449,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[29,3,109,11,3]) ⟨prime29,⟨prime3,⟨prime109,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,3,113,3]) ⟨prime109,⟨prime11,⟨prime3,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,1429,11,3]) ⟨prime113,⟨prime3,⟨prime1429,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[113,3,40388473189,310680563,3]) ⟨prime113,⟨prime3,⟨prime40388473189,⟨prime310680563,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1429,11,3,14449,17,3]) ⟨prime1429,⟨prime11,⟨prime3,⟨prime14449,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound126 : Holds (126,7) := by
  intro n h rem
  exact lower h (by decide : 2≤126) rfl rem rows126 valid126 (by decide +kernel : cover 6 rows126 []=true)

def rows252 : List (List ℕ) := [[17,3,3],[241,11,11],[3361,41,41],[17,1009,101,17],[433,7,38737,7],[1009,5,21169,5],[21169,5,29,5],[433,7,3361,41,7],[1009,5,3,101,3],[21169,5,3,29,3],[15790321,1361,3,227,3],[15790321,5801,967,11,11],[1009,101,3,21169,29,3],[21169,5,73,37,19,5],[21169,29,38737,2767,173,29],[38737,2767,173,3,29,3],[15790321,1361,227,19,88959882481,19],[1009,5,38737,2767,173,29,5],[1009,5,15790321,1361,227,19,5],[21169,73,37,19,15790321,1361,227,19],[38737,2767,173,29,5,15790321,1361,227,19,5]]
theorem valid252 : Valid 252 rows252 := by
  apply valid_cons (row:=[17,3,3]) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[241,11,11]) ⟨prime241,⟨prime11,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[3361,41,41]) ⟨prime3361,⟨prime41,⟨prime41,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[17,1009,101,17]) ⟨prime17,⟨prime1009,⟨prime101,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,38737,7]) ⟨prime433,⟨prime7,⟨prime38737,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1009,5,21169,5]) ⟨prime1009,⟨prime5,⟨prime21169,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[21169,5,29,5]) ⟨prime21169,⟨prime5,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[433,7,3361,41,7]) ⟨prime433,⟨prime7,⟨prime3361,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1009,5,3,101,3]) ⟨prime1009,⟨prime5,⟨prime3,⟨prime101,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[21169,5,3,29,3]) ⟨prime21169,⟨prime5,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,3,227,3]) ⟨prime15790321,⟨prime1361,⟨prime3,⟨prime227,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,5801,967,11,11]) ⟨prime15790321,⟨prime5801,⟨prime967,⟨prime11,⟨prime11,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1009,101,3,21169,29,3]) ⟨prime1009,⟨prime101,⟨prime3,⟨prime21169,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[21169,5,73,37,19,5]) ⟨prime21169,⟨prime5,⟨prime73,⟨prime37,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[21169,29,38737,2767,173,29]) ⟨prime21169,⟨prime29,⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,3,29,3]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime3,⟨prime29,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15790321,1361,227,19,88959882481,19]) ⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime88959882481,⟨prime19,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1009,5,38737,2767,173,29,5]) ⟨prime1009,⟨prime5,⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[1009,5,15790321,1361,227,19,5]) ⟨prime1009,⟨prime5,⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[21169,73,37,19,15790321,1361,227,19]) ⟨prime21169,⟨prime73,⟨prime37,⟨prime19,⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[38737,2767,173,29,5,15790321,1361,227,19,5]) ⟨prime38737,⟨prime2767,⟨prime173,⟨prime29,⟨prime5,⟨prime15790321,⟨prime1361,⟨prime227,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound252 : Holds (252,7) := by
  intro n h rem
  exact lower h (by decide : 2≤252) rfl rem rows252 valid252 (by decide +kernel : cover 6 rows252 []=true)

def rows270 : List (List ℕ) := [[5,5],[13,181,13],[13,54001,13],[13,7,41,7],[13,7,181,7],[61,31,54001,31],[41,3,109,11,3],[61,29247661,14623831,853,61],[541,271,17,54001,67,17],[13,7,1321,661,331,83,7],[13,246241,123121,61561,30781,15391,13],[37,246241,123121,61561,30781,15391,37],[109,11,3,541,271,17,3],[181,7,1321,661,331,83,7]]
theorem valid270 : Valid 270 rows270 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,181,13]) ⟨prime13,⟨prime181,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,54001,13]) ⟨prime13,⟨prime54001,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,41,7]) ⟨prime13,⟨prime7,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,181,7]) ⟨prime13,⟨prime7,⟨prime181,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61,31,54001,31]) ⟨prime61,⟨prime31,⟨prime54001,⟨prime31,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,109,11,3]) ⟨prime41,⟨prime3,⟨prime109,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61,29247661,14623831,853,61]) ⟨prime61,⟨prime29247661,⟨prime14623831,⟨prime853,⟨prime61,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[541,271,17,54001,67,17]) ⟨prime541,⟨prime271,⟨prime17,⟨prime54001,⟨prime67,⟨prime17,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,1321,661,331,83,7]) ⟨prime13,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,246241,123121,61561,30781,15391,13]) ⟨prime13,⟨prime246241,⟨prime123121,⟨prime61561,⟨prime30781,⟨prime15391,⟨prime13,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[37,246241,123121,61561,30781,15391,37]) ⟨prime37,⟨prime246241,⟨prime123121,⟨prime61561,⟨prime30781,⟨prime15391,⟨prime37,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,3,541,271,17,3]) ⟨prime109,⟨prime11,⟨prime3,⟨prime541,⟨prime271,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[181,7,1321,661,331,83,7]) ⟨prime181,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound270 : Holds (270,7) := by
  intro n h rem
  exact lower h (by decide : 2≤270) rfl rem rows270 valid270 (by decide +kernel : cover 6 rows270 []=true)

def rows315 : List (List ℕ) := [[3,3],[11,43,11],[43,86171,43],[11,664441,332221,11],[11,18837001,67759,11],[19,5,5419,5],[77158673929,13,311,13],[19,5,18837001,139,5],[331,83,7,86171,167,7],[331,83,7,18837001,139,7],[5419,5,664441,332221,15101,839,5],[19,5,1564921,782461,391231,6113,1019,5],[5419,271,17,1564921,782461,391231,6113,1019,17]]
theorem valid315 : Valid 315 rows315 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,43,11]) ⟨prime11,⟨prime43,⟨prime11,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[43,86171,43]) ⟨prime43,⟨prime86171,⟨prime43,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,664441,332221,11]) ⟨prime11,⟨prime664441,⟨prime332221,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,18837001,67759,11]) ⟨prime11,⟨prime18837001,⟨prime67759,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,5419,5]) ⟨prime19,⟨prime5,⟨prime5419,⟨prime5,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[77158673929,13,311,13]) ⟨prime77158673929,⟨prime13,⟨prime311,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,18837001,139,5]) ⟨prime19,⟨prime5,⟨prime18837001,⟨prime139,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,86171,167,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime86171,⟨prime167,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,18837001,139,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime18837001,⟨prime139,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5419,5,664441,332221,15101,839,5]) ⟨prime5419,⟨prime5,⟨prime664441,⟨prime332221,⟨prime15101,⟨prime839,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,1564921,782461,391231,6113,1019,5]) ⟨prime19,⟨prime5,⟨prime1564921,⟨prime782461,⟨prime391231,⟨prime6113,⟨prime1019,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5419,271,17,1564921,782461,391231,6113,1019,17]) ⟨prime5419,⟨prime271,⟨prime17,⟨prime1564921,⟨prime782461,⟨prime391231,⟨prime6113,⟨prime1019,⟨prime17,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound315 : Holds (315,7) := by
  intro n h rem
  exact lower h (by decide : 2≤315) rfl rem rows315 valid315 (by decide +kernel : cover 6 rows315 []=true)

def rows360 : List (List ℕ) := [[97,7,7],[577,17,17],[577,17,3,3],[673,337,13,13],[257,3,43,11,3],[257,3,577,17,3],[257,3,394783681,197391841,23,3],[257,43,11,487824887233,748021,11],[257,43,394783681,197391841,11953,43],[394783681,197391841,23,3,359,3],[4278255361,2139127681,101,3,17,3],[4278255361,2139127681,101,3,10589741,3],[4278255361,2139127681,101,17,10589741,17],[257,3,46908728641,23454364321,439,5,3],[257,43,11,46908728641,23454364321,439,11],[394783681,197391841,359,5,11953,139,5],[46908728641,23454364321,439,5,3,11,3],[4278255361,2139127681,10589741,34607,7,103,13,7],[46908728641,23454364321,30253,2161,23,487824887233,19181,23],[4278255361,2139127681,10589741,34607,7,46908728641,23454364321,30253,7],[4278255361,2139127681,10589741,34607,7,487824887233,19181,139,7],[4278255361,2139127681,10589741,34607,103,13,46908728641,23454364321,883,13]]
theorem valid360 : Valid 360 rows360 := by
  apply valid_cons (row:=[97,7,7]) ⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[577,17,17]) ⟨prime577,⟨prime17,⟨prime17,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[577,17,3,3]) ⟨prime577,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[673,337,13,13]) ⟨prime673,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,577,17,3]) ⟨prime257,⟨prime3,⟨prime577,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,394783681,197391841,23,3]) ⟨prime257,⟨prime3,⟨prime394783681,⟨prime197391841,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,11,487824887233,748021,11]) ⟨prime257,⟨prime43,⟨prime11,⟨prime487824887233,⟨prime748021,⟨prime11,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,394783681,197391841,11953,43]) ⟨prime257,⟨prime43,⟨prime394783681,⟨prime197391841,⟨prime11953,⟨prime43,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[394783681,197391841,23,3,359,3]) ⟨prime394783681,⟨prime197391841,⟨prime23,⟨prime3,⟨prime359,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,101,3,17,3]) ⟨prime4278255361,⟨prime2139127681,⟨prime101,⟨prime3,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,101,3,10589741,3]) ⟨prime4278255361,⟨prime2139127681,⟨prime101,⟨prime3,⟨prime10589741,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,101,17,10589741,17]) ⟨prime4278255361,⟨prime2139127681,⟨prime101,⟨prime17,⟨prime10589741,⟨prime17,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,46908728641,23454364321,439,5,3]) ⟨prime257,⟨prime3,⟨prime46908728641,⟨prime23454364321,⟨prime439,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,11,46908728641,23454364321,439,11]) ⟨prime257,⟨prime43,⟨prime11,⟨prime46908728641,⟨prime23454364321,⟨prime439,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[394783681,197391841,359,5,11953,139,5]) ⟨prime394783681,⟨prime197391841,⟨prime359,⟨prime5,⟨prime11953,⟨prime139,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[46908728641,23454364321,439,5,3,11,3]) ⟨prime46908728641,⟨prime23454364321,⟨prime439,⟨prime5,⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,10589741,34607,7,103,13,7]) ⟨prime4278255361,⟨prime2139127681,⟨prime10589741,⟨prime34607,⟨prime7,⟨prime103,⟨prime13,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[46908728641,23454364321,30253,2161,23,487824887233,19181,23]) ⟨prime46908728641,⟨prime23454364321,⟨prime30253,⟨prime2161,⟨prime23,⟨prime487824887233,⟨prime19181,⟨prime23,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,10589741,34607,7,46908728641,23454364321,30253,7]) ⟨prime4278255361,⟨prime2139127681,⟨prime10589741,⟨prime34607,⟨prime7,⟨prime46908728641,⟨prime23454364321,⟨prime30253,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,10589741,34607,7,487824887233,19181,139,7]) ⟨prime4278255361,⟨prime2139127681,⟨prime10589741,⟨prime34607,⟨prime7,⟨prime487824887233,⟨prime19181,⟨prime139,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[4278255361,2139127681,10589741,34607,103,13,46908728641,23454364321,883,13]) ⟨prime4278255361,⟨prime2139127681,⟨prime10589741,⟨prime34607,⟨prime103,⟨prime13,⟨prime46908728641,⟨prime23454364321,⟨prime883,⟨prime13,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound360 : Holds (360,7) := by
  intro n h rem
  exact lower h (by decide : 2≤360) rfl rem rows360 valid360 (by decide +kernel : cover 6 rows360 []=true)

def rows405 : List (List ℕ) := [[3,3],[11,9721,4861,11],[11,18837001,67759,11],[19,15121,7561,19],[811,7,6481,7],[331,83,7,811,7],[331,83,7,6481,7],[811,29,6481,463,29],[9721,4861,13,135433,13],[15121,7561,199,5,5],[19,5,87211,21803,79,5],[163,41,7,331,83,7],[811,29,135433,5209,521,29],[6481,463,29,135433,5209,521,29]]
theorem valid405 : Valid 405 rows405 := by
  apply valid_cons (row:=[3,3]) ⟨prime3,⟨prime3,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,9721,4861,11]) ⟨prime11,⟨prime9721,⟨prime4861,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[11,18837001,67759,11]) ⟨prime11,⟨prime18837001,⟨prime67759,⟨prime11,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,15121,7561,19]) ⟨prime19,⟨prime15121,⟨prime7561,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[811,7,6481,7]) ⟨prime811,⟨prime7,⟨prime6481,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,811,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime811,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[331,83,7,6481,7]) ⟨prime331,⟨prime83,⟨prime7,⟨prime6481,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[811,29,6481,463,29]) ⟨prime811,⟨prime29,⟨prime6481,⟨prime463,⟨prime29,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[9721,4861,13,135433,13]) ⟨prime9721,⟨prime4861,⟨prime13,⟨prime135433,⟨prime13,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[15121,7561,199,5,5]) ⟨prime15121,⟨prime7561,⟨prime199,⟨prime5,⟨prime5,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[19,5,87211,21803,79,5]) ⟨prime19,⟨prime5,⟨prime87211,⟨prime21803,⟨prime79,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[163,41,7,331,83,7]) ⟨prime163,⟨prime41,⟨prime7,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[811,29,135433,5209,521,29]) ⟨prime811,⟨prime29,⟨prime135433,⟨prime5209,⟨prime521,⟨prime29,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[6481,463,29,135433,5209,521,29]) ⟨prime6481,⟨prime463,⟨prime29,⟨prime135433,⟨prime5209,⟨prime521,⟨prime29,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound405 : Holds (405,7) := by
  intro n h rem
  exact lower h (by decide : 2≤405) rfl rem rows405 valid405 (by decide +kernel : cover 6 rows405 []=true)

def rows450 : List (List ℕ) := [[5,5],[13,181,13],[13,7,41,7],[13,7,181,7],[61,31,54001,31],[101,3,17,3],[13,7,1201,601,7],[13,8101,4051,1013,13],[41,3,109,11,3],[41,7,1201,601,7],[61,29247661,14623831,853,61],[101,3,109,11,3],[101,17,54001,67,17],[181,7,1201,601,7],[109,11,1201,601,43,11],[13,7,1321,661,331,83,7],[41,3,1321,661,331,83,3],[101,3,1321,661,331,83,3],[181,7,1321,661,331,83,7]]
theorem valid450 : Valid 450 rows450 := by
  apply valid_cons (row:=[5,5]) ⟨prime5,⟨prime5,trivial⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,181,13]) ⟨prime13,⟨prime181,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,41,7]) ⟨prime13,⟨prime7,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,181,7]) ⟨prime13,⟨prime7,⟨prime181,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61,31,54001,31]) ⟨prime61,⟨prime31,⟨prime54001,⟨prime31,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[101,3,17,3]) ⟨prime101,⟨prime3,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,1201,601,7]) ⟨prime13,⟨prime7,⟨prime1201,⟨prime601,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,8101,4051,1013,13]) ⟨prime13,⟨prime8101,⟨prime4051,⟨prime1013,⟨prime13,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,109,11,3]) ⟨prime41,⟨prime3,⟨prime109,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,7,1201,601,7]) ⟨prime41,⟨prime7,⟨prime1201,⟨prime601,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[61,29247661,14623831,853,61]) ⟨prime61,⟨prime29247661,⟨prime14623831,⟨prime853,⟨prime61,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[101,3,109,11,3]) ⟨prime101,⟨prime3,⟨prime109,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[101,17,54001,67,17]) ⟨prime101,⟨prime17,⟨prime54001,⟨prime67,⟨prime17,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[181,7,1201,601,7]) ⟨prime181,⟨prime7,⟨prime1201,⟨prime601,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[109,11,1201,601,43,11]) ⟨prime109,⟨prime11,⟨prime1201,⟨prime601,⟨prime43,⟨prime11,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[13,7,1321,661,331,83,7]) ⟨prime13,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[41,3,1321,661,331,83,3]) ⟨prime41,⟨prime3,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[101,3,1321,661,331,83,3]) ⟨prime101,⟨prime3,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[181,7,1321,661,331,83,7]) ⟨prime181,⟨prime7,⟨prime1321,⟨prime661,⟨prime331,⟨prime83,⟨prime7,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound450 : Holds (450,7) := by
  intro n h rem
  exact lower h (by decide : 2≤450) rfl rem rows450 valid450 (by decide +kernel : cover 6 rows450 []=true)

def rows504 : List (List ℕ) := [[97,7,7],[577,17,17],[257,3,54410972897,3],[577,17,3,3],[673,337,13,13],[54410972897,3,9068495483,3],[257,3,43,11,3],[257,3,577,17,3],[257,43,5153,859,43],[5153,3,859,5,3],[257,3,2017,1009,5,3],[2017,1009,5,3,101,3],[2017,1009,5,5153,859,5],[2017,1009,101,3,17,3],[2017,1009,101,3,5153,3],[2017,1009,101,17,487824887233,17],[2017,1009,101,54410972897,9068495483,101],[257,43,11,54410972897,9068495483,197,11],[2017,1009,5,54410972897,9068495483,19,5],[2017,1009,5,487824887233,19181,139,5],[5153,859,5,54410972897,9068495483,19,5]]
theorem valid504 : Valid 504 rows504 := by
  apply valid_cons (row:=[97,7,7]) ⟨prime97,⟨prime7,⟨prime7,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[577,17,17]) ⟨prime577,⟨prime17,⟨prime17,trivial⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,54410972897,3]) ⟨prime257,⟨prime3,⟨prime54410972897,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[577,17,3,3]) ⟨prime577,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[673,337,13,13]) ⟨prime673,⟨prime337,⟨prime13,⟨prime13,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[54410972897,3,9068495483,3]) ⟨prime54410972897,⟨prime3,⟨prime9068495483,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,43,11,3]) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,577,17,3]) ⟨prime257,⟨prime3,⟨prime577,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,5153,859,43]) ⟨prime257,⟨prime43,⟨prime5153,⟨prime859,⟨prime43,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5153,3,859,5,3]) ⟨prime5153,⟨prime3,⟨prime859,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,3,2017,1009,5,3]) ⟨prime257,⟨prime3,⟨prime2017,⟨prime1009,⟨prime5,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,5,3,101,3]) ⟨prime2017,⟨prime1009,⟨prime5,⟨prime3,⟨prime101,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,5,5153,859,5]) ⟨prime2017,⟨prime1009,⟨prime5,⟨prime5153,⟨prime859,⟨prime5,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,101,3,17,3]) ⟨prime2017,⟨prime1009,⟨prime101,⟨prime3,⟨prime17,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,101,3,5153,3]) ⟨prime2017,⟨prime1009,⟨prime101,⟨prime3,⟨prime5153,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,101,17,487824887233,17]) ⟨prime2017,⟨prime1009,⟨prime101,⟨prime17,⟨prime487824887233,⟨prime17,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,101,54410972897,9068495483,101]) ⟨prime2017,⟨prime1009,⟨prime101,⟨prime54410972897,⟨prime9068495483,⟨prime101,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[257,43,11,54410972897,9068495483,197,11]) ⟨prime257,⟨prime43,⟨prime11,⟨prime54410972897,⟨prime9068495483,⟨prime197,⟨prime11,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,5,54410972897,9068495483,19,5]) ⟨prime2017,⟨prime1009,⟨prime5,⟨prime54410972897,⟨prime9068495483,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[2017,1009,5,487824887233,19181,139,5]) ⟨prime2017,⟨prime1009,⟨prime5,⟨prime487824887233,⟨prime19181,⟨prime139,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  apply valid_cons (row:=[5153,859,5,54410972897,9068495483,19,5]) ⟨prime5153,⟨prime859,⟨prime5,⟨prime54410972897,⟨prime9068495483,⟨prime19,⟨prime5,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
  simp [Valid]
theorem bound504 : Holds (504,7) := by
  intro n h rem
  exact lower h (by decide : 2≤504) rfl rem rows504 valid504 (by decide +kernel : cover 6 rows504 []=true)

def entries : List Entry := [(126,7),(252,7),(270,7),(315,7),(360,7),(405,7),(450,7),(504,7)]
theorem checked : Verified entries :=
  ⟨bound126,⟨bound252,⟨bound270,⟨bound315,⟨bound360,⟨bound405,⟨bound450,⟨bound504,trivial⟩⟩⟩⟩⟩⟩⟩⟩
end RepeatedTraces7
#print axioms RepeatedTraces7.checked
