import FiniteAxisPrimes
import PrimePowerDecision

/-! Certified primes used in the decision trees for binary exponents 41 to 128. -/
namespace HighOddComponentPrimes
open FinitePrimeCertificates PrimePowerDecision
set_option maxRecDepth 32768

theorem prime2 : Nat.Prime 2 := FiniteAxisPrimes.prime2
theorem prime3 : Nat.Prime 3 := FiniteAxisPrimes.prime3
theorem prime5 : Nat.Prime 5 := FiniteAxisPrimes.prime5
theorem prime7 : Nat.Prime 7 := FiniteAxisPrimes.prime7
theorem prime11 : Nat.Prime 11 := FiniteAxisPrimes.prime11
theorem prime13 : Nat.Prime 13 := FiniteAxisPrimes.prime13
theorem prime17 : Nat.Prime 17 := FiniteAxisPrimes.prime17
theorem prime19 : Nat.Prime 19 := FiniteAxisPrimes.prime19
theorem prime23 : Nat.Prime 23 := FiniteAxisPrimes.prime23
theorem prime29 : Nat.Prime 29 := FiniteAxisPrimes.prime29
theorem prime31 : Nat.Prime 31 := FiniteAxisPrimes.prime31
theorem prime37 : Nat.Prime 37 := FiniteAxisPrimes.prime37
theorem prime41 : Nat.Prime 41 := FiniteAxisPrimes.prime41
theorem prime43 : Nat.Prime 43 := FiniteAxisPrimes.prime43
theorem prime47 : Nat.Prime 47 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime53 : Nat.Prime 53 := FiniteAxisPrimes.prime53
theorem prime59 : Nat.Prime 59 := FiniteAxisPrimes.prime59
theorem prime61 : Nat.Prime 61 := FiniteAxisPrimes.prime61
theorem prime67 : Nat.Prime 67 := FiniteAxisPrimes.prime67
theorem prime71 : Nat.Prime 71 := FiniteAxisPrimes.prime71
theorem prime73 : Nat.Prime 73 := FiniteAxisPrimes.prime73
theorem prime83 : Nat.Prime 83 := FiniteAxisPrimes.prime83
theorem prime89 : Nat.Prime 89 := FiniteAxisPrimes.prime89
theorem prime97 : Nat.Prime 97 := FiniteAxisPrimes.prime97
theorem prime101 : Nat.Prime 101 := FiniteAxisPrimes.prime101
theorem prime103 : Nat.Prime 103 := FiniteAxisPrimes.prime103
theorem prime107 : Nat.Prime 107 := FiniteAxisPrimes.prime107
theorem prime109 : Nat.Prime 109 := FiniteAxisPrimes.prime109
theorem prime113 : Nat.Prime 113 := FiniteAxisPrimes.prime113
theorem prime127 : Nat.Prime 127 := FiniteAxisPrimes.prime127
theorem prime131 : Nat.Prime 131 := FiniteAxisPrimes.prime131
theorem prime137 : Nat.Prime 137 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime139 : Nat.Prime 139 := FiniteAxisPrimes.prime139
theorem prime163 : Nat.Prime 163 := FiniteAxisPrimes.prime163
theorem prime173 : Nat.Prime 173 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime179 : Nat.Prime 179 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime181 : Nat.Prime 181 := FiniteAxisPrimes.prime181
theorem prime193 : Nat.Prime 193 := FiniteAxisPrimes.prime193
theorem prime197 : Nat.Prime 197 := FiniteAxisPrimes.prime197
theorem prime199 : Nat.Prime 199 := FiniteAxisPrimes.prime199
theorem prime223 : Nat.Prime 223 := FiniteAxisPrimes.prime223
theorem prime227 : Nat.Prime 227 := FiniteAxisPrimes.prime227
theorem prime241 : Nat.Prime 241 := FiniteAxisPrimes.prime241
theorem prime251 : Nat.Prime 251 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime257 : Nat.Prime 257 := FiniteAxisPrimes.prime257
theorem prime281 : Nat.Prime 281 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime283 : Nat.Prime 283 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime293 : Nat.Prime 293 := FiniteAxisPrimes.prime293
theorem prime337 : Nat.Prime 337 := FiniteAxisPrimes.prime337
theorem prime353 : Nat.Prime 353 := FiniteAxisPrimes.prime353
theorem prime373 : Nat.Prime 373 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime397 : Nat.Prime 397 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime463 : Nat.Prime 463 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime503 : Nat.Prime 503 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime509 : Nat.Prime 509 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime563 : Nat.Prime 563 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime601 : Nat.Prime 601 := FiniteAxisPrimes.prime601
theorem prime643 : Nat.Prime 643 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime647 : Nat.Prime 647 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime673 : Nat.Prime 673 := FiniteAxisPrimes.prime673
theorem prime683 : Nat.Prime 683 := FiniteAxisPrimes.prime683
theorem prime797 : Nat.Prime 797 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime811 : Nat.Prime 811 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime991 : Nat.Prime 991 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1097 : Nat.Prime 1097 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1123 : Nat.Prime 1123 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1217 : Nat.Prime 1217 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1231 : Nat.Prime 1231 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1429 : Nat.Prime 1429 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1499 : Nat.Prime 1499 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1553 : Nat.Prime 1553 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1759 : Nat.Prime 1759 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1783 : Nat.Prime 1783 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1787 : Nat.Prime 1787 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1801 : Nat.Prime 1801 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime1913 : Nat.Prime 1913 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime2113 : Nat.Prime 2113 := FiniteAxisPrimes.prime2113
theorem prime2179 : Nat.Prime 2179 := FiniteAxisPrimes.prime2179
theorem prime2203 : Nat.Prime 2203 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime2213 : Nat.Prime 2213 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime2351 : Nat.Prime 2351 := FiniteAxisPrimes.prime2351
theorem prime2393 : Nat.Prime 2393 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime2647 : Nat.Prime 2647 := FiniteAxisPrimes.prime2647
theorem prime2887 : Nat.Prime 2887 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime3491 : Nat.Prime 3491 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime3557 : Nat.Prime 3557 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime3821 : Nat.Prime 3821 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime4051 : Nat.Prime 4051 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime4933 : Nat.Prime 4933 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime5419 : Nat.Prime 5419 := FiniteAxisPrimes.prime5419
theorem prime5861 : Nat.Prime 5861 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime6761 : Nat.Prime 6761 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime6947 : Nat.Prime 6947 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime7019 : Nat.Prime 7019 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime8101 : Nat.Prime 8101 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime8707 : Nat.Prime 8707 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime9619 : Nat.Prime 9619 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime9871 : Nat.Prime 9871 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime12239 : Nat.Prime 12239 := FiniteAxisPrimes.prime12239
theorem prime12377 : Nat.Prime 12377 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime12497 : Nat.Prime 12497 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime14713 : Nat.Prime 14713 := FiniteAxisPrimes.prime14713
theorem prime15271 : Nat.Prime 15271 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime15643 : Nat.Prime 15643 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime16657 : Nat.Prime 16657 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime16943 : Nat.Prime 16943 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime17449 : Nat.Prime 17449 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime17657 : Nat.Prime 17657 := CoreRows.checkPrime_sound (by decide +kernel)
theorem prime27919 : Nat.Prime 27919 :=
  certify 27919 3 15 [(2,1),(3,3),(11,1),(47,1)] ⟨prime2,⟨prime3,⟨prime11,⟨prime47,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime30841 : Nat.Prime 30841 :=
  certify 30841 7 15 [(2,3),(3,1),(5,1),(257,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime257,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime31817 : Nat.Prime 31817 :=
  certify 31817 3 15 [(2,3),(41,1),(97,1)] ⟨prime2,⟨prime41,⟨prime97,trivial⟩⟩⟩ (by decide +kernel)
theorem prime36457 : Nat.Prime 36457 :=
  certify 36457 5 16 [(2,3),(3,1),(7,2),(31,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime31,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime37171 : Nat.Prime 37171 :=
  certify 37171 3 16 [(2,1),(3,2),(5,1),(7,1),(59,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,⟨prime59,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime37967 : Nat.Prime 37967 :=
  certify 37967 5 16 [(2,1),(41,1),(463,1)] ⟨prime2,⟨prime41,⟨prime463,trivial⟩⟩⟩ (by decide +kernel)
theorem prime39929 : Nat.Prime 39929 :=
  certify 39929 3 16 [(2,3),(7,1),(23,1),(31,1)] ⟨prime2,⟨prime7,⟨prime23,⟨prime31,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime41893 : Nat.Prime 41893 :=
  certify 41893 2 16 [(2,2),(3,1),(3491,1)] ⟨prime2,⟨prime3,⟨prime3491,trivial⟩⟩⟩ (by decide +kernel)
theorem prime43691 : Nat.Prime 43691 :=
  certify 43691 6 16 [(2,1),(5,1),(17,1),(257,1)] ⟨prime2,⟨prime5,⟨prime17,⟨prime257,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime46889 : Nat.Prime 46889 :=
  certify 46889 3 16 [(2,3),(5861,1)] ⟨prime2,⟨prime5861,trivial⟩⟩ (by decide +kernel)
theorem prime48817 : Nat.Prime 48817 :=
  certify 48817 5 16 [(2,4),(3,3),(113,1)] ⟨prime2,⟨prime3,⟨prime113,trivial⟩⟩⟩ (by decide +kernel)
theorem prime55837 : Nat.Prime 55837 :=
  certify 55837 5 16 [(2,2),(3,3),(11,1),(47,1)] ⟨prime2,⟨prime3,⟨prime11,⟨prime47,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime57457 : Nat.Prime 57457 :=
  certify 57457 5 16 [(2,4),(3,3),(7,1),(19,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime59393 : Nat.Prime 59393 :=
  certify 59393 5 16 [(2,11),(29,1)] ⟨prime2,⟨prime29,trivial⟩⟩ (by decide +kernel)
theorem prime61681 : Nat.Prime 61681 :=
  certify 61681 29 16 [(2,4),(3,1),(5,1),(257,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime257,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime65537 : Nat.Prime 65537 :=
  certify 65537 3 17 [(2,16)] ⟨prime2,trivial⟩ (by decide +kernel)
theorem prime65551 : Nat.Prime 65551 :=
  certify 65551 6 17 [(2,1),(3,1),(5,2),(19,1),(23,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime19,⟨prime23,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime73961 : Nat.Prime 73961 :=
  certify 73961 3 17 [(2,3),(5,1),(43,2)] ⟨prime2,⟨prime5,⟨prime43,trivial⟩⟩⟩ (by decide +kernel)
theorem prime78233 : Nat.Prime 78233 :=
  certify 78233 3 17 [(2,3),(7,1),(11,1),(127,1)] ⟨prime2,⟨prime7,⟨prime11,⟨prime127,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime101653 : Nat.Prime 101653 :=
  certify 101653 5 17 [(2,2),(3,1),(43,1),(197,1)] ⟨prime2,⟨prime3,⟨prime43,⟨prime197,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime114577 : Nat.Prime 114577 :=
  certify 114577 15 17 [(2,4),(3,1),(7,1),(11,1),(31,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime11,⟨prime31,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime115903 : Nat.Prime 115903 :=
  certify 115903 3 17 [(2,1),(3,2),(47,1),(137,1)] ⟨prime2,⟨prime3,⟨prime47,⟨prime137,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime117371 : Nat.Prime 117371 :=
  certify 117371 7 17 [(2,1),(5,1),(11,2),(97,1)] ⟨prime2,⟨prime5,⟨prime11,⟨prime97,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime129401 : Nat.Prime 129401 :=
  certify 129401 3 17 [(2,3),(5,2),(647,1)] ⟨prime2,⟨prime5,⟨prime647,trivial⟩⟩⟩ (by decide +kernel)
theorem prime131101 : Nat.Prime 131101 :=
  certify 131101 17 18 [(2,2),(3,1),(5,2),(19,1),(23,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime19,⟨prime23,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime135433 : Nat.Prime 135433 :=
  certify 135433 5 18 [(2,3),(3,4),(11,1),(19,1)] ⟨prime2,⟨prime3,⟨prime11,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime137089 : Nat.Prime 137089 := FiniteAxisPrimes.prime137089
theorem prime139537 : Nat.Prime 139537 :=
  certify 139537 5 18 [(2,4),(3,3),(17,1),(19,1)] ⟨prime2,⟨prime3,⟨prime17,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime148961 : Nat.Prime 148961 :=
  certify 148961 3 18 [(2,5),(5,1),(7,2),(19,1)] ⟨prime2,⟨prime5,⟨prime7,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime166571 : Nat.Prime 166571 :=
  certify 166571 2 18 [(2,1),(5,1),(16657,1)] ⟨prime2,⟨prime5,⟨prime16657,trivial⟩⟩⟩ (by decide +kernel)
theorem prime174763 : Nat.Prime 174763 := FiniteAxisPrimes.prime174763
theorem prime177679 : Nat.Prime 177679 :=
  certify 177679 6 18 [(2,1),(3,2),(9871,1)] ⟨prime2,⟨prime3,⟨prime9871,trivial⟩⟩⟩ (by decide +kernel)
theorem prime181549 : Nat.Prime 181549 :=
  certify 181549 6 18 [(2,2),(3,3),(41,2)] ⟨prime2,⟨prime3,⟨prime41,trivial⟩⟩⟩ (by decide +kernel)
theorem prime224771 : Nat.Prime 224771 :=
  certify 224771 6 18 [(2,1),(5,1),(7,1),(13,2),(19,1)] ⟨prime2,⟨prime5,⟨prime7,⟨prime13,⟨prime19,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime229153 : Nat.Prime 229153 :=
  certify 229153 15 18 [(2,5),(3,1),(7,1),(11,1),(31,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime11,⟨prime31,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime240073 : Nat.Prime 240073 :=
  certify 240073 5 18 [(2,3),(3,1),(7,1),(1429,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime1429,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime246241 : Nat.Prime 246241 := FiniteAxisPrimes.prime246241
theorem prime252283 : Nat.Prime 252283 :=
  certify 252283 3 18 [(2,1),(3,1),(19,1),(2213,1)] ⟨prime2,⟨prime3,⟨prime19,⟨prime2213,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime258803 : Nat.Prime 258803 :=
  certify 258803 2 18 [(2,1),(129401,1)] ⟨prime2,⟨prime129401,trivial⟩⟩ (by decide +kernel)
theorem prime268501 : Nat.Prime 268501 :=
  certify 268501 6 19 [(2,2),(3,1),(5,3),(179,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime179,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime274177 : Nat.Prime 274177 :=
  certify 274177 5 19 [(2,8),(3,2),(7,1),(17,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime279073 : Nat.Prime 279073 :=
  certify 279073 10 19 [(2,5),(3,3),(17,1),(19,1)] ⟨prime2,⟨prime3,⟨prime17,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime281833 : Nat.Prime 281833 := FiniteAxisPrimes.prime281833
theorem prime290657 : Nat.Prime 290657 :=
  certify 290657 3 19 [(2,5),(31,1),(293,1)] ⟨prime2,⟨prime31,⟨prime293,trivial⟩⟩⟩ (by decide +kernel)
theorem prime335021 : Nat.Prime 335021 :=
  certify 335021 2 19 [(2,2),(5,1),(7,1),(2393,1)] ⟨prime2,⟨prime5,⟨prime7,⟨prime2393,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime354689 : Nat.Prime 354689 :=
  certify 354689 3 19 [(2,7),(17,1),(163,1)] ⟨prime2,⟨prime17,⟨prime163,trivial⟩⟩⟩ (by decide +kernel)
theorem prime414721 : Nat.Prime 414721 :=
  certify 414721 13 19 [(2,10),(3,4),(5,1)] ⟨prime2,⟨prime3,⟨prime5,trivial⟩⟩⟩ (by decide +kernel)
theorem prime453823 : Nat.Prime 453823 :=
  certify 453823 5 19 [(2,1),(3,1),(43,1),(1759,1)] ⟨prime2,⟨prime3,⟨prime43,⟨prime1759,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime672127 : Nat.Prime 672127 :=
  certify 672127 5 20 [(2,1),(3,1),(7,1),(13,1),(1231,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime13,⟨prime1231,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime747619 : Nat.Prime 747619 :=
  certify 747619 17 20 [(2,1),(3,1),(53,1),(2351,1)] ⟨prime2,⟨prime3,⟨prime53,⟨prime2351,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime807997 : Nat.Prime 807997 :=
  certify 807997 2 20 [(2,2),(3,1),(7,1),(9619,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime9619,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime858001 : Nat.Prime 858001 := FiniteAxisPrimes.prime858001
theorem prime933019 : Nat.Prime 933019 :=
  certify 933019 3 20 [(2,1),(3,1),(23,1),(6761,1)] ⟨prime2,⟨prime3,⟨prime23,⟨prime6761,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime1016581 : Nat.Prime 1016581 :=
  certify 1016581 2 20 [(2,2),(3,1),(5,1),(16943,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime16943,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime1020797 : Nat.Prime 1020797 :=
  certify 1020797 2 20 [(2,2),(7,1),(36457,1)] ⟨prime2,⟨prime7,⟨prime36457,trivial⟩⟩⟩ (by decide +kernel)
theorem prime1058389 : Nat.Prime 1058389 :=
  certify 1058389 2 21 [(2,2),(3,1),(89,1),(991,1)] ⟨prime2,⟨prime3,⟨prime89,⟨prime991,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime1331299 : Nat.Prime 1331299 :=
  certify 1331299 2 21 [(2,1),(3,2),(73961,1)] ⟨prime2,⟨prime3,⟨prime73961,trivial⟩⟩⟩ (by decide +kernel)
theorem prime1440437 : Nat.Prime 1440437 :=
  certify 1440437 2 21 [(2,2),(73,1),(4933,1)] ⟨prime2,⟨prime73,⟨prime4933,trivial⟩⟩⟩ (by decide +kernel)
theorem prime1535813 : Nat.Prime 1535813 := FiniteAxisPrimes.prime1535813
theorem prime1675721 : Nat.Prime 1675721 :=
  certify 1675721 3 21 [(2,3),(5,1),(41893,1)] ⟨prime2,⟨prime5,⟨prime41893,trivial⟩⟩⟩ (by decide +kernel)
theorem prime1677019 : Nat.Prime 1677019 :=
  certify 1677019 2 21 [(2,1),(3,1),(7,1),(39929,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime39929,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime2620619 : Nat.Prime 2620619 :=
  certify 2620619 2 22 [(2,1),(7,2),(11,2),(13,1),(17,1)] ⟨prime2,⟨prime7,⟨prime11,⟨prime13,⟨prime17,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime2796203 : Nat.Prime 2796203 :=
  certify 2796203 5 22 [(2,1),(23,1),(89,1),(683,1)] ⟨prime2,⟨prime23,⟨prime89,⟨prime683,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime2991673 : Nat.Prime 2991673 :=
  certify 2991673 7 22 [(2,3),(3,2),(37,1),(1123,1)] ⟨prime2,⟨prime3,⟨prime37,⟨prime1123,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime2998279 : Nat.Prime 2998279 :=
  certify 2998279 3 22 [(2,1),(3,2),(166571,1)] ⟨prime2,⟨prime3,⟨prime166571,trivial⟩⟩⟩ (by decide +kernel)
theorem prime3033169 : Nat.Prime 3033169 :=
  certify 3033169 7 22 [(2,4),(3,1),(29,1),(2179,1)] ⟨prime2,⟨prime3,⟨prime29,⟨prime2179,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime3350209 : Nat.Prime 3350209 :=
  certify 3350209 13 22 [(2,6),(3,1),(17449,1)] ⟨prime2,⟨prime3,⟨prime17449,trivial⟩⟩⟩ (by decide +kernel)
theorem prime5241239 : Nat.Prime 5241239 :=
  certify 5241239 11 23 [(2,1),(2620619,1)] ⟨prime2,⟨prime2620619,trivial⟩⟩ (by decide +kernel)
theorem prime6700417 : Nat.Prime 6700417 :=
  certify 6700417 5 23 [(2,7),(3,1),(17449,1)] ⟨prime2,⟨prime3,⟨prime17449,trivial⟩⟩⟩ (by decide +kernel)
theorem prime6939437 : Nat.Prime 6939437 :=
  certify 6939437 2 23 [(2,2),(7,1),(139,1),(1783,1)] ⟨prime2,⟨prime7,⟨prime139,⟨prime1783,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime7327657 : Nat.Prime 7327657 := FiniteAxisPrimes.prime7327657
theorem prime14102411 : Nat.Prime 14102411 :=
  certify 14102411 2 24 [(2,1),(5,1),(7,1),(29,1),(6947,1)] ⟨prime2,⟨prime5,⟨prime7,⟨prime29,⟨prime6947,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime15358129 : Nat.Prime 15358129 := FiniteAxisPrimes.prime15358129
theorem prime18837001 : Nat.Prime 18837001 :=
  certify 18837001 19 25 [(2,3),(3,2),(5,3),(7,1),(13,1),(23,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,⟨prime13,⟨prime23,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime20846431 : Nat.Prime 20846431 :=
  certify 20846431 3 25 [(2,1),(3,3),(5,1),(11,1),(7019,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime11,⟨prime7019,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime21321481 : Nat.Prime 21321481 :=
  certify 21321481 7 25 [(2,3),(3,1),(5,1),(177679,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime177679,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime21427369 : Nat.Prime 21427369 :=
  certify 21427369 7 25 [(2,3),(3,1),(251,1),(3557,1)] ⟨prime2,⟨prime3,⟨prime251,⟨prime3557,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime22253377 : Nat.Prime 22253377 :=
  certify 22253377 5 25 [(2,6),(3,1),(115903,1)] ⟨prime2,⟨prime3,⟨prime115903,trivial⟩⟩⟩ (by decide +kernel)
theorem prime22623917 : Nat.Prime 22623917 :=
  certify 22623917 2 25 [(2,2),(7,1),(807997,1)] ⟨prime2,⟨prime7,⟨prime807997,trivial⟩⟩⟩ (by decide +kernel)
theorem prime33268033 : Nat.Prime 33268033 :=
  certify 33268033 5 25 [(2,6),(3,2),(7,1),(37,1),(223,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime37,⟨prime223,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime38381927 : Nat.Prime 38381927 :=
  certify 38381927 5 26 [(2,1),(11,2),(199,1),(797,1)] ⟨prime2,⟨prime11,⟨prime199,⟨prime797,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime48795889 : Nat.Prime 48795889 :=
  certify 48795889 17 26 [(2,4),(3,1),(1016581,1)] ⟨prime2,⟨prime3,⟨prime1016581,trivial⟩⟩⟩ (by decide +kernel)
theorem prime55515497 : Nat.Prime 55515497 :=
  certify 55515497 3 26 [(2,3),(6939437,1)] ⟨prime2,⟨prime6939437,trivial⟩⟩ (by decide +kernel)
theorem prime56409643 : Nat.Prime 56409643 :=
  certify 56409643 3 26 [(2,1),(3,3),(71,1),(14713,1)] ⟨prime2,⟨prime3,⟨prime71,⟨prime14713,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime62020897 : Nat.Prime 62020897 :=
  certify 62020897 15 26 [(2,5),(3,1),(7,1),(17,1),(61,1),(89,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime17,⟨prime61,⟨prime89,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime67254877 : Nat.Prime 67254877 :=
  certify 67254877 2 27 [(2,2),(3,2),(13,1),(131,1),(1097,1)] ⟨prime2,⟨prime3,⟨prime13,⟨prime131,⟨prime1097,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime97591777 : Nat.Prime 97591777 :=
  certify 97591777 7 27 [(2,5),(3,1),(1016581,1)] ⟨prime2,⟨prime3,⟨prime1016581,trivial⟩⟩⟩ (by decide +kernel)
theorem prime104124649 : Nat.Prime 104124649 := FiniteAxisPrimes.prime104124649
theorem prime107367629 : Nat.Prime 107367629 := FiniteAxisPrimes.prime107367629
theorem prime119782433 : Nat.Prime 119782433 :=
  certify 119782433 3 27 [(2,5),(7,1),(11,1),(173,1),(281,1)] ⟨prime2,⟨prime7,⟨prime11,⟨prime173,⟨prime281,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime307055417 : Nat.Prime 307055417 :=
  certify 307055417 3 29 [(2,3),(38381927,1)] ⟨prime2,⟨prime38381927,trivial⟩⟩ (by decide +kernel)
theorem prime408485041 : Nat.Prime 408485041 :=
  certify 408485041 14 29 [(2,4),(3,1),(5,1),(643,1),(2647,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime643,⟨prime2647,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime529510939 : Nat.Prime 529510939 :=
  certify 529510939 3 29 [(2,1),(3,1),(11,1),(31,1),(258803,1)] ⟨prime2,⟨prime3,⟨prime11,⟨prime31,⟨prime258803,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime536903681 : Nat.Prime 536903681 :=
  certify 536903681 7 30 [(2,15),(5,1),(29,1),(113,1)] ⟨prime2,⟨prime5,⟨prime29,⟨prime113,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime586477649 : Nat.Prime 586477649 :=
  certify 586477649 3 30 [(2,4),(53,1),(181,1),(3821,1)] ⟨prime2,⟨prime53,⟨prime181,⟨prime3821,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime636190001 : Nat.Prime 636190001 :=
  certify 636190001 3 30 [(2,4),(5,4),(113,1),(563,1)] ⟨prime2,⟨prime5,⟨prime113,⟨prime563,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime974510869 : Nat.Prime 974510869 :=
  certify 974510869 2 30 [(2,2),(3,1),(61,1),(1331299,1)] ⟨prime2,⟨prime3,⟨prime61,⟨prime1331299,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime1221691517 : Nat.Prime 1221691517 :=
  certify 1221691517 2 31 [(2,2),(673,1),(453823,1)] ⟨prime2,⟨prime673,⟨prime453823,trivial⟩⟩⟩ (by decide +kernel)
theorem prime2015036747 : Nat.Prime 2015036747 :=
  certify 2015036747 2 31 [(2,1),(1499,1),(672127,1)] ⟨prime2,⟨prime1499,⟨prime672127,trivial⟩⟩⟩ (by decide +kernel)
theorem prime2385608807 : Nat.Prime 2385608807 :=
  certify 2385608807 5 32 [(2,1),(7,2),(23,1),(1058389,1)] ⟨prime2,⟨prime7,⟨prime23,⟨prime1058389,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime2931542417 : Nat.Prime 2931542417 :=
  certify 2931542417 3 32 [(2,4),(11,1),(1913,1),(8707,1)] ⟨prime2,⟨prime11,⟨prime1913,⟨prime8707,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime7484047069 : Nat.Prime 7484047069 :=
  certify 7484047069 10 33 [(2,2),(3,1),(47,1),(283,1),(46889,1)] ⟨prime2,⟨prime3,⟨prime47,⟨prime283,⟨prime46889,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime8831418697 : Nat.Prime 8831418697 :=
  certify 8831418697 15 34 [(2,3),(3,2),(41,1),(2991673,1)] ⟨prime2,⟨prime3,⟨prime41,⟨prime2991673,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime165768537521 : Nat.Prime 165768537521 :=
  certify 165768537521 3 38 [(2,4),(5,1),(47,1),(2887,1),(15271,1)] ⟨prime2,⟨prime5,⟨prime47,⟨prime2887,⟨prime15271,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime194247044059 : Nat.Prime 194247044059 :=
  certify 194247044059 10 38 [(2,1),(3,1),(1553,1),(20846431,1)] ⟨prime2,⟨prime3,⟨prime1553,⟨prime20846431,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime415141630193 : Nat.Prime 415141630193 := FiniteAxisPrimes.prime415141630193
theorem prime733803839347 : Nat.Prime 733803839347 :=
  certify 733803839347 2 40 [(2,1),(3,1),(2203,1),(55515497,1)] ⟨prime2,⟨prime3,⟨prime2203,⟨prime55515497,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime1275445943747 : Nat.Prime 1275445943747 :=
  certify 1275445943747 2 41 [(2,1),(13,1),(227,1),(12239,1),(17657,1)] ⟨prime2,⟨prime13,⟨prime227,⟨prime12239,⟨prime17657,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime2932031007403 : Nat.Prime 2932031007403 := FiniteAxisPrimes.prime2932031007403
theorem prime4363953127297 : Nat.Prime 4363953127297 :=
  certify 4363953127297 5 42 [(2,7),(3,1),(7,2),(127,1),(337,1),(5419,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime127,⟨prime337,⟨prime5419,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime5112697847507 : Nat.Prime 5112697847507 :=
  certify 5112697847507 2 43 [(2,1),(43,1),(1787,1),(33268033,1)] ⟨prime2,⟨prime43,⟨prime1787,⟨prime33268033,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime6713103182899 : Nat.Prime 6713103182899 :=
  certify 6713103182899 19 43 [(2,1),(3,1),(7,1),(67,1),(2385608807,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime67,⟨prime2385608807,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime13562889751591 : Nat.Prime 13562889751591 :=
  certify 13562889751591 6 44 [(2,1),(3,1),(5,1),(503,1),(15643,1),(57457,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime503,⟨prime15643,⟨prime57457,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime13952598148481 : Nat.Prime 13952598148481 :=
  certify 13952598148481 3 44 [(2,7),(5,1),(71,1),(307055417,1)] ⟨prime2,⟨prime5,⟨prime71,⟨prime307055417,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime19616871237013 : Nat.Prime 19616871237013 :=
  certify 19616871237013 2 45 [(2,2),(3,3),(7,1),(1217,1),(21321481,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime1217,⟨prime21321481,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime28059810762433 : Nat.Prime 28059810762433 :=
  certify 28059810762433 5 45 [(2,6),(3,1),(41,1),(53,1),(67254877,1)] ⟨prime2,⟨prime3,⟨prime41,⟨prime53,⟨prime67254877,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime67280421310721 : Nat.Prime 67280421310721 :=
  certify 67280421310721 3 46 [(2,8),(5,1),(47,1),(373,1),(2998279,1)] ⟨prime2,⟨prime5,⟨prime47,⟨prime373,⟨prime2998279,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime1247165304681299 : Nat.Prime 1247165304681299 :=
  certify 1247165304681299 2 51 [(2,1),(71,1),(1675721,1),(5241239,1)] ⟨prime2,⟨prime71,⟨prime1675721,⟨prime5241239,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime24943306093625981 : Nat.Prime 24943306093625981 :=
  certify 24943306093625981 2 55 [(2,2),(5,1),(1247165304681299,1)] ⟨prime2,⟨prime5,⟨prime1247165304681299,trivial⟩⟩⟩ (by decide +kernel)
theorem prime59649589127497217 : Nat.Prime 59649589127497217 := FiniteAxisPrimes.prime59649589127497217
theorem prime324942424281449593 : Nat.Prime 324942424281449593 :=
  certify 324942424281449593 5 59 [(2,3),(3,1),(17,1),(509,1),(933019,1),(1677019,1)] ⟨prime2,⟨prime3,⟨prime17,⟨prime509,⟨prime933019,⟨prime1677019,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime448979509685267657 : Nat.Prime 448979509685267657 :=
  certify 448979509685267657 3 59 [(2,3),(59,2),(83,1),(194247044059,1)] ⟨prime2,⟨prime59,⟨prime83,⟨prime194247044059,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime768614336404564651 : Nat.Prime 768614336404564651 := FiniteAxisPrimes.prime768614336404564651
theorem prime1795918038741070627 : Nat.Prime 1795918038741070627 :=
  certify 1795918038741070627 3 61 [(2,1),(3,1),(73,1),(811,1),(12377,1),(408485041,1)] ⟨prime2,⟨prime3,⟨prime73,⟨prime811,⟨prime12377,⟨prime408485041,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime8142767081771726171 : Nat.Prime 8142767081771726171 :=
  certify 8142767081771726171 6 63 [(2,1),(5,1),(13,1),(31,1),(103,1),(19616871237013,1)] ⟨prime2,⟨prime5,⟨prime13,⟨prime31,⟨prime103,⟨prime19616871237013,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime407477800048937789623 : Nat.Prime 407477800048937789623 :=
  certify 407477800048937789623 3 69 [(2,1),(3,1),(11,1),(19,1),(324942424281449593,1)] ⟨prime2,⟨prime3,⟨prime11,⟨prime19,⟨prime324942424281449593,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime5704689200685129054721 : Nat.Prime 5704689200685129054721 :=
  certify 5704689200685129054721 21 73 [(2,9),(3,5),(5,1),(12497,1),(733803839347,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime12497,⟨prime733803839347,trivial⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime201487636602438195784363 : Nat.Prime 201487636602438195784363 := FiniteAxisPrimes.prime201487636602438195784363
theorem prime2077756847362348863128179 : Nat.Prime 2077756847362348863128179 :=
  certify 2077756847362348863128179 3 81 [(2,1),(3,1),(29,1),(109,1),(21427369,1),(5112697847507,1)] ⟨prime2,⟨prime3,⟨prime29,⟨prime109,⟨prime21427369,⟨prime5112697847507,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime3930642404161115957412877 : Nat.Prime 3930642404161115957412877 :=
  certify 3930642404161115957412877 5 82 [(2,2),(3,2),(71,1),(747619,1),(1020797,1),(2015036747,1)] ⟨prime2,⟨prime3,⟨prime71,⟨prime747619,⟨prime1020797,⟨prime2015036747,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime291280009243618888211558641 : Nat.Prime 291280009243618888211558641 :=
  certify 291280009243618888211558641 17 88 [(2,4),(3,1),(5,1),(23,1),(89,1),(353,1),(397,1),(683,1),(2113,1),(2931542417,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime23,⟨prime89,⟨prime353,⟨prime397,⟨prime683,⟨prime2113,⟨prime2931542417,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime9864985215783886392970452961 : Nat.Prime 9864985215783886392970452961 :=
  certify 9864985215783886392970452961 22 93 [(2,5),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,⟨prime13,⟨prime17,⟨prime97,⟨prime193,⟨prime241,⟨prime673,⟨prime65537,⟨prime22253377,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime19729970431567772785940905921 : Nat.Prime 19729970431567772785940905921 :=
  certify 19729970431567772785940905921 22 94 [(2,6),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,⟨prime13,⟨prime17,⟨prime97,⟨prime193,⟨prime241,⟨prime673,⟨prime65537,⟨prime22253377,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime39459940863135545571881811841 : Nat.Prime 39459940863135545571881811841 :=
  certify 39459940863135545571881811841 23 95 [(2,7),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,⟨prime13,⟨prime17,⟨prime97,⟨prime193,⟨prime241,⟨prime673,⟨prime65537,⟨prime22253377,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime78919881726271091143763623681 : Nat.Prime 78919881726271091143763623681 :=
  certify 78919881726271091143763623681 47 96 [(2,8),(3,2),(5,1),(7,1),(13,1),(17,1),(97,1),(193,1),(241,1),(673,1),(65537,1),(22253377,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,⟨prime13,⟨prime17,⟨prime97,⟨prime193,⟨prime241,⟨prime673,⟨prime65537,⟨prime22253377,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime84115747449047881488635567801 : Nat.Prime 84115747449047881488635567801 :=
  certify 84115747449047881488635567801 3 97 [(2,3),(5,2),(107,1),(3930642404161115957412877,1)] ⟨prime2,⟨prime5,⟨prime107,⟨prime3930642404161115957412877,trivial⟩⟩⟩⟩ (by decide +kernel)
theorem prime845100400152152934331135470251 : Nat.Prime 845100400152152934331135470251 :=
  certify 845100400152152934331135470251 6 100 [(2,1),(5,3),(11,1),(31,1),(41,1),(101,1),(251,1),(601,1),(1801,1),(4051,1),(8101,1),(268501,1)] ⟨prime2,⟨prime5,⟨prime11,⟨prime31,⟨prime41,⟨prime101,⟨prime251,⟨prime601,⟨prime1801,⟨prime4051,⟨prime8101,⟨prime268501,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem prime56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := FiniteAxisPrimes.prime56713727820156410577229101238628035243

def table : List ℕ := [27919,30841,31817,37171,37967,43691,48817,55837,59393,61681,65537,65551,78233,101653,114577,117371,131101,135433,137089,139537,148961,174763,181549,224771,229153,240073,246241,252283,274177,279073,281833,290657,335021,354689,414721,858001,1440437,1535813,2796203,3033169,3350209,6700417,7327657,14102411,15358129,18837001,22623917,48795889,56409643,62020897,97591777,104124649,107367629,119782433,529510939,536903681,586477649,636190001,974510869,1221691517,2931542417,7484047069,8831418697,165768537521,415141630193,1275445943747,2932031007403,4363953127297,6713103182899,13562889751591,13952598148481,28059810762433,67280421310721,24943306093625981,59649589127497217,448979509685267657,768614336404564651,1795918038741070627,8142767081771726171,407477800048937789623,5704689200685129054721,201487636602438195784363,2077756847362348863128179,291280009243618888211558641,9864985215783886392970452961,19729970431567772785940905921,39459940863135545571881811841,78919881726271091143763623681,84115747449047881488635567801,845100400152152934331135470251,56713727820156410577229101238628035243]
private theorem entries : AxisCollisionCertificates.primePath table :=
  ⟨prime27919,⟨prime30841,⟨prime31817,⟨prime37171,⟨prime37967,⟨prime43691,⟨prime48817,⟨prime55837,⟨prime59393,⟨prime61681,⟨prime65537,⟨prime65551,⟨prime78233,⟨prime101653,⟨prime114577,⟨prime117371,⟨prime131101,⟨prime135433,⟨prime137089,⟨prime139537,⟨prime148961,⟨prime174763,⟨prime181549,⟨prime224771,⟨prime229153,⟨prime240073,⟨prime246241,⟨prime252283,⟨prime274177,⟨prime279073,⟨prime281833,⟨prime290657,⟨prime335021,⟨prime354689,⟨prime414721,⟨prime858001,⟨prime1440437,⟨prime1535813,⟨prime2796203,⟨prime3033169,⟨prime3350209,⟨prime6700417,⟨prime7327657,⟨prime14102411,⟨prime15358129,⟨prime18837001,⟨prime22623917,⟨prime48795889,⟨prime56409643,⟨prime62020897,⟨prime97591777,⟨prime104124649,⟨prime107367629,⟨prime119782433,⟨prime529510939,⟨prime536903681,⟨prime586477649,⟨prime636190001,⟨prime974510869,⟨prime1221691517,⟨prime2931542417,⟨prime7484047069,⟨prime8831418697,⟨prime165768537521,⟨prime415141630193,⟨prime1275445943747,⟨prime2932031007403,⟨prime4363953127297,⟨prime6713103182899,⟨prime13562889751591,⟨prime13952598148481,⟨prime28059810762433,⟨prime67280421310721,⟨prime24943306093625981,⟨prime59649589127497217,⟨prime448979509685267657,⟨prime768614336404564651,⟨prime1795918038741070627,⟨prime8142767081771726171,⟨prime407477800048937789623,⟨prime5704689200685129054721,⟨prime201487636602438195784363,⟨prime2077756847362348863128179,⟨prime291280009243618888211558641,⟨prime9864985215783886392970452961,⟨prime19729970431567772785940905921,⟨prime39459940863135545571881811841,⟨prime78919881726271091143763623681,⟨prime84115747449047881488635567801,⟨prime845100400152152934331135470251,⟨prime56713727820156410577229101238628035243,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
def test := trialOrList table
theorem valid {p : ℕ} (ok : test p=true) : Nat.Prime p := trialOrList_sound entries ok

end HighOddComponentPrimes
#print axioms HighOddComponentPrimes.valid
