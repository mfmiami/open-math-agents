import ModularFactorCertificates
import FermatLayerCertificates

/-! Fermat divisors and their descendant-prime collisions. The checks use only arithmetic modulo each listed divisor. -/
namespace HigherFermatLayers
open PrimeCoordinates AxisCollisionCertificates FiniteAxisPrimes ModularFactorCertificates
set_option maxRecDepth 8192

private theorem prime47 : Nat.Prime 47 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime137 : Nat.Prime 137 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime149 : Nat.Prime 149 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime173 : Nat.Prime 173 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime179 : Nat.Prime 179 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime401 : Nat.Prime 401 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime431 : Nat.Prime 431 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime439 : Nat.Prime 439 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime503 : Nat.Prime 503 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime701 : Nat.Prime 701 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime877 : Nat.Prime 877 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime941 : Nat.Prime 941 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime991 : Nat.Prime 991 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime1063 : Nat.Prime 1063 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime1103 : Nat.Prime 1103 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime1201 : Nat.Prime 1201 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime1217 : Nat.Prime 1217 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime1439 : Nat.Prime 1439 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime1571 : Nat.Prime 1571 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime1801 : Nat.Prime 1801 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime2719 : Nat.Prime 2719 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime3019 : Nat.Prime 3019 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime3463 : Nat.Prime 3463 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime3467 : Nat.Prime 3467 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime5227 : Nat.Prime 5227 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime6269 : Nat.Prime 6269 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime6389 : Nat.Prime 6389 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime15377 : Nat.Prime 15377 := CoreRows.checkPrime_sound (by decide +kernel)

private theorem prime22433 : Nat.Prime 22433 :=
  FinitePrimeCertificates.certify 22433 3 15 [(2,5),(701,1)] ⟨prime2,⟨prime701,trivial⟩⟩ (by decide +kernel)

private theorem prime27647 : Nat.Prime 27647 :=
  FinitePrimeCertificates.certify 27647 5 15 [(2,1),(23,1),(601,1)] ⟨prime2,⟨prime23,⟨prime601,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime33629 : Nat.Prime 33629 :=
  FinitePrimeCertificates.certify 33629 2 16 [(2,2),(7,1),(1201,1)] ⟨prime2,⟨prime7,⟨prime1201,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime48413 : Nat.Prime 48413 :=
  FinitePrimeCertificates.certify 48413 2 16 [(2,2),(7,2),(13,1),(19,1)] ⟨prime2,⟨prime7,⟨prime13,⟨prime19,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime50153 : Nat.Prime 50153 :=
  FinitePrimeCertificates.certify 50153 3 16 [(2,3),(6269,1)] ⟨prime2,⟨prime6269,trivial⟩⟩ (by decide +kernel)

private theorem prime57223 : Nat.Prime 57223 :=
  FinitePrimeCertificates.certify 57223 3 16 [(2,1),(3,2),(11,1),(17,2)] ⟨prime2,⟨prime3,⟨prime11,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime165883 : Nat.Prime 165883 :=
  FinitePrimeCertificates.certify 165883 2 18 [(2,1),(3,1),(27647,1)] ⟨prime2,⟨prime3,⟨prime27647,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime188107 : Nat.Prime 188107 :=
  FinitePrimeCertificates.certify 188107 3 18 [(2,1),(3,1),(107,1),(293,1)] ⟨prime2,⟨prime3,⟨prime107,⟨prime293,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime274069 : Nat.Prime 274069 :=
  FinitePrimeCertificates.certify 274069 2 19 [(2,2),(3,2),(23,1),(331,1)] ⟨prime2,⟨prime3,⟨prime23,⟨prime331,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime291271 : Nat.Prime 291271 :=
  FinitePrimeCertificates.certify 291271 15 19 [(2,1),(3,1),(5,1),(7,1),(19,1),(73,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,⟨prime19,⟨prime73,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime295319 : Nat.Prime 295319 :=
  FinitePrimeCertificates.certify 295319 13 19 [(2,1),(149,1),(991,1)] ⟨prime2,⟨prime149,⟨prime991,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime314063 : Nat.Prime 314063 :=
  FinitePrimeCertificates.certify 314063 5 19 [(2,1),(7,1),(22433,1)] ⟨prime2,⟨prime7,⟨prime22433,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime518411 : Nat.Prime 518411 :=
  FinitePrimeCertificates.certify 518411 2 19 [(2,1),(5,1),(47,1),(1103,1)] ⟨prime2,⟨prime5,⟨prime47,⟨prime1103,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime536699 : Nat.Prime 536699 :=
  FinitePrimeCertificates.certify 536699 2 20 [(2,1),(149,1),(1801,1)] ⟨prime2,⟨prime149,⟨prime1801,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime553309 : Nat.Prime 553309 :=
  FinitePrimeCertificates.certify 553309 6 20 [(2,2),(3,1),(7,2),(941,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime941,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime628127 : Nat.Prime 628127 :=
  FinitePrimeCertificates.certify 628127 5 20 [(2,1),(314063,1)] ⟨prime2,⟨prime314063,trivial⟩⟩ (by decide +kernel)

private theorem prime752107 : Nat.Prime 752107 :=
  FinitePrimeCertificates.certify 752107 2 20 [(2,1),(3,1),(103,1),(1217,1)] ⟨prime2,⟨prime3,⟨prime103,⟨prime1217,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime845309 : Nat.Prime 845309 :=
  FinitePrimeCertificates.certify 845309 2 20 [(2,2),(17,1),(31,1),(401,1)] ⟨prime2,⟨prime17,⟨prime31,⟨prime401,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime1715533 : Nat.Prime 1715533 :=
  FinitePrimeCertificates.certify 1715533 11 21 [(2,2),(3,1),(7,1),(13,1),(1571,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime13,⟨prime1571,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime2252461 : Nat.Prime 2252461 :=
  FinitePrimeCertificates.certify 2252461 2 22 [(2,2),(3,1),(5,1),(7,1),(31,1),(173,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,⟨prime31,⟨prime173,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime2821517 : Nat.Prime 2821517 :=
  FinitePrimeCertificates.certify 2821517 2 22 [(2,2),(449,1),(1571,1)] ⟨prime2,⟨prime449,⟨prime1571,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime3495253 : Nat.Prime 3495253 :=
  FinitePrimeCertificates.certify 3495253 2 22 [(2,2),(3,1),(291271,1)] ⟨prime2,⟨prime3,⟨prime291271,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime3653777 : Nat.Prime 3653777 :=
  FinitePrimeCertificates.certify 3653777 3 22 [(2,4),(7,1),(17,1),(19,1),(101,1)] ⟨prime2,⟨prime7,⟨prime17,⟨prime19,⟨prime101,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime5613799 : Nat.Prime 5613799 :=
  FinitePrimeCertificates.certify 5613799 15 23 [(2,1),(3,1),(179,1),(5227,1)] ⟨prime2,⟨prime3,⟨prime179,⟨prime5227,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime5736551 : Nat.Prime 5736551 :=
  FinitePrimeCertificates.certify 5736551 7 23 [(2,1),(5,2),(31,1),(3701,1)] ⟨prime2,⟨prime5,⟨prime31,⟨prime3701,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime9318347 : Nat.Prime 9318347 :=
  FinitePrimeCertificates.certify 9318347 2 24 [(2,1),(17,1),(274069,1)] ⟨prime2,⟨prime17,⟨prime274069,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime9959563 : Nat.Prime 9959563 :=
  FinitePrimeCertificates.certify 9959563 2 24 [(2,1),(3,2),(553309,1)] ⟨prime2,⟨prime3,⟨prime553309,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime13631489 : Nat.Prime 13631489 :=
  FinitePrimeCertificates.certify 13631489 15 24 [(2,20),(13,1)] ⟨prime2,⟨prime13,trivial⟩⟩ (by decide +kernel)

private theorem prime13981013 : Nat.Prime 13981013 :=
  FinitePrimeCertificates.certify 13981013 2 24 [(2,2),(3495253,1)] ⟨prime2,⟨prime3495253,trivial⟩⟩ (by decide +kernel)

private theorem prime27536591 : Nat.Prime 27536591 :=
  FinitePrimeCertificates.certify 27536591 11 25 [(2,1),(5,1),(431,1),(6389,1)] ⟨prime2,⟨prime5,⟨prime431,⟨prime6389,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime27962027 : Nat.Prime 27962027 :=
  FinitePrimeCertificates.certify 27962027 2 25 [(2,1),(13981013,1)] ⟨prime2,⟨prime13981013,trivial⟩⟩ (by decide +kernel)

private theorem prime167772161 : Nat.Prime 167772161 :=
  FinitePrimeCertificates.certify 167772161 3 28 [(2,25),(5,1)] ⟨prime2,⟨prime5,trivial⟩⟩ (by decide +kernel)

private theorem prime603867617 : Nat.Prime 603867617 :=
  FinitePrimeCertificates.certify 603867617 3 30 [(2,5),(11,1),(1715533,1)] ⟨prime2,⟨prime11,⟨prime1715533,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime825753601 : Nat.Prime 825753601 :=
  FinitePrimeCertificates.certify 825753601 23 30 [(2,19),(3,2),(5,2),(7,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime1009632977 : Nat.Prime 1009632977 :=
  FinitePrimeCertificates.certify 1009632977 3 30 [(2,4),(11,1),(5736551,1)] ⟨prime2,⟨prime11,⟨prime5736551,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime1045429261 : Nat.Prime 1045429261 :=
  FinitePrimeCertificates.certify 1045429261 6 30 [(2,2),(3,1),(5,1),(59,1),(295319,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime59,⟨prime295319,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime1214251009 : Nat.Prime 1214251009 :=
  FinitePrimeCertificates.certify 1214251009 7 31 [(2,21),(3,1),(193,1)] ⟨prime2,⟨prime3,⟨prime193,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime2937316727 : Nat.Prime 2937316727 :=
  FinitePrimeCertificates.certify 2937316727 5 32 [(2,1),(2833,1),(518411,1)] ⟨prime2,⟨prime2833,⟨prime518411,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime9661881871 : Nat.Prime 9661881871 :=
  FinitePrimeCertificates.certify 9661881871 11 34 [(2,1),(3,2),(5,1),(127,1),(845309,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime127,⟨prime845309,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime52795084261 : Nat.Prime 52795084261 :=
  FinitePrimeCertificates.certify 52795084261 11 36 [(2,2),(3,1),(5,1),(15377,1),(57223,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime15377,⟨prime57223,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime70525124609 : Nat.Prime 70525124609 :=
  FinitePrimeCertificates.certify 70525124609 3 37 [(2,21),(33629,1)] ⟨prime2,⟨prime33629,trivial⟩⟩ (by decide +kernel)

private theorem prime140091319777 : Nat.Prime 140091319777 :=
  FinitePrimeCertificates.certify 140091319777 10 38 [(2,5),(3,1),(2719,1),(536699,1)] ⟨prime2,⟨prime3,⟨prime2719,⟨prime536699,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime2710954639361 : Nat.Prime 2710954639361 :=
  FinitePrimeCertificates.certify 2710954639361 3 42 [(2,16),(5,1),(11,1),(752107,1)] ⟨prime2,⟨prime5,⟨prime11,⟨prime752107,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime4485296422913 : Nat.Prime 4485296422913 :=
  FinitePrimeCertificates.certify 4485296422913 3 43 [(2,23),(503,1),(1063,1)] ⟨prime2,⟨prime503,⟨prime1063,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime12704513261569 : Nat.Prime 12704513261569 :=
  FinitePrimeCertificates.certify 12704513261569 11 44 [(2,33),(3,1),(17,1),(29,1)] ⟨prime2,⟨prime3,⟨prime17,⟨prime29,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime12810187352747 : Nat.Prime 12810187352747 :=
  FinitePrimeCertificates.certify 12810187352747 2 44 [(2,1),(7,2),(47,1),(101,1),(27536591,1)] ⟨prime2,⟨prime7,⟨prime47,⟨prime101,⟨prime27536591,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime25409026523137 : Nat.Prime 25409026523137 :=
  FinitePrimeCertificates.certify 25409026523137 5 45 [(2,34),(3,1),(17,1),(29,1)] ⟨prime2,⟨prime3,⟨prime17,⟨prime29,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime25991531462657 : Nat.Prime 25991531462657 :=
  FinitePrimeCertificates.certify 25991531462657 3 45 [(2,29),(48413,1)] ⟨prime2,⟨prime48413,trivial⟩⟩ (by decide +kernel)

private theorem prime31065037602817 : Nat.Prime 31065037602817 :=
  FinitePrimeCertificates.certify 31065037602817 5 45 [(2,19),(3,1),(7,1),(2821517,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime2821517,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime76861124116481 : Nat.Prime 76861124116481 :=
  FinitePrimeCertificates.certify 76861124116481 7 47 [(2,29),(5,1),(11,1),(19,1),(137,1)] ⟨prime2,⟨prime5,⟨prime11,⟨prime19,⟨prime137,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime151413703311361 : Nat.Prime 151413703311361 :=
  FinitePrimeCertificates.certify 151413703311361 33 48 [(2,30),(3,1),(5,1),(7,1),(17,1),(79,1)] ⟨prime2,⟨prime3,⟨prime5,⟨prime7,⟨prime17,⟨prime79,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime640126220763137 : Nat.Prime 640126220763137 :=
  FinitePrimeCertificates.certify 640126220763137 3 50 [(2,32),(103,1),(1447,1)] ⟨prime2,⟨prime103,⟨prime1447,trivial⟩⟩⟩ (by decide +kernel)

private theorem prime643620696810643 : Nat.Prime 643620696810643 :=
  FinitePrimeCertificates.certify 643620696810643 2 50 [(2,1),(3,2),(127,1),(5613799,1),(50153,1)] ⟨prime2,⟨prime3,⟨prime127,⟨prime5613799,⟨prime50153,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime2405286912458753 : Nat.Prime 2405286912458753 :=
  FinitePrimeCertificates.certify 2405286912458753 3 52 [(2,31),(7,1),(53,1),(3019,1)] ⟨prime2,⟨prime7,⟨prime53,⟨prime3019,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime761145015334071629 : Nat.Prime 761145015334071629 :=
  FinitePrimeCertificates.certify 761145015334071629 2 60 [(2,2),(13,1),(1439,1),(3463,1),(2937316727,1)] ⟨prime2,⟨prime13,⟨prime1439,⟨prime3463,⟨prime2937316727,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime1766730974551267606529 : Nat.Prime 1766730974551267606529 :=
  FinitePrimeCertificates.certify 1766730974551267606529 11 71 [(2,36),(31,1),(89,1),(9318347,1)] ⟨prime2,⟨prime31,⟨prime89,⟨prime9318347,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime3352259691276003929527 : Nat.Prime 3352259691276003929527 :=
  FinitePrimeCertificates.certify 3352259691276003929527 3 72 [(2,1),(3,1),(7,1),(127,1),(991,1),(1009632977,1),(628127,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime127,⟨prime991,⟨prime1009632977,⟨prime628127,trivial⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime8717008205877092841673 : Nat.Prime 8717008205877092841673 :=
  FinitePrimeCertificates.certify 8717008205877092841673 10 73 [(2,3),(3,2),(188107,1),(643620696810643,1)] ⟨prime2,⟨prime3,⟨prime188107,⟨prime643620696810643,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime46931635677864055013377 : Nat.Prime 46931635677864055013377 :=
  FinitePrimeCertificates.certify 46931635677864055013377 5 76 [(2,33),(3,1),(13,1),(140091319777,1)] ⟨prime2,⟨prime3,⟨prime13,⟨prime140091319777,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem prime64658705994591851009055774868504577 : Nat.Prime 64658705994591851009055774868504577 :=
  FinitePrimeCertificates.certify 64658705994591851009055774868504577 3 116 [(2,24),(31,1),(2252461,1),(1045429261,1),(52795084261,1)] ⟨prime2,⟨prime31,⟨prime2252461,⟨prime1045429261,⟨prime52795084261,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem prime116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 :=
  FinitePrimeCertificates.certify 116928085873074369829035993834596371340386703423373313 5 177 [(2,16),(3,3),(9959563,1),(761145015334071629,1),(8717008205877092841673,1)] ⟨prime2,⟨prime3,⟨prime9959563,⟨prime761145015334071629,⟨prime8717008205877092841673,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem row13 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%16384≠8192 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=8192) (by decide) rem
    (factor (q:=2710954639361) (k:=14) (by decide) (by decide +kernel))
    [2710954639361,3,59,3] ⟨prime2710954639361,⟨prime3,⟨prime59,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem row14 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%32768≠16384 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=16384) (by decide) rem
    (factor (q:=116928085873074369829035993834596371340386703423373313) (k:=15) (by decide) (by decide +kernel))
    [116928085873074369829035993834596371340386703423373313,9661881871,603867617,3,3] ⟨prime116928085873074369829035993834596371340386703423373313,⟨prime9661881871,⟨prime603867617,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem row15 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%65536≠32768 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=32768) (by decide) rem
    (factor (q:=1214251009) (k:=16) (by decide) (by decide +kernel))
    [1214251009,17,3,3] ⟨prime1214251009,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem row16 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%131072≠65536 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=65536) (by decide) rem
    (factor (q:=825753601) (k:=17) (by decide) (by decide +kernel))
    [825753601,113,3,3653777,3] ⟨prime825753601,⟨prime113,⟨prime3,⟨prime3653777,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem row17 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%262144≠131072 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=131072) (by decide) rem
    (factor (q:=31065037602817) (k:=18) (by decide) (by decide +kernel))
    [31065037602817,67,17,3,3] ⟨prime31065037602817,⟨prime67,⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem row18 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%524288≠262144 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=262144) (by decide) rem
    (factor (q:=13631489) (k:=19) (by decide) (by decide +kernel))
    [13631489,3,3] ⟨prime13631489,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private theorem row19 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%1048576≠524288 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=524288) (by decide) rem
    (factor (q:=70525124609) (k:=20) (by decide) (by decide +kernel))
    [70525124609,3,3467,3] ⟨prime70525124609,⟨prime3,⟨prime3467,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem row21 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%4194304≠2097152 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=2097152) (by decide) rem
    (factor (q:=4485296422913) (k:=22) (by decide) (by decide +kernel))
    [4485296422913,3,877,439,11,3] ⟨prime4485296422913,⟨prime3,⟨prime877,⟨prime439,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem row22 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%8388608≠4194304 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=4194304) (by decide) rem
    (factor (q:=64658705994591851009055774868504577) (k:=23) (by decide) (by decide +kernel))
    [64658705994591851009055774868504577,3,3] ⟨prime64658705994591851009055774868504577,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private theorem row23 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%16777216≠8388608 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=8388608) (by decide) rem
    (factor (q:=167772161) (k:=24) (by decide) (by decide +kernel))
    [167772161,3,27962027,3] ⟨prime167772161,⟨prime3,⟨prime27962027,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem row25 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%67108864≠33554432 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=33554432) (by decide) rem
    (factor (q:=25991531462657) (k:=26) (by decide) (by decide +kernel))
    [25991531462657,3,165883,113,3] ⟨prime25991531462657,⟨prime3,⟨prime165883,⟨prime113,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem row26 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%134217728≠67108864 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=67108864) (by decide) rem
    (factor (q:=76861124116481) (k:=27) (by decide) (by decide +kernel))
    [76861124116481,3,12810187352747,3] ⟨prime76861124116481,⟨prime3,⟨prime12810187352747,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem row27 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%268435456≠134217728 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=134217728) (by decide) rem
    (factor (q:=151413703311361) (k:=28) (by decide) (by decide +kernel))
    [151413703311361,179,3,3] ⟨prime151413703311361,⟨prime179,⟨prime3,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem row28 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%536870912≠268435456 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=268435456) (by decide) rem
    (factor (q:=1766730974551267606529) (k:=29) (by decide) (by decide +kernel))
    [1766730974551267606529,3,11,3] ⟨prime1766730974551267606529,⟨prime3,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem row29 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%1073741824≠536870912 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=536870912) (by decide) rem
    (factor (q:=2405286912458753) (k:=30) (by decide) (by decide +kernel))
    [2405286912458753,3,3] ⟨prime2405286912458753,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private theorem row30 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%2147483648≠1073741824 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=1073741824) (by decide) rem
    (factor (q:=640126220763137) (k:=31) (by decide) (by decide +kernel))
    [640126220763137,3,53,3] ⟨prime640126220763137,⟨prime3,⟨prime53,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private theorem row31 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%4294967296≠2147483648 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=2147483648) (by decide) rem
    (factor (q:=46931635677864055013377) (k:=32) (by decide) (by decide +kernel))
    [46931635677864055013377,7,3352259691276003929527,41,7] ⟨prime46931635677864055013377,⟨prime7,⟨prime3352259691276003929527,⟨prime41,⟨prime7,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private theorem row32 {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    a%8589934592≠4294967296 := fun rem ↦
  exclude h same (z:=2) (Or.inl rfl) rfl (d:=4294967296) (by decide) rem
    (factor (q:=25409026523137) (k:=33) (by decide) (by decide +kernel))
    [25409026523137,12704513261569,13,7,167,7] ⟨prime25409026523137,⟨prime12704513261569,⟨prime13,⟨prime7,⟨prime167,⟨prime7,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

theorem possibilities {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    Odd a ∨ a%4=2 ∨ a%2097152=1048576 ∨ a%33554432=16777216 ∨ 8589934592∣a := by
  rcases FermatLayerCertificates.trichotomy h same with odd|layer|q8192
  · exact Or.inl odd
  · exact Or.inr (Or.inl layer)
  right; right
  by_cases h20 : a%2097152=1048576
  · exact Or.inl h20
  by_cases h24 : a%33554432=16777216
  · exact Or.inr (Or.inl h24)
  right; right
  have q16384 := (by omega : ∀ x : ℕ, 8192∣x → x%16384≠8192 → 16384∣x) a q8192 (row13 h same)
  have q32768 := (by omega : ∀ x : ℕ, 16384∣x → x%32768≠16384 → 32768∣x) a q16384 (row14 h same)
  have q65536 := (by omega : ∀ x : ℕ, 32768∣x → x%65536≠32768 → 65536∣x) a q32768 (row15 h same)
  have q131072 := (by omega : ∀ x : ℕ, 65536∣x → x%131072≠65536 → 131072∣x) a q65536 (row16 h same)
  have q262144 := (by omega : ∀ x : ℕ, 131072∣x → x%262144≠131072 → 262144∣x) a q131072 (row17 h same)
  have q524288 := (by omega : ∀ x : ℕ, 262144∣x → x%524288≠262144 → 524288∣x) a q262144 (row18 h same)
  have q1048576 := (by omega : ∀ x : ℕ, 524288∣x → x%1048576≠524288 → 1048576∣x) a q524288 (row19 h same)
  have q2097152 := (by omega : ∀ x : ℕ, 1048576∣x → x%2097152≠1048576 → 2097152∣x) a q1048576 h20
  have q4194304 := (by omega : ∀ x : ℕ, 2097152∣x → x%4194304≠2097152 → 4194304∣x) a q2097152 (row21 h same)
  have q8388608 := (by omega : ∀ x : ℕ, 4194304∣x → x%8388608≠4194304 → 8388608∣x) a q4194304 (row22 h same)
  have q16777216 := (by omega : ∀ x : ℕ, 8388608∣x → x%16777216≠8388608 → 16777216∣x) a q8388608 (row23 h same)
  have q33554432 := (by omega : ∀ x : ℕ, 16777216∣x → x%33554432≠16777216 → 33554432∣x) a q16777216 h24
  have q67108864 := (by omega : ∀ x : ℕ, 33554432∣x → x%67108864≠33554432 → 67108864∣x) a q33554432 (row25 h same)
  have q134217728 := (by omega : ∀ x : ℕ, 67108864∣x → x%134217728≠67108864 → 134217728∣x) a q67108864 (row26 h same)
  have q268435456 := (by omega : ∀ x : ℕ, 134217728∣x → x%268435456≠134217728 → 268435456∣x) a q134217728 (row27 h same)
  have q536870912 := (by omega : ∀ x : ℕ, 268435456∣x → x%536870912≠268435456 → 536870912∣x) a q268435456 (row28 h same)
  have q1073741824 := (by omega : ∀ x : ℕ, 536870912∣x → x%1073741824≠536870912 → 1073741824∣x) a q536870912 (row29 h same)
  have q2147483648 := (by omega : ∀ x : ℕ, 1073741824∣x → x%2147483648≠1073741824 → 2147483648∣x) a q1073741824 (row30 h same)
  have q4294967296 := (by omega : ∀ x : ℕ, 2147483648∣x → x%4294967296≠2147483648 → 4294967296∣x) a q2147483648 (row31 h same)
  have q8589934592 := (by omega : ∀ x : ℕ, 4294967296∣x → x%8589934592≠4294967296 → 8589934592∣x) a q4294967296 (row32 h same)
  exact q8589934592

end HigherFermatLayers
#print axioms HigherFermatLayers.possibilities
