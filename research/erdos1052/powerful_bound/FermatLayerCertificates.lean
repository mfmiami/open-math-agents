import FiniteAxisTable

/-! Exclusions for the binary exponent from the third through the thirteenth Fermat numbers (indices two through twelve). -/
namespace FermatLayerCertificates
open AxisCollisionCertificates FiniteAxisPrimes PrimeCoordinates
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000
private theorem prime239 : Nat.Prime 239 := CoreRows.checkPrime_sound (by decide +kernel)
private theorem prime641 : Nat.Prime 641 := CoreRows.checkPrime_sound (by decide +kernel)
private theorem prime743 : Nat.Prime 743 := CoreRows.checkPrime_sound (by decide +kernel)
private theorem prime3823 : Nat.Prime 3823 := CoreRows.checkPrime_sound (by decide +kernel)
private theorem prime11131 : Nat.Prime 11131 := CoreRows.checkPrime_sound (by decide +kernel)
private theorem prime13709 : Nat.Prime 13709 := CoreRows.checkPrime_sound (by decide +kernel)
private theorem prime65537 : Nat.Prime 65537 :=
  FinitePrimeCertificates.certify 65537 3 17 [(2,16)] ⟨prime2,trivial⟩ (by decide +kernel)
private theorem prime114689 : Nat.Prime 114689 :=
  FinitePrimeCertificates.certify 114689 3 17 [(2,14),(7,1)] ⟨prime2,⟨prime7,trivial⟩⟩ (by decide +kernel)
private theorem prime274177 : Nat.Prime 274177 :=
  FinitePrimeCertificates.certify 274177 5 19 [(2,8),(3,2),(7,1),(17,1)] ⟨prime2,⟨prime3,⟨prime7,⟨prime17,trivial⟩⟩⟩⟩ (by decide +kernel)
private theorem prime319489 : Nat.Prime 319489 :=
  FinitePrimeCertificates.certify 319489 23 19 [(2,13),(3,1),(13,1)] ⟨prime2,⟨prime3,⟨prime13,trivial⟩⟩⟩ (by decide +kernel)
private theorem prime2424833 : Nat.Prime 2424833 :=
  FinitePrimeCertificates.certify 2424833 3 22 [(2,16),(37,1)] ⟨prime2,⟨prime37,trivial⟩⟩ (by decide +kernel)
private theorem prime45592577 : Nat.Prime 45592577 :=
  FinitePrimeCertificates.certify 45592577 3 26 [(2,12),(11131,1)] ⟨prime2,⟨prime11131,trivial⟩⟩ (by decide +kernel)

private def row4 : Entry := (4,[17,3,3])
private theorem ok4 : Valid 2 row4 :=
  entry 2 4 _ (by decide) ⟨prime17,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def row8 : Entry := (8,[257,3,43,11,3])
private theorem ok8 : Valid 2 row8 :=
  entry 2 8 _ (by decide) ⟨prime257,⟨prime3,⟨prime43,⟨prime11,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def row16 : Entry := (16,[65537,3,3])
private theorem ok16 : Valid 2 row16 :=
  entry 2 16 _ (by decide) ⟨prime65537,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def row32 : Entry := (32,[641,3,107,3])
private theorem ok32 : Valid 2 row32 :=
  entry 2 32 _ (by decide) ⟨prime641,⟨prime3,⟨prime107,⟨prime3,trivial⟩⟩⟩⟩ (by decide +kernel)

private def row64 : Entry := (64,[274177,137089,13709,3,457,229,23,3])
private theorem ok64 : Valid 2 row64 :=
  entry 2 64 _ (by decide) ⟨prime274177,⟨prime137089,⟨prime13709,⟨prime3,⟨prime457,⟨prime229,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def row128 : Entry := (128,[59649589127497217,3,733,367,23,3])
private theorem ok128 : Valid 2 row128 :=
  entry 2 128 _ (by decide) ⟨prime59649589127497217,⟨prime3,⟨prime733,⟨prime367,⟨prime23,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def row256 : Entry := (256,[1238926361552897,3,206487726925483,11621,3])
private theorem ok256 : Valid 2 row256 :=
  entry 2 256 _ (by decide) ⟨prime1238926361552897,⟨prime3,⟨prime206487726925483,⟨prime11621,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def row512 : Entry := (512,[2424833,3,3])
private theorem ok512 : Valid 2 row512 :=
  entry 2 512 _ (by decide) ⟨prime2424833,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def row1024 : Entry := (1024,[45592577,3,3])
private theorem ok1024 : Valid 2 row1024 :=
  entry 2 1024 _ (by decide) ⟨prime45592577,⟨prime3,⟨prime3,trivial⟩⟩⟩ (by decide +kernel)

private def row2048 : Entry := (2048,[319489,43,11,3,743,3])
private theorem ok2048 : Valid 2 row2048 :=
  entry 2 2048 _ (by decide) ⟨prime319489,⟨prime43,⟨prime11,⟨prime3,⟨prime743,⟨prime3,trivial⟩⟩⟩⟩⟩⟩ (by decide +kernel)

private def row4096 : Entry := (4096,[114689,3,3823,239,3])
private theorem ok4096 : Valid 2 row4096 :=
  entry 2 4096 _ (by decide) ⟨prime114689,⟨prime3,⟨prime3823,⟨prime239,⟨prime3,trivial⟩⟩⟩⟩⟩ (by decide +kernel)

private def entries : List Entry := [row4,row8,row16,row32,row64,row128,row256,row512,row1024,row2048,row4096]
private theorem certified : AllValid 2 entries := ⟨ok4,⟨ok8,⟨ok16,⟨ok32,⟨ok64,⟨ok128,⟨ok256,⟨ok512,⟨ok1024,⟨ok2048,⟨ok4096,trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem trichotomy {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    Odd a ∨ a%4=2 ∨ 8192∣a := by
  have keep := avoids_sound h same (z:=2) (x:=a) (Or.inl rfl) rfl entries certified
  have excl (d : ℕ) (row : Entry) (mem : row∈entries) (eq : row.1=d) : a%(2*d)≠d := by
    have test := List.all_eq_true.mp keep row mem
    change (a%(2*row.1)!=row.1)=true at test
    simpa only [bne_iff_ne,eq] using test
  have h4 := excl 4 row4 (by decide +kernel) rfl
  have h8 := excl 8 row8 (by decide +kernel) rfl
  have h16 := excl 16 row16 (by decide +kernel) rfl
  have h32 := excl 32 row32 (by decide +kernel) rfl
  have h64 := excl 64 row64 (by decide +kernel) rfl
  have h128 := excl 128 row128 (by decide +kernel) rfl
  have h256 := excl 256 row256 (by decide +kernel) rfl
  have h512 := excl 512 row512 (by decide +kernel) rfl
  have h1024 := excl 1024 row1024 (by decide +kernel) rfl
  have h2048 := excl 2048 row2048 (by decide +kernel) rfl
  have h4096 := excl 4096 row4096 (by decide +kernel) rfl
  by_cases odd : Odd a
  · exact Or.inl odd
  by_cases layer : a%4=2
  · exact Or.inr (Or.inl layer)
  right; right
  have q4 : 4∣a := (by omega : ∀ x : ℕ, ¬(x%2=1) → x%4≠2 → 4∣x) a (fun e ↦ odd (Nat.odd_iff.mpr e)) layer
  have q8 := (by omega : ∀ x : ℕ, 4∣x → x%8≠4 → 8∣x) a q4 h4
  have q16 := (by omega : ∀ x : ℕ, 8∣x → x%16≠8 → 16∣x) a q8 h8
  have q32 := (by omega : ∀ x : ℕ, 16∣x → x%32≠16 → 32∣x) a q16 h16
  have q64 := (by omega : ∀ x : ℕ, 32∣x → x%64≠32 → 64∣x) a q32 h32
  have q128 := (by omega : ∀ x : ℕ, 64∣x → x%128≠64 → 128∣x) a q64 h64
  have q256 := (by omega : ∀ x : ℕ, 128∣x → x%256≠128 → 256∣x) a q128 h128
  have q512 := (by omega : ∀ x : ℕ, 256∣x → x%512≠256 → 512∣x) a q256 h256
  have q1024 := (by omega : ∀ x : ℕ, 512∣x → x%1024≠512 → 1024∣x) a q512 h512
  have q2048 := (by omega : ∀ x : ℕ, 1024∣x → x%2048≠1024 → 2048∣x) a q1024 h1024
  have q4096 := (by omega : ∀ x : ℕ, 2048∣x → x%4096≠2048 → 4096∣x) a q2048 h2048
  have q8192 := (by omega : ∀ x : ℕ, 4096∣x → x%8192≠4096 → 8192∣x) a q4096 h4096
  exact q8192
end FermatLayerCertificates
#print axioms FermatLayerCertificates.trichotomy
