import StripCertificates
import StripCoordinates

/-! Exact classification for bounded binary exponent and unrestricted five exponent. -/
namespace UnboundedFiveStrip
open PrimeCoordinates GoogolClassification

theorem five_bound {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (small : a≤340) : b≤4 := by
  by_contra! big
  have yb : 3125≤5^b := Nat.pow_le_pow_right (by decide : 0 < 5) big
  have bp : 0 < b := by omega
  have aa := binary_axis h same small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at aa
  rcases aa with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rcases StripCoordinates.zero h (by simpa using same) bp with ⟨S,st⟩|⟨S,st⟩
    · exact StripCertificates.root0 yb st
    · exact StripCertificates.root1 yb st
  · exact StripCertificates.root1 yb (StripCoordinates.positive h same (by decide) bp)
  · exact StripCertificates.root2 yb (StripCoordinates.positive h same (by decide) bp)
  · exact StripCertificates.root6 yb (StripCoordinates.positive h same (by decide) bp)
  · exact StripCertificates.root10 yb (StripCoordinates.positive h same (by decide) bp)
  · exact StripCertificates.root18 yb (StripCoordinates.positive h same (by decide) bp)
  · exact StripCertificates.root22 yb (StripCoordinates.positive h same (by decide) bp)

theorem classification (n : ℕ) : (Erdos1052.IsUnitaryPerfect n ∧ ∃ a≤340, ∃ b : ℕ, core n=2^a*5^b)
    ↔ n∈GoogolClassification.known := by
  constructor
  · rintro ⟨h,a,small,b,same⟩
    exact (rectangle n).mp ⟨h,a,small,b,(five_bound h same small).trans (by decide),same⟩
  · intro mem
    obtain ⟨h,a,small,b,_,same⟩ := (rectangle n).mpr mem
    exact ⟨h,a,small,b,same⟩

theorem binary_lower_bound {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n=2^a*5^b) (new : n∉GoogolClassification.known) : 341≤a := by
  by_contra! small
  exact new ((classification n).mp ⟨h,a,by omega,b,same⟩)

end UnboundedFiveStrip
#print axioms UnboundedFiveStrip.five_bound
#print axioms UnboundedFiveStrip.classification
#print axioms UnboundedFiveStrip.binary_lower_bound
