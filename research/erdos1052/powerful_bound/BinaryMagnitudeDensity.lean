import BinarySieveDensity
import MissingPowerfulParts

/-! Magnitude-ordered exclusion for distinct powerful parts. -/
namespace BinaryMagnitudeDensity
open Filter PowerfulPartDensity

theorem upper {c : ℝ} (hc : BinarySieveDensity.coefficient<c) : ∀ᶠ T in atTop, proportion T<c := by
  obtain ⟨v,low,gap⟩ := exists_between hc
  have non : 0≤BinarySieveDensity.coefficient := by unfold BinarySieveDensity.coefficient UniformExponentWindows.share; positivity
  exact upper_of_windows (non.trans_lt low) gap (BinarySieveDensity.uniform_upper low)

theorem numerical_exclusion : ∀ᶠ T : ℕ in atTop,
    (99998507294/100000000000:ℝ) < ((missing T).card:ℝ)/(powerfulValues T).card := by
  have bound := exclusion_of_upper (upper BinarySieveDensity.coefficient_lt)
  norm_num at bound ⊢
  exact bound

end BinaryMagnitudeDensity
#print axioms BinaryMagnitudeDensity.upper
#print axioms BinaryMagnitudeDensity.numerical_exclusion
