import CatalogCountTheory
import CatalogBlocks3
import CatalogBlocks4
import CatalogBlocks5
import CatalogBlocks6
import CatalogBlocks7
import CatalogBlocks8

/-! Exact counts on every translated block and natural densities for the published catalog. -/
namespace CatalogExactDensity
open CatalogCountTheory Filter Topology
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

theorem three : ExactCoverage 3 CatalogBlocks3.period CatalogBlocks3.hits :=
  transfer (rs:=CatalogBlocks3.rows) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) CatalogBlocks3.exact_blocks

theorem three_density (start : ℕ → ℕ) :
    Tendsto (fun N : ℕ ↦ (covered 3 (start N) N : ℝ)/N) atTop
      (𝓝 ((2816951968585421205129901322099 : ℝ)/10376668313977644189649687348800)) := by
  have ratio : (CatalogBlocks3.hits : ℝ)/CatalogBlocks3.period = (2816951968585421205129901322099 : ℝ)/10376668313977644189649687348800 := by
    norm_num [CatalogBlocks3.hits,CatalogBlocks3.period]
  simpa only [ratio] using CatalogCountTheory.limit three start

theorem four : ExactCoverage 4 CatalogBlocks4.period CatalogBlocks4.hits :=
  transfer (rs:=CatalogBlocks4.rows) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) CatalogBlocks4.exact_blocks

theorem four_density (start : ℕ → ℕ) :
    Tendsto (fun N : ℕ ↦ (covered 4 (start N) N : ℝ)/N) atTop
      (𝓝 ((254157267323133661 : ℝ)/1675404784489836400)) := by
  have ratio : (CatalogBlocks4.hits : ℝ)/CatalogBlocks4.period = (254157267323133661 : ℝ)/1675404784489836400 := by
    norm_num [CatalogBlocks4.hits,CatalogBlocks4.period]
  simpa only [ratio] using CatalogCountTheory.limit four start

theorem five : ExactCoverage 5 CatalogBlocks5.period CatalogBlocks5.hits :=
  transfer (rs:=CatalogBlocks5.rows) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) CatalogBlocks5.exact_blocks

theorem five_density (start : ℕ → ℕ) :
    Tendsto (fun N : ℕ ↦ (covered 5 (start N) N : ℝ)/N) atTop
      (𝓝 ((1123687349 : ℝ)/17036182800)) := by
  have ratio : (CatalogBlocks5.hits : ℝ)/CatalogBlocks5.period = (1123687349 : ℝ)/17036182800 := by
    norm_num [CatalogBlocks5.hits,CatalogBlocks5.period]
  simpa only [ratio] using CatalogCountTheory.limit five start

theorem six : ExactCoverage 6 CatalogBlocks6.period CatalogBlocks6.hits :=
  transfer (rs:=CatalogBlocks6.rows) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) CatalogBlocks6.exact_blocks

theorem six_density (start : ℕ → ℕ) :
    Tendsto (fun N : ℕ ↦ (covered 6 (start N) N : ℝ)/N) atTop
      (𝓝 ((205171 : ℝ)/7104240)) := by
  have ratio : (CatalogBlocks6.hits : ℝ)/CatalogBlocks6.period = (205171 : ℝ)/7104240 := by
    norm_num [CatalogBlocks6.hits,CatalogBlocks6.period]
  simpa only [ratio] using CatalogCountTheory.limit six start

theorem seven : ExactCoverage 7 CatalogBlocks7.period CatalogBlocks7.hits :=
  transfer (rs:=CatalogBlocks7.rows) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) CatalogBlocks7.exact_blocks

theorem seven_density (start : ℕ → ℕ) :
    Tendsto (fun N : ℕ ↦ (covered 7 (start N) N : ℝ)/N) atTop
      (𝓝 ((983 : ℝ)/75600)) := by
  have ratio : (CatalogBlocks7.hits : ℝ)/CatalogBlocks7.period = (983 : ℝ)/75600 := by
    norm_num [CatalogBlocks7.hits,CatalogBlocks7.period]
  simpa only [ratio] using CatalogCountTheory.limit seven start

theorem eight : ExactCoverage 8 CatalogBlocks8.period CatalogBlocks8.hits :=
  transfer (rs:=CatalogBlocks8.rows) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) CatalogBlocks8.exact_blocks

theorem eight_density (start : ℕ → ℕ) :
    Tendsto (fun N : ℕ ↦ (covered 8 (start N) N : ℝ)/N) atTop
      (𝓝 ((1 : ℝ)/756)) := by
  have ratio : (CatalogBlocks8.hits : ℝ)/CatalogBlocks8.period = (1 : ℝ)/756 := by
    norm_num [CatalogBlocks8.hits,CatalogBlocks8.period]
  simpa only [ratio] using CatalogCountTheory.limit eight start

end CatalogExactDensity
#print axioms CatalogExactDensity.three
#print axioms CatalogExactDensity.three_density
#print axioms CatalogExactDensity.four
#print axioms CatalogExactDensity.four_density
#print axioms CatalogExactDensity.five
#print axioms CatalogExactDensity.five_density
#print axioms CatalogExactDensity.six
#print axioms CatalogExactDensity.six_density
#print axioms CatalogExactDensity.seven
#print axioms CatalogExactDensity.seven_density
#print axioms CatalogExactDensity.eight
#print axioms CatalogExactDensity.eight_density
