import SieveTable
import SieveWindows
import SieveParity

/-!
# A uniform bound for two-and-five exponent pairs

For every unitary perfect number whose powerful part is 2^a 5^b, the
offsets of (a,b) belong to the candidate set in every aligned period
square containing them. The cardinality of that set is explicit.
-/

namespace ExponentPairSieve
open SieveProfiles SieveTable PrimeCoordinates Finset

private abbrev firstTwo := two.head!
private abbrev firstFive := five.head!

def candidates (j k : ℕ) : Finset (ℕ × ℕ) :=
  (kept firstTwo two.tail period j ×ˢ kept firstFive five.tail period k) \
    (goodHalf firstTwo period j ×ˢ goodHalf firstFive period k)

private theorem six : 6 ∣ period := by decide +kernel
private theorem dTwo : 2 * modulus firstTwo ∣ period := by decide +kernel
private theorem dFive : 2 * modulus firstFive ∣ period := by decide +kernel
private theorem tTwo : 3 ∣ modulus firstTwo := by decide +kernel
private theorem tFive : 3 ∣ modulus firstFive := by decide +kernel

private theorem join_membership (r s : Row) (rs ss : List Row) (L j k i l : ℕ)
    (ha : i∈kept r rs L j) (hb : l∈kept s ss L k)
    (apart : ¬(Odd (j*L+i) ∧ Odd (k*L+l))) :
    (i,l) ∈ (kept r rs L j ×ˢ kept s ss L k) \ (goodHalf r L j ×ˢ goodHalf s L k) := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨ha,hb⟩,?_⟩
  intro both
  obtain ⟨ga,gb⟩ := Finset.mem_product.mp both
  exact apart ⟨odd_at (Finset.mem_filter.mp ga).1,odd_at (Finset.mem_filter.mp gb).1⟩

private theorem two_pass {x : ℕ} (hx : passes two x=true) : passes (firstTwo::two.tail) x=true := hx
private theorem five_pass {x : ℕ} (hx : passes five x=true) : passes (firstFive::five.tail) x=true := hx
private theorem positive_period : 0<period := by decide +kernel

attribute [local irreducible] SieveTable.period

theorem possible {n a b j k i l : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n = 2^a * 5^b) (da : a = j*period+i) (db : b = k*period+l)
    (il : i<period) (ll : l<period) : (i,l) ∈ candidates j k := by
  subst a
  subst b
  have pa := profiles_sound h same (z:=2) (Or.inl rfl) two (s:=1) (x:=j*period+i)
    (by decide) (by simp) two_ok
  have pb := profiles_sound h same (z:=5) (Or.inr rfl) five (s:=1) (x:=k*period+l)
    (by decide) (by simp) five_ok
  have odd := SieveParity.odd_exponents (a:=j*period+i) (b:=k*period+l) h same
  unfold candidates
  exact join_membership firstTwo firstFive two.tail five.tail period j k i l
    (mem_kept (r:=firstTwo) (rs:=two.tail) (j:=j) six il (two_pass pa) odd.1)
    (mem_kept (r:=firstFive) (rs:=five.tail) (j:=k) six ll (five_pass pb) odd.2)
    (SieveParity.not_both_odd (a:=j*period+i) (b:=k*period+l) h same)

attribute [local irreducible] candidates

theorem residues {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (same : core n = 2^a * 5^b) : (a%period,b%period) ∈ candidates (a/period) (b/period) := by
  have pos := positive_period
  refine possible (n:=n) (a:=a) (b:=b) (j:=a/period) (k:=b/period)
    (i:=a%period) (l:=b%period) h same ?_ ?_ (Nat.mod_lt _ pos) (Nat.mod_lt _ pos)
  · simpa [Nat.mul_comm] using (Nat.div_add_mod a period).symm
  · simpa [Nat.mul_comm] using (Nat.div_add_mod b period).symm

attribute [local semireducible] SieveTable.period candidates

def candidateCount : ℕ := 338452237219403883950999835956662512345562230468768685728557733553088156894595354959467769671361372106309090027441465340605692845110682048398090008160459892858165980059919209313091935869103736900569615660443992126169372259039417175871894596555552441684422051822890074324344020016130016004519602468009059437586695294061826133290359706097368884803714715338587659993088868271631186470186142783656707539180489099768171625

theorem exact_count (j k : ℕ) : (candidates j k).card = candidateCount := by
  have sub := Finset.product_subset_product (good_sub_kept firstTwo two.tail period j)
    (good_sub_kept firstFive five.tail period k)
  rw [candidates,Finset.card_sdiff_of_subset sub,Finset.card_product,Finset.card_product,
    kept_card firstTwo two.tail period j two_aligned dTwo tTwo six,
    kept_card firstFive five.tail period k five_aligned dFive tFive six,
    (half_cards firstTwo two.tail period j two_aligned dTwo tTwo six).1,
    (half_cards firstFive five.tail period k five_aligned dFive tFive six).1]
  change (quota two period-oddQuota firstTwo period/2)*(quota five period-oddQuota firstFive period/2) -
    (oddQuota firstTwo period/2)*(oddQuota firstFive period/2) = candidateCount
  rw [two_count,five_count,two_odd,five_odd]
  all_goals decide +kernel

/-- Fewer than 2.957038 percent of the pairs in each period square survive. -/
theorem survivor_bound (j k : ℕ) : 100000000*(candidates j k).card < 2957038*period^2 := by
  rw [exact_count]
  decide +kernel

end ExponentPairSieve
#print axioms ExponentPairSieve.residues
#print axioms ExponentPairSieve.exact_count
#print axioms ExponentPairSieve.survivor_bound
