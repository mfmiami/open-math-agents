import EvenFiveDivisors
import ModularFactorCertificates
import FiniteAxisTable

/-! Congruence witnesses for odd multiples of even exponents of five. -/
namespace FiveResidueSieve
open PrimeCoordinates FinitePrimeCertificates AxisCollisionCertificates

abbrev Row := ℕ × ℕ

def valid (r : Row) := decide (0<r.1 ∧ r.1%2=0 ∧ r.2%2=1 ∧ r.2%12≠1 ∧ r.1<2^14) &&
  decide (binaryPower 14 (5 : ZMod r.2) r.1 = -1)

theorem excludes {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b)
    (r : Row) (ok : valid r=true) : b%(2*r.1)≠r.1 := by
  intro rem
  obtain ⟨⟨_,de,qo,wrong,cap⟩,power⟩ := (show
    (0<r.1 ∧ r.1%2=0 ∧ r.2%2=1 ∧ r.2%12≠1 ∧ r.1<2^14) ∧ binaryPower 14 (5 : ZMod r.2) r.1= -1
    by simpa [valid] using ok)
  have rep : b=r.1*(2*(b/(2*r.1))+1) := by
    calc b = 2*r.1*(b/(2*r.1))+r.1 := by simpa only [rem] using (Nat.div_add_mod b (2*r.1)).symm
         _ = _ := by ring
  have even : Even b := rep ▸ (Nat.even_iff.mpr de).mul_right _
  have odd : Odd (2*(b/(2*r.1))+1) := ⟨_,rfl⟩
  have ds := odd.nat_add_dvd_pow_add_pow (5^r.1) 1
  rw [one_pow,Nat.add_comm (5^r.1) 1,Nat.add_comm ((5^r.1)^_) 1,←pow_mul,←rep] at ds
  have dv := (ModularFactorCertificates.factor cap power).trans ds
  have double : 2*EvenFiveDivisors.half b=1+5^b := by
    unfold EvenFiveDivisors.half
    apply Nat.mul_div_cancel'
    have odd := (show Odd (5:ℕ) by decide).pow (n:=b)
    have m := Nat.odd_iff.mp odd; omega
  rw [←double] at dv
  have cp : r.2.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr qo)
  exact wrong (EvenFiveDivisors.all_divisors h same even (cp.dvd_of_dvd_mul_left dv))

private def group0 : List Row := [(166,4649),(512,19457),(596,1193),(772,3089),(1766,3533),(2066,4133),(2078,4157),(2126,4253),(2186,4373),(2246,4493)]
private theorem ok0 : group0.all valid=true := by decide +kernel

private def group1 : List Row := [(2258,4517),(2306,142973),(2458,98321),(2468,4937),(2474,49481),(2566,118037),(2578,706373),(2606,20849),(2638,42209),(2846,5693)]
private theorem ok1 : group1.all valid=true := by decide +kernel

private def group2 : List Row := [(2858,5717),(2866,114641),(2906,5813),(2978,59561),(3022,175277),(3086,6173),(3098,6197),(3106,1018769),(3118,106013),(3142,12569)]
private theorem ok2 : group2.all valid=true := by decide +kernel

private def group3 : List Row := [(3158,6317),(3214,1131329),(3254,45557),(3274,386333),(3326,6653),(3338,847853),(3394,196853),(3506,7013),(3518,49253),(3574,185849)]
private theorem ok3 : group3.all valid=true := by decide +kernel

private def group4 : List Row := [(3742,14969),(3746,97397),(3758,7517),(3778,60449),(3866,100517),(3898,296249),(4022,418289),(4034,56477),(4058,8117),(4156,91433)]
private theorem ok4 : group4.all valid=true := by decide +kernel

private def group5 : List Row := [(4162,16649),(4178,83561),(4198,596117),(4274,162413),(4282,248357),(4286,8573),(4364,87281),(4372,17489),(4412,88241),(4426,97373)]
private theorem ok5 : group5.all valid=true := by decide +kernel

private def group6 : List Row := [(4474,501089),(4586,9173),(4612,267497),(4618,628049),(4678,720413),(4682,936401),(4748,9497),(4766,9533),(4868,885977),(4874,740849)]
private theorem ok6 : group6.all valid=true := by decide +kernel

private def group7 : List Row := [(4882,605369),(4916,9833),(5036,40289),(5062,20249),(5108,990953),(5120,40961),(5156,10313),(5228,10457),(5234,104681),(5366,10733)]
private theorem ok7 : group7.all valid=true := by decide +kernel

private def group8 : List Row := [(5426,10853),(5468,10937),(5482,21929),(5582,145133),(5594,78317),(5606,11213),(5636,11273),(5638,191693),(5666,351293),(5708,114161)]
private theorem ok8 : group8.all valid=true := by decide +kernel

private def group9 : List Row := [(5756,46049),(5774,808361),(5804,429497),(5888,11777),(5906,11813),(5948,11897),(6022,999653),(6038,84533),(6074,85037),(6082,24329)]
private theorem ok9 : group9.all valid=true := by decide +kernel

private def group10 : List Row := [(6098,12197),(6218,12437),(6236,12473),(6242,162293),(6326,12653),(6334,253361),(6458,12917),(6476,12953),(6514,221477),(6518,13037)]
private theorem ok10 : group10.all valid=true := by decide +kernel

private def group11 : List Row := [(6548,759569),(6668,13337),(6686,1377317),(6788,13577),(6932,138641),(6938,13877),(6998,13997),(7012,869489),(7034,225089),(7162,28649)]
private theorem ok11 : group11.all valid=true := by decide +kernel

private def group12 : List Row := [(7168,114689),(7466,59729),(7478,14957),(7508,15017),(7538,15077),(7586,15173),(7646,61169),(7702,30809),(7706,15413),(7754,1039037)]
private theorem ok12 : group12.all valid=true := by decide +kernel

private def group13 : List Row := [(7762,1428209),(7796,670457),(7804,780401),(7838,1097321),(7858,172877),(7886,15773),(7916,205817),(7934,301493),(7978,127649),(8002,32009)]
private theorem ok13 : group13.all valid=true := by decide +kernel

private def group14 : List Row := [(8026,176573),(8054,112757),(8108,16217),(8192,163841),(8276,16553),(8306,66449),(8332,33329),(8354,317453),(8396,67169),(8452,33809)]
private theorem ok14 : group14.all valid=true := by decide +kernel

private def group15 : List Row := [(8516,17033),(8546,17093),(8548,136769),(8654,173081),(8678,173561),(8698,139169),(8714,697121),(8726,750437),(8782,35129),(8828,17657)]
private theorem ok15 : group15.all valid=true := by decide +kernel

private def group16 : List Row := [(8852,1239281),(8960,394241),(8972,179441),(9038,18077),(9094,363761),(9148,914801),(9172,531977),(9188,183761),(9206,18413),(9356,18713)]
private theorem ok16 : group16.all valid=true := by decide +kernel

private def group17 : List Row := [(9358,149729),(9382,37529),(9388,150209),(9458,18917),(9508,323273),(9518,19037),(9556,267569),(9578,19157),(9748,214457),(9788,19577)]
private theorem ok17 : group17.all valid=true := by decide +kernel

private def group18 : List Row := [(9838,334493),(9892,39569),(9934,933797),(9986,19973),(9998,19997)]
private theorem ok18 : group18.all valid=true := by decide +kernel

def rows : List Row := group0++group1++group2++group3++group4++group5++group6++group7++group8++group9++group10++group11++group12++group13++group14++group15++group16++group17++group18
theorem checked : rows.all valid=true := by
  simp only [rows,List.all_append,ok0,ok1,ok2,ok3,ok4,ok5,ok6,ok7,ok8,ok9,ok10,ok11,ok12,ok13,ok14,ok15,ok16,ok17,ok18,Bool.and_true]

def passes (b : ℕ) := rows.all (fun r ↦ b%(2*r.1)!=r.1)

theorem sound {n a b : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (same : core n=2^a*5^b) :
    passes b=true := by
  apply List.all_eq_true.mpr
  intro r mem
  exact bne_iff_ne.mpr (excludes h same r (List.all_eq_true.mp checked r mem))

theorem new_example : passesAll CoupledTable.five FiniteAxisTable.five 166=true ∧ passes 166=false := by decide +kernel

end FiveResidueSieve
#print axioms FiveResidueSieve.checked
#print axioms FiveResidueSieve.sound
#print axioms FiveResidueSieve.new_example
