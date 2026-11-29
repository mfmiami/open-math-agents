"""Generate exact row certificates for powerful parts 2^a * 5^b."""
from functools import lru_cache
from math import gcd
from generate_powerful_certificate import pack, smallest_prime

@lru_cache(maxsize=None)
def prime_divisors(number):
    divisors = set()
    while number > 1:
        prime = smallest_prime(number)
        divisors.add(prime)
        while number % prime == 0:
            number //= prime
    return divisors


def row(a, b):
    if a < 5:
        return 0
    core = 2**a * 5**b
    denominator = (1 + 2**a) * (1 + 5**b if b else 1)
    numerator = 2 * core
    factors = prime_divisors(1 + 2**a) | (prime_divisors(1 + 5**b) if b else set())
    accumulated = core
    steps = []
    while True:
        common = gcd(denominator, numerator)
        denominator //= common
        numerator //= common
        if denominator == 1:
            if numerator == 1 and accumulated not in (6, 60, 90, 87360, 146361946186458562560000):
                raise ArithmeticError(f"Unexpected completion for exponents {a}, {b}")
            break
        shared = gcd(denominator, accumulated)
        divisor = shared if shared > 1 else denominator
        prime = min(q for q in factors if divisor % q == 0)
        steps.append(prime)
        if accumulated % prime == 0:
            break
        accumulated *= prime
        denominator *= 1 + prime
        numerator *= prime
        factors = factors | prime_divisors(1 + prime)
    return pack([2] * a + [5] * b, steps)


BASE = """import PowerfulPart200000000

/-!
# Unitary perfect numbers with powerful part 2^a times 5^b

The grid covers 0 ≤ a ≤ 40 and 0 ≤ b ≤ 20, including the assignments
where an exponent of one makes the proposed powerful part impossible.
The product 2^40 * 5^20 exceeds 10^26. The size of n is unrestricted.
-/

namespace FiveFamily
open PrimeCoordinates CoreRows
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

abbrev known := CoreBound200000000.known

def cells (b : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, z::zs => cell known (2^a*5^b) z && cells b (a+1) zs

def Band (b : ℕ) := ∀ a, a≤40 → ∀ n, Erdos1052.IsUnitaryPerfect n →
  core n=2^a*5^b → n∈known

theorem rows_sound (b a : ℕ) (zs : List ℕ) (ok : cells b a zs=true) :
    ∀ e, a≤e → e<a+zs.length → ∀ n, Erdos1052.IsUnitaryPerfect n →
    core n=2^e*5^b → n∈known := by
  induction zs generalizing a with
  | nil => intro e le hi; simp at hi; omega
  | cons z zs ih =>
    simp only [cells,Bool.and_eq_true] at ok
    intro e lo hi n u eq
    by_cases same : e=a
    · subst e; exact cell_sound ok.1 u eq
    · apply ih (a+1) ok.2 e (by omega) _ n u eq
      simp at hi; omega

theorem band_certificate (b : ℕ) (zs : List ℕ) (len : zs.length=41)
    (ok : cells b 0 zs=true) : Band b := by
  intro a le
  apply rows_sound b 0 zs ok a (Nat.zero_le _)
  omega
"""
def generate():
    text = [BASE]
    for b in range(21):
        data = [str(row(a, b)) for a in range(41)]
        literal = ',\n    '.join(','.join(data[i:i+4]) for i in range(0,len(data),4))
        text.extend([f"private theorem band{b} : Band {b} :=",
                     f"  band_certificate {b} [{literal}] (by decide) (by decide +kernel)",''])
    text += ['''/-- The only unitary perfect numbers with powerful part in the stated rectangle. -/
theorem classification (n : ℕ) :
    Erdos1052.IsUnitaryPerfect n ∧ (∃ a≤40, ∃ b≤20, core n=2^a*5^b) ↔
    n∈([6,60,87360,146361946186458562560000] : List ℕ) := by
  have vals := CoreBound200000000.powerful_parts
  simp only [CoreBound200000000.known,List.map_cons,List.map_nil,List.cons.injEq,
    and_true] at vals
  constructor
  · rintro ⟨u,a,ha,b,hb,eq⟩
    have band : Band b := by
      interval_cases b''']
    text += [f'      · exact band{b}' for b in range(21)]
    text += ['''    have mem := band a ha n u eq
    have ne : n≠90 := by
      rintro rfl
      have d : 3∣2^a*5^b := by rw [←eq,vals.2.2.1]; decide
      rcases Nat.prime_three.dvd_mul.mp d with h|h
      · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)
      · exact (by decide : ¬3∣5) (Nat.prime_three.dvd_of_dvd_pow h)
    simp only [known,CoreBound200000000.known,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
    tauto
  · intro mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    all_goals refine ⟨((CoreBound200000000.classification _).mpr (by decide)).1,?_⟩
    · exact ⟨0,by decide,0,by decide,vals.1⟩
    · exact ⟨2,by decide,0,by decide,vals.2.1⟩
    · exact ⟨6,by decide,0,by decide,vals.2.2.2.1⟩
    · exact ⟨18,by decide,4,by decide,vals.2.2.2.2⟩

end FiveFamily

#print axioms FiveFamily.classification
''']
    return '\n'.join(text)

if __name__ == '__main__':
    print(generate(), end='')
