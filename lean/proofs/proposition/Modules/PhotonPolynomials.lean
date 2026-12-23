import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic

open scoped BigOperators

namespace A1C9.VirtualCharacter

def photonPolynomial (n k : ℕ) : ℚ :=
  ∑ m ∈ Finset.range (k + 1),
    (-1 : ℚ)^(m - 1) * (m : ℚ) * (k.descFactorial m : ℚ) / (n : ℚ)^m

/-- Finite version of the signed exponential integral J of the exact checker. -/
def photonMoment (n r : ℕ) : ℚ :=
  ∑ a ∈ Finset.range (r + 1),
    (-1 : ℚ)^a * ((a + 1 : ℕ) : ℚ) * (r.descFactorial a : ℚ) / (n : ℚ)^a

theorem photonPolynomial_succ_eq_moment (n r : ℕ) :
    photonPolynomial n (r + 1) = (r + 1 : ℕ) / (n : ℚ) * photonMoment n r := by
  unfold photonPolynomial photonMoment
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.succ_descFactorial_succ, Nat.succ_sub_one, Nat.cast_mul, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end A1C9.VirtualCharacter
