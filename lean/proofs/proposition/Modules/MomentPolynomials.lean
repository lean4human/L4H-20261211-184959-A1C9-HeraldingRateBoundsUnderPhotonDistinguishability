import FrozenAgreement
import FactorialFunctional

open scoped BigOperators Classical Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

noncomputable def momentPoly (j c : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (c+1), (c.choose k : ℕ) •
    (C ((j+k).factorial : ℚ) * (-X)^k)

theorem agreementPolynomial_eq_momentPoly (m c : ℕ) (h : c ≤ m) :
    agreementPolynomial m c = (-X)^(m-c) * momentPoly (m-c) c := by
  unfold agreementPolynomial momentPoly
  rw [← Finset.sum_range_reflect _ (c+1), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ c := by simpa using Finset.mem_range.mp hk
  rw [Nat.add_sub_cancel, Nat.choose_symm hk', show m - (c-k) = (m-c)+k by omega,
    pow_add, nsmul_eq_mul]
  rw [nsmul_eq_mul]
  ring

private theorem X_pow_mul_neg_C_X_pow (j k : ℕ) (q : ℚ) :
    X ^ j * (-(C q * X)) ^ k = monomial (j+k) ((-q)^k) := by
  rw [← neg_mul, ← map_neg, C_mul_X_eq_monomial, monomial_pow, one_mul,
    X_pow_eq_monomial, monomial_mul_monomial, one_mul]

theorem momentPoly_eval (j c : ℕ) (q : ℚ) :
    (momentPoly j c).eval q = factorialMoment q j c := by
  unfold momentPoly factorialMoment
  rw [sub_eq_add_neg, add_comm (1 : ℚ[X]), add_pow, Finset.mul_sum, map_sum, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, mul_one, mul_comm _ (↑(c.choose k) : ℚ[X]), ← nsmul_eq_mul,
    mul_smul_comm, X_pow_mul_neg_C_X_pow, map_nsmul, factorialFunctional_monomial]
  have he (p : ℚ[X]) (r : ℕ) :
      (r • p).eval q = r • p.eval q := map_nsmul (evalRingHom q).toAddMonoidHom r p
  rw [he]
  simp only [eval_mul, eval_C, eval_pow, eval_neg, eval_X]
  rw [mul_comm]

theorem momentPoly_derivative_succ (j c : ℕ) :
    (momentPoly j (c+1)).derivative = -((c+1 : ℕ) • momentPoly (j+1) c) := by
  unfold momentPoly
  rw [derivative_sum, Finset.sum_range_succ', Finset.smul_sum, ← Finset.sum_neg_distrib]
  simp only [map_nsmul, pow_zero, mul_one, derivative_C, nsmul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_C_mul, derivative_pow_succ, derivative_neg, derivative_X]
  have he : (c+1).choose (k+1) * (k+1) = (c+1) * c.choose k :=
    (Nat.add_one_mul_choose_eq c k).symm
  rw [show j+(k+1) = j+1+k by omega]
  simp only [Nat.cast_add, Nat.cast_one, nsmul_eq_mul,
    C_eq_natCast, C_add, C_1, mul_neg, mul_one]
  have hq : (((c+1).choose (k+1) : ℕ) : ℚ[X]) * (k+1 : ℚ[X]) =
      (c+1 : ℚ[X]) * ((c.choose k : ℕ) : ℚ[X]) := by exact_mod_cast he
  linear_combination -((↑(j+1+k).factorial : ℚ[X]) * (-X)^k) * hq

theorem momentPoly_derivative (j c : ℕ) :
    (momentPoly j c).derivative = -(c • momentPoly (j+1) (c-1)) := by
  cases c with
  | zero => simp [momentPoly]
  | succ c => simpa only [Nat.succ_sub_one] using momentPoly_derivative_succ j c

end A1C9.VirtualCharacter
