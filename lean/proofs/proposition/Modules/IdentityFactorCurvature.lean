import CurvatureOrder

open scoped BigOperators Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

noncomputable def identityFactor (m : ℕ) : ℚ[X] :=
  ∑ i ∈ Finset.range (m+1),
    C ((m.choose i : ℚ) * factorialFunctional ((1-X)^i)) * X^i

theorem identityFactor_eval (m : ℕ) (z : ℚ) :
    (identityFactor m).eval z = factorialFunctional ((1 + C z*(1-X))^m) := by
  unfold identityFactor
  rw [eval_finsetSum, add_comm (1 : ℚ[X]), add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [one_pow, mul_one, mul_comm _ (↑(m.choose i) : ℚ[X]), ← nsmul_eq_mul,
    mul_pow, eval_mul, eval_C, eval_pow, eval_X, ← nsmul_eq_mul, map_nsmul,
    nsmul_eq_mul, ← map_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul]
  ring

theorem identityFactor_derivative_succ (m : ℕ) :
    (identityFactor (m+1)).derivative =
      ∑ i ∈ Finset.range (m+1),
        C ((m+1 : ℚ)*(m.choose i : ℚ)*factorialFunctional ((1-X)^(i+1))) * X^i := by
  unfold identityFactor
  rw [derivative_sum, Finset.sum_range_succ']
  simp only [pow_zero, mul_one, derivative_C, add_zero]
  apply Finset.sum_congr rfl
  intro k _
  rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← map_mul]
  congr 2
  have h : ((m+1).choose (k+1) : ℚ)*(k+1 : ℚ) = (m+1 : ℚ)*(m.choose k : ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq m k).symm
  push_cast
  linear_combination factorialFunctional ((1-X)^(k+1)) * h

theorem identityFactor_secondDeriv_succ_succ (m : ℕ) (z : ℚ) :
    (identityFactor (m+2)).derivative.derivative.eval z =
      (m+2 : ℚ)*(m+1 : ℚ)*factorialFunctional ((1-X)^2 * (1+C z*(1-X))^m) := by
  rw [show m+2 = m+1+1 by omega, identityFactor_derivative_succ, derivative_sum,
    Finset.sum_range_succ']
  simp only [pow_zero, mul_one, derivative_C, add_zero, eval_finsetSum]
  have he (i : ℕ) :
      (derivative (C ((m+1+1 : ℚ)*((m+1).choose (i+1) : ℚ)*
        factorialFunctional ((1-X)^((i+1)+1))) * X^(i+1))).eval z =
        (m+2 : ℚ)*(m+1 : ℚ)*(m.choose i : ℚ)*
          factorialFunctional ((1-X)^(i+2))*z^i := by
    rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, eval_mul, eval_mul,
      eval_C, eval_C, eval_pow, eval_X]
    have h : ((m+1).choose (i+1) : ℚ)*(i+1 : ℚ) = (m+1 : ℚ)*(m.choose i : ℚ) := by
      exact_mod_cast (Nat.add_one_mul_choose_eq m i).symm
    push_cast
    linear_combination ((m+2 : ℚ) * factorialFunctional ((1-X)^(i+2)) * z^i) * h
  simp only [Nat.cast_add, Nat.cast_one, he]
  rw [curvature_expand m z (1-X), map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul]
  ring

theorem identityFactor_eval_zero (m : ℕ) : (identityFactor m).eval 0 = 1 := by
  rw [identityFactor_eval]
  norm_num
  rw [← monomial_zero_one, factorialFunctional_monomial]
  norm_num

theorem identityFactor_derivative_eval_zero (m : ℕ) : (identityFactor m).derivative.eval 0 = 0 := by
  cases m with
  | zero => simp [identityFactor]
  | succ m =>
    rw [identityFactor_derivative_succ, eval_finsetSum, Finset.sum_range_succ']
    simp only [eval_mul, eval_C, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero _), mul_zero,
      Finset.sum_const_zero, pow_zero, mul_one, zero_add]
    have h : factorialFunctional (1-X) = 0 := by
      rw [show (1-X : ℚ[X]) = (1-X)^1 by simp, factorialFunctional_one_sub_pow]
      norm_num [alternatingFactorial, Finset.sum_range_succ]
    rw [pow_one, h, mul_zero]

theorem identityFactor_curvature_rat (m n : ℕ) (hn : 9 ≤ n) (hm : m ≤ n)
    (z : ℚ) (hz : 0 ≤ z) (hcap : ((n-1 : ℕ) : ℚ)*z ≤ 1) :
    ((m.choose 2 : ℕ) : ℚ)/2 ≤ (identityFactor m).derivative.derivative.eval z := by
  rcases m with _ | m
  · simp [identityFactor]
  rcases m with _ | m
  · simp [identityFactor_derivative_succ]
  rw [identityFactor_secondDeriv_succ_succ]
  have h := factorial_curvature_ge_quarter m n z hn (by omega) hz hcap
  have hc : ((m+2).choose 2 : ℚ) * 2 = (m+2 : ℚ)*(m+1 : ℚ) := by
    have h' := (Nat.add_one_mul_choose_eq (m+1) 1).symm
    rw [Nat.choose_one_right] at h'
    exact_mod_cast h'
  have hmul := mul_le_mul_of_nonneg_left h (show 0 ≤ (m+2 : ℚ)*(m+1 : ℚ) by positivity)
  linarith only [hmul, hc]

end A1C9.VirtualCharacter
