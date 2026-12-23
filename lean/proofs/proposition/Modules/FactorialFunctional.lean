import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

open scoped Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

noncomputable def factorialFunctional : ℚ[X] →ₗ[ℚ] ℚ :=
  lsum fun k => (k.factorial : ℚ) • LinearMap.id

@[simp] theorem factorialFunctional_monomial (k : ℕ) (a : ℚ) :
    factorialFunctional (monomial k a) = a * (k.factorial : ℚ) := by
  unfold factorialFunctional
  rw [lsum_apply, sum_monomial_index]
  · simp [mul_comm]
  · simp

/-- Finite factorial-functional integration by parts. -/
theorem factorialFunctional_succ (j : ℕ) (f : ℚ[X]) :
    factorialFunctional (X ^ (j+1) * f) =
      (j+1 : ℚ) * factorialFunctional (X ^ j * f) +
        factorialFunctional (X ^ (j+1) * f.derivative) := by
  induction f using Polynomial.induction_on' with
  | add p r hp hr =>
      simp only [mul_add, map_add, hp, hr]
      ring
  | monomial k a =>
      cases k with
      | zero =>
          simp only [X_pow_eq_monomial, monomial_mul_monomial, one_mul,
            derivative_monomial, Nat.cast_zero,
            mul_zero, map_zero, add_zero, factorialFunctional_monomial]
          rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
          ring
      | succ k =>
          simp only [X_pow_eq_monomial, derivative_monomial_succ, monomial_mul_monomial,
            one_mul, factorialFunctional_monomial]
          rw [show j + 1 + (k + 1) = (j + (k + 1)) + 1 by omega,
            Nat.factorial_succ, show j + 1 + k = j + (k + 1) by omega,
            Nat.cast_mul]
          push_cast
          ring

noncomputable def factorialMoment (q : ℚ) (j c : ℕ) : ℚ :=
  factorialFunctional (X ^ j * (1 - C q * X) ^ c)

@[simp] theorem factorialMoment_zero (q : ℚ) (j : ℕ) :
    factorialMoment q j 0 = (j.factorial : ℚ) := by
  simp [factorialMoment, X_pow_eq_monomial]

theorem factorialMoment_sub (q : ℚ) (j c : ℕ) :
    factorialMoment q j (c+1) =
      factorialMoment q j c - q * factorialMoment q (j+1) c := by
  unfold factorialMoment
  rw [show (X : ℚ[X]) ^ j * (1 - C q * X) ^ (c+1) =
      X ^ j * (1 - C q * X) ^ c - q • (X ^ (j+1) * (1 - C q * X) ^ c) by
    rw [pow_succ (1 - C q * X), pow_succ X, smul_eq_C_mul]
    ring]
  simp

theorem factorialMoment_succ_power (q : ℚ) (j c : ℕ) :
    factorialMoment q (j+1) c =
      (j+1 : ℚ) * factorialMoment q j c -
        (c : ℚ) * q * factorialMoment q (j+1) (c-1) := by
  unfold factorialMoment
  rw [factorialFunctional_succ]
  rw [show derivative ((1 - C q * X) ^ c) =
        (-(c : ℚ) * q) • ((1 - C q * X) ^ (c-1)) by
    simp only [derivative_pow, derivative_sub, derivative_one, derivative_mul, derivative_C,
      derivative_X, zero_mul, mul_one, zero_add, zero_sub, smul_eq_C_mul, map_mul, map_neg]
    ring]
  rw [mul_smul_comm, map_smul, smul_eq_mul, neg_mul, neg_mul, ← sub_eq_add_neg]

theorem factorialMoment_recurrence (q : ℚ) (j c : ℕ) (hc : 0 < c) :
    factorialMoment q j (c+1) =
      (1 - (j+c+1 : ℚ)*q) * factorialMoment q j c +
        (c : ℚ)*q * factorialMoment q j (c-1) := by
  have h := factorialMoment_sub q j (c-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at h
  rw [factorialMoment_sub, factorialMoment_succ_power]
  linear_combination ((c : ℚ) * q) * h

end A1C9.VirtualCharacter
