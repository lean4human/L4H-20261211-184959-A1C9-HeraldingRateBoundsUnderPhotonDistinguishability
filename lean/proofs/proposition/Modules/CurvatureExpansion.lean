import AlternatingFactorials
import Mathlib.Data.Nat.Choose.Sum

open scoped BigOperators Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

theorem factorialFunctional_one_sub_pow (m : ℕ) :
    factorialFunctional ((1-X)^m) = (-1 : ℚ)^m * (m.factorial : ℚ) * alternatingFactorial m := by
  unfold alternatingFactorial
  rw [sub_eq_add_neg, add_comm (1 : ℚ[X]), add_pow, map_sum, Finset.mul_sum,
    ← Finset.sum_range_reflect _ (m+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [Nat.add_sub_cancel, Nat.choose_symm hi', one_pow, mul_one,
    mul_comm _ (↑(m.choose i) : ℚ[X]), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
  have hm : (-X : ℚ[X])^(m-i) = monomial (m-i) ((-1 : ℚ)^(m-i)) := by
    rw [X, ← monomial_neg, monomial_pow, one_mul]
  rw [hm, factorialFunctional_monomial]
  have hf : ((m.choose i : ℕ) : ℚ) * (i.factorial : ℚ) * ((m-i).factorial : ℚ) =
      (m.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hs : (-1:ℚ)^m * (-1:ℚ)^i = (-1:ℚ)^(m-i) := by
    rw [show (-1:ℚ)^m = (-1:ℚ)^(m-i)*(-1:ℚ)^i by rw [← pow_add, Nat.sub_add_cancel hi']]
    have h : (-1:ℚ)^i * (-1:ℚ)^i = 1 := by
      rw [← mul_pow]
      norm_num
    rw [mul_assoc, h, mul_one]
  rw [← mul_div_assoc]
  apply (eq_div_iff (by positivity : (i.factorial:ℚ) ≠ 0)).2
  calc
    _ = (-1:ℚ)^(m-i) * (((m.choose i : ℕ) : ℚ) * (i.factorial:ℚ) * ((m-i).factorial:ℚ)) := by ring
    _ = _ := by rw [hf, ← hs]; ring

theorem curvature_expand (c : ℕ) (z : ℚ) (Y : ℚ[X]) :
    Y^2 * (1 + C z*Y)^c =
      ∑ k ∈ Finset.range (c+1), ((c.choose k : ℚ) * z^k) • (Y^(k+2)) := by
  rw [add_comm (1 : ℚ[X]), add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, mul_one, smul_eq_C_mul, map_mul, map_pow, C_eq_natCast, mul_pow, pow_add]
  ring

theorem factorial_curvature_decomposition (c : ℕ) (z r : ℚ) :
    factorialFunctional ((1-X)^2 * (1 + C z*(1-X))^c) =
      r * factorialMoment z 2 c +
        ∑ k ∈ Finset.range (c+1), (c.choose k : ℚ) * z^k *
          ((k+2).factorial : ℚ) * (-1:ℚ)^(k+2) * (alternatingFactorial (k+2)-r) := by
  have hshift : (1 + C z*(-X) : ℚ[X]) = 1 - C z*X := by ring
  have hsq : (-X : ℚ[X])^2 = X^2 := by ring
  have h := curvature_expand c z (-X)
  rw [hshift, hsq] at h
  unfold factorialMoment
  rw [curvature_expand c z (1-X), h, map_sum, map_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_smul, smul_eq_mul, factorialFunctional_one_sub_pow]
  have hm : (-X : ℚ[X])^(k+2) = monomial (k+2) ((-1 : ℚ)^(k+2)) := by
    rw [X, ← monomial_neg, monomial_pow, one_mul]
  rw [hm, factorialFunctional_monomial]
  ring

theorem factorial_curvature_ge_quarter (c n : ℕ) (z : ℚ)
    (hn : 9 ≤ n) (hc : c ≤ n-2) (hz : 0 ≤ z) (hcap : ((n-1 : ℕ) : ℚ)*z ≤ 1) :
    (1/4 : ℚ) ≤ factorialFunctional ((1-X)^2 * (1 + C z*(1-X))^c) := by
  obtain ⟨r, hr, hr', hs⟩ := alternatingFactorial_certificate c
  rw [factorial_curvature_decomposition c z r, Finset.sum_range_succ']
  have hm := curvatureMoment_nonneg z c n hn hc hz hcap
  have hnon : 0 ≤ ∑ k ∈ Finset.range c, (c.choose (k+1) : ℚ) * z^(k+1) *
          ((k+1+2).factorial : ℚ) * (-1:ℚ)^(k+1+2) * (alternatingFactorial (k+1+2)-r) := by
    apply Finset.sum_nonneg
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hi := hs (k+1+2) (by omega)
    rw [mul_assoc]
    exact mul_nonneg (by positivity) hi
  have he : alternatingFactorial 2 = 1/2 := by
    norm_num [alternatingFactorial, Finset.sum_range_succ, Nat.factorial]
  norm_num [he] at *
  linarith [mul_nonneg hr hm]

end A1C9.VirtualCharacter
