import IdentityProductGap
import IdentityMoments
import AgreementBudget

open scoped BigOperators Polynomial Classical
open Polynomial

namespace A1C9.VirtualCharacter

private theorem first_expand (m : ℕ) (z : ℚ) (Y : ℚ[X]) :
    Y * (1 + C z*Y)^m =
      ∑ k ∈ Finset.range (m+1), ((m.choose k : ℚ) * z^k) • (Y^(k+1)) := by
  rw [add_comm (1 : ℚ[X]), add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [one_pow, mul_one, smul_eq_C_mul, map_mul, map_pow, C_eq_natCast, mul_pow, pow_add, pow_one]
  ring

private theorem factorDeriv_eval (m : ℕ) (z : ℚ) :
    (identityFactor (m+1)).derivative.eval z =
      (m+1 : ℚ)*factorialFunctional ((1-X) * (1 + C z*(1-X))^m) := by
  rw [identityFactor_derivative_succ, eval_finsetSum, first_expand m z (1-X),
    map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, eval_pow, eval_X, map_smul, smul_eq_mul]
  ring

private theorem normalize_block (q z v : ℚ) (hv : v = 1-q) (hqz : q = v*z) :
    (1-C q*X : ℚ[X]) = C v * (1+C z*(1-X)) := by
  have hc : C q = C v*C z := by rw [← map_mul, ← hqz]
  have hv' : (1 : ℚ[X]) - C q = C v := by rw [hv, map_sub, C_1]
  rw [mul_add, mul_one, ← mul_assoc, ← hc, ← hv']
  ring

theorem normalize_base (q z v : ℚ) (hv : v = 1-q) (hqz : q = v*z) (m : ℕ) :
    factorialMoment q 0 m = v^m*(identityFactor m).eval z := by
  rw [factorialMoment, pow_zero, one_mul, normalize_block q z v hv hqz, mul_pow,
    ← map_pow, ← smul_eq_C_mul, map_smul, smul_eq_mul, identityFactor_eval]

theorem normalize_derivative_block (q z v : ℚ) (hv : v = 1-q) (hqz : q = v*z) (m : ℕ) :
    (m+1 : ℚ)*factorialMoment q 1 m =
      v^m * ((m+1 : ℚ)*(identityFactor (m+1)).eval z -
        (1+z)*(identityFactor (m+1)).derivative.eval z) := by
  let f : ℚ[X] := (1+C z*(1-X))^m
  rw [factorialMoment, normalize_block q z v hv hqz, mul_pow, ← map_pow,
    ← smul_eq_C_mul, mul_smul_comm, map_smul, smul_eq_mul, identityFactor_eval, factorDeriv_eval,
    pow_one]
  have h : (1+C z*(1-X))^(m+1) = f + z • ((1-X)*f) := by
    rw [pow_succ, smul_eq_C_mul]
    change f * (1 + C z * (1-X)) = _
    ring
  rw [h, map_add, map_smul, smul_eq_mul]
  have he : f - (1-X)*f = X*f := by ring
  have hf := congrArg factorialFunctional he
  rw [map_sub] at hf
  rw [← hf]
  ring

end A1C9.VirtualCharacter
