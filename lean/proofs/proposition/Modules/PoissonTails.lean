import UniformLoss
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

open scoped BigOperators

namespace A1C9.VirtualCharacter

noncomputable def poissonWeight (n j : ℕ) : ℝ :=
  Real.exp (-(n : ℝ)) * ((n : ℝ)^j / (j.factorial : ℝ))

private theorem hasSum_poissonTilt (n : ℕ) (t : ℝ) :
    HasSum (fun j => poissonWeight n j * t^j) (Real.exp ((n : ℝ)*(t-1))) := by
  rw [show (n : ℝ)*(t-1) = -(n : ℝ) + (n : ℝ)*t by ring, Real.exp_add,
    congrFun Real.exp_eq_exp_ℝ ((n : ℝ)*t)]
  convert (NormedSpace.expSeries_div_hasSum_exp ((n : ℝ)*t)).mul_left
    (Real.exp (-(n : ℝ))) using 1
  funext j
  simp only [poissonWeight, mul_pow]
  ring

theorem hasSum_poissonWeight (n : ℕ) : HasSum (poissonWeight n) 1 := by
  simpa using hasSum_poissonTilt n 1

/-- Exponential Markov with a rational tilt. The finite event includes its
right endpoint, so the same inequality also bounds the strict event. -/
theorem poissonTail_le_of_tilt (n c d : ℕ) {r rate : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1)
    (hguard : 1 ≤ r^c * Real.exp (1-r^d-rate)) :
    (∑ j ∈ Finset.range (c*n/d+1), poissonWeight n j) ≤ Real.exp (-(rate*(n : ℝ))) := by
  let s := Finset.range (c*n/d+1)
  have hpoint (j : ℕ) (hj : j ∈ s) :
      r^(c*n) * poissonWeight n j ≤ poissonWeight n j * (r^d)^j := by
    have hj' : j ≤ c*n/d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmul : d*j ≤ c*n := by
      calc
        d*j ≤ d*(c*n/d) := Nat.mul_le_mul_left _ hj'
        _ ≤ c*n := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    rw [← pow_mul, mul_comm (r ^ (c*n))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr1 hmul) (by
      unfold poissonWeight
      positivity)
  have hsum : r^(c*n) * (∑ j ∈ s, poissonWeight n j) ≤
      Real.exp ((n : ℝ)*(r^d-1)) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum hpoint).trans
      (sum_le_hasSum s (fun j _ => by unfold poissonWeight; positivity)
        (hasSum_poissonTilt n (r^d)))
  have hpow : 1 ≤ (r^c * Real.exp (1-r^d-rate))^n := one_le_pow₀ hguard
  rw [mul_pow, ← pow_mul, ← Real.exp_nat_mul] at hpow
  have hcomp := mul_le_mul_of_nonneg_right hpow (Real.exp_pos ((n : ℝ)*(r^d-1))).le
  rw [one_mul, mul_assoc, ← Real.exp_add,
    show (n : ℝ)*(1-r^d-rate)+(n : ℝ)*(r^d-1) = -(rate*(n : ℝ)) by ring] at hcomp
  exact le_of_mul_le_mul_left (hsum.trans hcomp) (by positivity)

private theorem rationalTilt_valid (r rate : ℝ) (c d : ℕ) (hr : 0 ≤ r)
    (hx : 0 ≤ 1-r^d-rate)
    (hguard : 1 ≤ r^c * (1+(1-r^d-rate)+(1-r^d-rate)^2/2+(1-r^d-rate)^3/6)) :
    1 ≤ r^c * Real.exp (1-r^d-rate) :=
  hguard.trans (mul_le_mul_of_nonneg_left (exp_lower_three _ hx) (pow_nonneg hr _))

theorem poissonTail_two_thirds (n : ℕ) :
    (∑ j ∈ Finset.range (2*n/3+1), poissonWeight n j) ≤ Real.exp (-((1/16 : ℝ)*n)) :=
  poissonTail_le_of_tilt n 2 3 (r := 7/8) (by norm_num) (by norm_num)
    (rationalTilt_valid _ _ _ _ (by norm_num) (by norm_num) (by norm_num))

theorem poissonTail_half (n : ℕ) :
    (∑ j ∈ Finset.range (1*n/2+1), poissonWeight n j) ≤ Real.exp (-((3/20 : ℝ)*n)) :=
  poissonTail_le_of_tilt n 1 2 (r := 5/7) (by norm_num) (by norm_num)
    (rationalTilt_valid _ _ _ _ (by norm_num) (by norm_num) (by norm_num))

theorem poissonTail_third (n : ℕ) :
    (∑ j ∈ Finset.range (1*n/3+1), poissonWeight n j) ≤ Real.exp (-((7/24 : ℝ)*n)) :=
  poissonTail_le_of_tilt n 1 3 (r := 5/7) (by norm_num) (by norm_num)
    (rationalTilt_valid _ _ _ _ (by norm_num) (by norm_num) (by norm_num))

theorem poissonTail_eighth (n : ℕ) :
    (∑ j ∈ Finset.range (1*n/8+1), poissonWeight n j) ≤ Real.exp (-((3/5 : ℝ)*n)) :=
  poissonTail_le_of_tilt n 1 8 (r := 3/4) (by norm_num) (by norm_num)
    (rationalTilt_valid _ _ _ _ (by norm_num) (by norm_num) (by norm_num))

end A1C9.VirtualCharacter
