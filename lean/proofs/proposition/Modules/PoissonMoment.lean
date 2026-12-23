import PoissonTails
import FallingMoment
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace A1C9.VirtualCharacter

private theorem poissonWeight_nonneg (n j : ℕ) : 0 ≤ poissonWeight n j := by
  unfold poissonWeight
  positivity

private theorem poissonWeight_succ (n j : ℕ) :
    ((j+1 : ℕ) : ℝ) * poissonWeight n (j+1) = (n : ℝ) * poissonWeight n j := by
  unfold poissonWeight
  rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h : ((j+1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

noncomputable def poissonRecipTerm (n r j : ℕ) : ℝ :=
  poissonWeight n j / ((j : ℝ) + r + 1)

theorem poissonRecipTerm_summable (n r : ℕ) :
    Summable (poissonRecipTerm n r) := by
  refine Summable.of_nonneg_of_le (f := poissonWeight n) ?_ ?_
    (hasSum_poissonWeight n).summable
  · intro j
    unfold poissonRecipTerm
    exact div_nonneg (poissonWeight_nonneg n j) (by positivity)
  · intro j
    unfold poissonRecipTerm
    exact div_le_self (poissonWeight_nonneg n j) (by linarith [show 0 ≤ (j : ℝ) by positivity, show 0 ≤ (r : ℝ) by positivity])

noncomputable def poissonRecip (n r : ℕ) : ℝ :=
  (n : ℝ) * ∑' j, poissonRecipTerm n r j

theorem poissonRecip_zero (n : ℕ) : poissonRecip n 0 = 1 - Real.exp (-(n : ℝ)) := by
  unfold poissonRecip
  rw [← (poissonRecipTerm_summable n 0).tsum_mul_left]
  have hshift : (fun j => (n : ℝ) * poissonRecipTerm n 0 j) =
      fun j => poissonWeight n (j+1) := by
    funext j
    unfold poissonRecipTerm
    rw [← mul_div_assoc, ← poissonWeight_succ n j]
    push_cast
    simp only [add_zero]
    field_simp
  rw [hshift]
  have hsum := (hasSum_poissonWeight n).summable.tsum_eq_zero_add
  rw [(hasSum_poissonWeight n).tsum_eq] at hsum
  have hzero : poissonWeight n 0 = Real.exp (-(n : ℝ)) := by simp [poissonWeight]
  rw [hzero] at hsum
  linarith

theorem poissonRecip_succ {n : ℕ} (hn : 0 < n) (r : ℕ) :
    poissonRecip n (r+1) = 1 - ((r+1 : ℕ) : ℝ) / n * poissonRecip n r := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hshift : ∀ j : ℕ, (n : ℝ) * poissonRecipTerm n (r+1) j +
      ((r+1 : ℕ) : ℝ) * poissonRecipTerm n r (j+1) = poissonWeight n (j+1) := by
    intro j
    unfold poissonRecipTerm
    rw [← mul_div_assoc, ← poissonWeight_succ n j]
    push_cast
    field_simp
    ring
  have hs := ((poissonRecipTerm_summable n (r+1)).mul_left (n : ℝ)).tsum_add
    (((summable_nat_add_iff 1).2 (poissonRecipTerm_summable n r)).mul_left
      ((r+1 : ℕ) : ℝ))
  simp_rw [hshift] at hs
  rw [(poissonRecipTerm_summable n (r+1)).tsum_mul_left,
    ((summable_nat_add_iff 1).2 (poissonRecipTerm_summable n r)).tsum_mul_left] at hs
  have hweight := (hasSum_poissonWeight n).summable.tsum_eq_zero_add
  rw [(hasSum_poissonWeight n).tsum_eq] at hweight
  have hrecip := (poissonRecipTerm_summable n r).tsum_eq_zero_add
  have hz : poissonWeight n 0 = ((r+1 : ℕ) : ℝ) * poissonRecipTerm n r 0 := by
    unfold poissonRecipTerm
    push_cast
    simp only [zero_add]
    field_simp
  unfold poissonRecip
  rw [show ((r+1 : ℕ) : ℝ) / n * ((n : ℝ) * ∑' j, poissonRecipTerm n r j) =
    ((r+1 : ℕ) : ℝ) * ∑' j, poissonRecipTerm n r j by field_simp]
  rw [hrecip, mul_add, ← hz]
  linarith

theorem unweightedMoment_sub_poissonRecip {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (unweightedMoment n r : ℝ) - poissonRecip n r =
    Real.exp (-(n : ℝ)) * ((-1 : ℝ)^r * (r.factorial : ℝ) / (n : ℝ)^r) := by
  induction r with
  | zero => simp [poissonRecip_zero]
  | succ r ih =>
      rw [unweightedMoment_succ, poissonRecip_succ hn]
      push_cast
      rw [show (1 - ((r : ℝ)+1) / n * (unweightedMoment n r : ℝ)) -
          (1 - ((r : ℝ)+1) / n * poissonRecip n r) =
          -(((r : ℝ)+1) / n) * ((unweightedMoment n r : ℝ) - poissonRecip n r) by ring, ih]
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, pow_succ]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

/-- The exact signed correction to the reciprocal Poisson moment. -/
theorem photonMoment_sub_poissonRecip_difference {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (photonMoment n r : ℝ) - (n : ℝ) * (poissonRecip n r - poissonRecip n (r+1)) =
    Real.exp (-(n : ℝ)) *
      ((-1 : ℝ)^r * ((n : ℝ)+r+1) * (r.factorial : ℝ) / (n : ℝ)^r) := by
  rw [photonMoment_eq_unweighted_difference hn]
  push_cast
  rw [show (n : ℝ) * ((unweightedMoment n r : ℝ) - (unweightedMoment n (r+1) : ℝ)) -
    (n : ℝ) * (poissonRecip n r - poissonRecip n (r+1)) =
      (n : ℝ) * (((unweightedMoment n r : ℝ) - poissonRecip n r) -
        ((unweightedMoment n (r+1) : ℝ) - poissonRecip n (r+1))) by ring,
    unweightedMoment_sub_poissonRecip hn, unweightedMoment_sub_poissonRecip hn,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ, pow_succ]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp
  ring

end A1C9.VirtualCharacter
