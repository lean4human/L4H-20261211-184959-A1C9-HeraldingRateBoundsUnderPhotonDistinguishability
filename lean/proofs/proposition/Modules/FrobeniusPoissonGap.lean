import ResiduePartialFraction
import Mathlib.Analysis.Normed.Group.InfiniteSum

open scoped BigOperators

namespace A1C9.VirtualCharacter

noncomputable def rowForwardDifference (n : ℕ) (y : ℝ) : ℝ :=
  1 / ((1 + y) * (1 + y + 1 / (n : ℝ)))

noncomputable def forwardGap {n : ℕ} (p : Nat.Partition n) (y : ℝ) : ℝ :=
  partitionForwardDifference p y - rowForwardDifference n y

noncomputable def photonSignedCorrection (n r : ℕ) : ℝ :=
  Real.exp (-(n : ℝ)) *
    ((-1 : ℝ)^r * ((n : ℝ)+r+1) * (r.factorial : ℝ) / (n : ℝ)^r)

noncomputable def partitionCorrectionGap {n : ℕ} (p : Nat.Partition n) : ℝ :=
  (∑ i ∈ diagonalRows (partitionRows p), normalizedFrobeniusResidue p i *
    photonSignedCorrection n (rowArm (partitionRows p) i - 1)) -
    photonSignedCorrection n (n - 1)

private theorem weight_nonneg (n j : ℕ) : 0 ≤ poissonWeight n j := by
  unfold poissonWeight
  positivity

theorem poissonDoubleRecip_summable (n k : ℕ) (hk : 0 < k) :
    Summable (fun j : ℕ => poissonWeight n j *
      ((n : ℝ)^2 / (((j : ℝ)+k)*((j : ℝ)+k+1)))) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  refine Summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg n j) (by positivity)) (fun j => ?_)
    ((hasSum_poissonWeight n).summable.mul_left ((n : ℝ)^2))
  have hj : (0 : ℝ) ≤ j := by positivity
  have h1 : (1 : ℝ) ≤ (j : ℝ)+k := by linarith
  have h2 : (1 : ℝ) ≤ (j : ℝ)+k+1 := by linarith
  have hden : (1 : ℝ) ≤ ((j : ℝ)+k)*((j : ℝ)+k+1) :=
    one_le_mul_of_one_le_of_one_le h1 h2
  simpa only [mul_comm ((n : ℝ)^2)] using
    mul_le_mul_of_nonneg_left (div_le_self (sq_nonneg (n : ℝ)) hden) (weight_nonneg n j)

private theorem tsum_poissonDoubleRecip (n k : ℕ) :
    (∑' j : ℕ, poissonWeight n j * ((n : ℝ)^2 / (((j : ℝ)+k)*((j : ℝ)+k+1)))) =
      poissonDoubleRecip n k := by
  unfold poissonDoubleRecip
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  ring

private theorem rowForwardDifference_at_sample {n : ℕ} (hn : 0 < n) (j : ℕ) :
    rowForwardDifference n ((j : ℝ) / n) =
      (n : ℝ)^2 / (((j : ℝ)+n)*((j : ℝ)+n+1)) := by
  unfold rowForwardDifference
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hj : (0 : ℝ) ≤ j := by positivity
  have h1 : 0 < (j : ℝ) + n := by linarith
  have h2 : 0 < (j : ℝ) + n + 1 := by linarith
  rw [show (1 : ℝ) + (j : ℝ)/n = ((j : ℝ)+n)/n by field_simp; ring,
    show ((j : ℝ)+n)/n + 1/n = ((j : ℝ)+n+1)/n by field_simp]
  field_simp [hn'.ne', h1.ne', h2.ne']

private theorem shapeForward_at_sample {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) (j : ℕ) :
    partitionForwardDifference p ((j : ℝ) / n) =
      ∑ i ∈ diagonalRows (partitionRows p), normalizedFrobeniusResidue p i *
        ((n : ℝ)^2 / (((j : ℝ)+rowArm (partitionRows p) i) *
          ((j : ℝ)+rowArm (partitionRows p) i+1))) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [partitionForwardDifference_eq_residue_sum hn p (by positivity),
    mul_div_cancel₀ _ hn']

private theorem poisson_shape_sums {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    HasSum (fun j : ℕ => poissonWeight n j * partitionForwardDifference p ((j : ℝ) / n))
      (∑ i ∈ diagonalRows (partitionRows p),
        normalizedFrobeniusResidue p i * poissonDoubleRecip n (rowArm (partitionRows p) i)) := by
  classical
  let K (i : RowIndex n) (j : ℕ) :=
    poissonWeight n j * ((n : ℝ)^2 / (((j : ℝ)+rowArm (partitionRows p) i) *
      ((j : ℝ)+rowArm (partitionRows p) i+1)))
  have hK (i : RowIndex n) (hi : i ∈ diagonalRows (partitionRows p)) :
      HasSum (K i) (poissonDoubleRecip n (rowArm (partitionRows p) i)) := by
    rw [← tsum_poissonDoubleRecip]
    exact (poissonDoubleRecip_summable n _ (partition_arm_pos p hi)).hasSum
  have hs := hasSum_sum (fun i hi => (hK i hi).mul_left (normalizedFrobeniusResidue p i))
  refine hs.congr_fun ?_
  intro j
  rw [shapeForward_at_sample hn p j, Finset.mul_sum]
  symm
  apply Finset.sum_congr rfl
  intro i _
  unfold K
  ring

private theorem poisson_row_sums {n : ℕ} (hn : 0 < n) :
    HasSum (fun j : ℕ => poissonWeight n j * rowForwardDifference n ((j : ℝ) / n))
      (poissonDoubleRecip n n) := by
  simp_rw [rowForwardDifference_at_sample hn, ← tsum_poissonDoubleRecip]
  exact (poissonDoubleRecip_summable n n hn).hasSum

theorem poisson_forwardGap_summable {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    Summable (fun j : ℕ => poissonWeight n j * forwardGap p ((j : ℝ) / n)) := by
  simpa only [forwardGap, mul_sub] using
    ((poisson_shape_sums hn p).sub (poisson_row_sums hn)).summable

/-- The exact rational comparison has a single Poisson expectation and
one signed scalar correction. This binds the original lower premise. -/
theorem partition_gap_eq_poisson {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (frobeniusScalar (partitionRows p) : ℝ) - (photonPolynomial n n : ℝ) =
      (∑' j : ℕ, poissonWeight n j * forwardGap p ((j : ℝ) / n)) +
        partitionCorrectionGap p := by
  classical
  have hs := ((poisson_shape_sums hn p).sub (poisson_row_sums hn)).tsum_eq
  simp only [← mul_sub] at hs
  change (∑' j : ℕ, poissonWeight n j * forwardGap p ((j : ℝ) / n)) = _ at hs
  have hrow : (photonPolynomial n n : ℝ) =
      poissonDoubleRecip n n + photonSignedCorrection n (n-1) := by
    have h : n-1+1 = n := by omega
    have hp := photonPolynomial_succ_eq_moment n (n-1)
    rw [h, div_self (show (n : ℚ) ≠ 0 by exact_mod_cast hn.ne'), one_mul] at hp
    rw [hp, photonMoment_poisson_expansion hn, h]
    rfl
  rw [hs, hrow, partition_frobenius_poisson_expansion hn, partitionCorrectionGap]
  simp only [photonSignedCorrection, mul_add, Finset.sum_add_distrib]
  ring

end A1C9.VirtualCharacter
