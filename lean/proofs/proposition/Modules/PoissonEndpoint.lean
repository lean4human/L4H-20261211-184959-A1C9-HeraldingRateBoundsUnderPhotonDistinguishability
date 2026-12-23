import PoissonMoment
import LowerIntake

open scoped BigOperators

namespace A1C9.VirtualCharacter

noncomputable def poissonDoubleRecip (n k : ℕ) : ℝ :=
  (n : ℝ)^2 * ∑' j, poissonWeight n j / (((j : ℝ)+k)*((j : ℝ)+k+1))

theorem poissonDoubleRecip_eq (n r : ℕ) :
    poissonDoubleRecip n (r+1) = (n : ℝ) * (poissonRecip n r - poissonRecip n (r+1)) := by
  unfold poissonDoubleRecip poissonRecip
  have h (j : ℕ) :
      poissonWeight n j / (((j : ℝ)+(r+1))*((j : ℝ)+(r+1)+1)) =
      poissonWeight n j / ((j : ℝ)+r+1) - poissonWeight n j / ((j : ℝ)+(r+1)+1) := by
    have h1 : 0 < (j : ℝ)+r+1 := by positivity
    have h2 : 0 < (j : ℝ)+r+1+1 := by positivity
    rw [← add_assoc]
    field_simp [h1.ne', h2.ne']
    ring
  push_cast at h ⊢
  simp_rw [h]
  have heq : (fun j : ℕ => poissonWeight n j / ((j : ℝ)+r+1) -
      poissonWeight n j / ((j : ℝ)+((r : ℝ)+1)+1)) =
      fun j => poissonRecipTerm n r j - poissonRecipTerm n (r+1) j := by
    funext j
    simp only [poissonRecipTerm, Nat.cast_add, Nat.cast_one]
  rw [heq]
  change (n : ℝ)^2 * (∑' j, (poissonRecipTerm n r j - poissonRecipTerm n (r+1) j)) = _
  rw [(poissonRecipTerm_summable n r).tsum_sub (poissonRecipTerm_summable n (r+1))]
  ring


theorem photonMoment_poisson_expansion {n : ℕ} (hn : 0 < n) (r : ℕ) :
    (photonMoment n r : ℝ) = poissonDoubleRecip n (r+1) +
    Real.exp (-(n : ℝ)) *
      ((-1 : ℝ)^r * ((n : ℝ)+r+1) * (r.factorial : ℝ) / (n : ℝ)^r) := by
  rw [poissonDoubleRecip_eq]
  linarith only [photonMoment_sub_poissonRecip_difference hn r]

noncomputable def normalizedFrobeniusResidue {n : ℕ} (p : Nat.Partition n)
    (i : RowIndex n) : ℝ :=
  ((∏ j ∈ diagonalRows (partitionRows p),
    ((rowArm (partitionRows p) i : ℝ) + rowLeg (partitionRows p) j)) /
      ∏ j ∈ (diagonalRows (partitionRows p)).erase i,
        ((rowArm (partitionRows p) i : ℝ) - rowArm (partitionRows p) j)) / n

/-- Exact shape decomposition into Poisson moments and their signed corrections. -/
theorem partition_frobenius_poisson_expansion {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (frobeniusScalar (partitionRows p) : ℝ) =
      ∑ i ∈ diagonalRows (partitionRows p), normalizedFrobeniusResidue p i *
        (poissonDoubleRecip n (rowArm (partitionRows p) i) +
          Real.exp (-(n : ℝ)) * ((-1 : ℝ)^(rowArm (partitionRows p) i - 1) *
          ((n : ℝ)+(rowArm (partitionRows p) i - 1 : ℕ)+1) *
          ((rowArm (partitionRows p) i - 1).factorial : ℝ) /
          (n : ℝ)^(rowArm (partitionRows p) i - 1))) := by
  unfold frobeniusScalar
  rw [partitionRows_sum]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have ha := partition_arm_pos p hi
  have hs : rowArm (partitionRows p) i - 1 + 1 = rowArm (partitionRows p) i := by omega
  rw [photonMoment_poisson_expansion hn, hs]
  unfold normalizedFrobeniusResidue
  ring

end A1C9.VirtualCharacter
