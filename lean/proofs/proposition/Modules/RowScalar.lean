import FallingInterpolation
import FrobeniusCoordinates
import Mathlib.Data.Nat.Factorial.BigOperators

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

/-- The falling power splits at d. The equality also holds when the row
coordinate is nonpositive because the first falling product vanishes. -/
theorem falling_power_split (a d m : ℕ) :
    a.descFactorial (m + d) = a.descFactorial d * (a - d).descFactorial m := by
  rw [← Nat.descFactorial_mul_descFactorial (Nat.le_add_left d m),
    Nat.add_sub_cancel, Nat.mul_comm]

private theorem photonPolynomial_eq_commonRange {n k : ℕ} (hk : k ≤ n) :
    photonPolynomial n k = ∑ m ∈ Finset.range (n + 1),
      (-1 : ℚ)^(m - 1) * (m : ℚ) * (k.descFactorial m : ℚ) / (n : ℚ)^m := by
  unfold photonPolynomial
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hk))
  intro m hm hmk
  have hlt : k < m := by
    by_contra hn
    exact hmk (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_gt hn)))
  simp [Nat.descFactorial_of_lt hlt]

def rowDividedWeight {d : ℕ} (rows : RowIndex d → ℕ) (i : RowIndex d) : ℚ :=
  ((rowNode rows i).descFactorial d : ℚ) /
    ∏ j ∈ (Finset.univ : Finset (RowIndex d)).erase i,
      ((rowNode rows i : ℚ) - (rowNode rows j : ℚ))

theorem fallingDetScalar_eq_rowSum {d : ℕ} (rows : RowIndex d → ℕ) (hr : Antitone rows) :
    fallingDetScalar rows = ∑ i, rowDividedWeight rows i *
      photonPolynomial (∑ j, rows j) (rowArm rows i) := by
  classical
  let n : ℕ := ∑ i, rows i
  have hnodes : StrictAnti (rowNode rows) := by
    intro i j hij
    have h := hr hij.le
    change i.val < j.val at hij
    have hi := i.isLt
    have hj := j.isLt
    simp only [rowNode]
    omega
  have ha (i : RowIndex d) : rowNode rows i - d = rowArm rows i := by
    have hi := i.isLt
    simp only [rowNode, rowArm]
    omega
  have hle (i : RowIndex d) : rowArm rows i ≤ n :=
    (Nat.sub_le _ _).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  unfold fallingDetScalar
  simp_rw [fallingDetRatio_eq_lagrange _ hnodes, falling_power_split, ha, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [photonPolynomial_eq_commonRange (hle i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  unfold rowDividedWeight
  dsimp only [n]
  push_cast
  ring

theorem fallingDetScalar_eq_diagonalSum {d : ℕ} (rows : RowIndex d → ℕ)
    (hr : Antitone rows) :
    fallingDetScalar rows = ∑ i ∈ diagonalRows rows,
      rowDividedWeight rows i * photonPolynomial (∑ j, rows j) (rowArm rows i) := by
  classical
  rw [fallingDetScalar_eq_rowSum rows hr]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i _ hi
  have hz : rowArm rows i = 0 := by
    apply Nat.sub_eq_zero_of_le
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_of_not_ge h⟩)
  simp [hz, photonPolynomial]

end A1C9.VirtualCharacter
