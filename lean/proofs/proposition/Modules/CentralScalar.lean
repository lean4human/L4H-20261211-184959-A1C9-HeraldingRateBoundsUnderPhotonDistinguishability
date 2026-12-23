import ShiftedFactorialRatio

open scoped BigOperators

namespace A1C9.VirtualCharacter

open Polynomial Matrix

/-- The exact scalar from the subgroup trace and the literal signed central sum. -/
noncomputable def subgroupTraceScalar {d : ℕ} (rows : RowIndex d → ℕ) : ℚ :=
  let n := ∑ i, rows i
  let denominator := ((n.factorial : ℕ) : ℚ) *
    (prefixMatrix rows).det.coeff n
  ∑ m ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ (m - 1) * (m : ℚ) * (n.descFactorial m : ℚ) /
      (n : ℚ) ^ m * (((n - m).factorial : ℚ) *
        (prefixMatrix rows).det.coeff (n - m)) / denominator

noncomputable def fallingDetScalar {d : ℕ} (rows : RowIndex d → ℕ) : ℚ :=
  let n := ∑ i, rows i
  let a := rowNode rows
  ∑ m ∈ Finset.range (n + 1),
    (-1 : ℚ) ^ (m - 1) * (m : ℚ) / (n : ℚ) ^ m *
      ((firstColumnReplacement a m).det / (firstColumnReplacement a 0).det)

/-- Removes the subgroup-order factorial and converts the determinant
quotient to the falling-power version used for divided differences. -/
theorem subgroupTraceScalar_eq_fallingDetScalar {d : ℕ} (rows : RowIndex d → ℕ) :
    subgroupTraceScalar rows = fallingDetScalar rows := by
  classical
  let n := ∑ i, rows i
  have hmzero : (0 : ℕ) ≤ ∑ i, rows i := Nat.zero_le _
  have h₀ := prefix_det_coeff_eq_shifted_det rows 0 hmzero
  rw [Nat.sub_zero] at h₀
  unfold subgroupTraceScalar fallingDetScalar
  dsimp only
  apply Finset.sum_congr rfl
  intro m hm
  have hmn : m ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  have hfact : (n.descFactorial m : ℚ) * ((n - m).factorial : ℚ) =
      (n.factorial : ℚ) := by
    exact_mod_cast (Nat.mul_comm _ _).trans (Nat.factorial_mul_descFactorial hmn)
  rw [prefix_det_coeff_eq_shifted_det rows m hmn, h₀, ← shifted_det_ratio]
  calc
    _ = ((n.factorial : ℚ) *
          (((-1 : ℚ) ^ (m - 1) * (m : ℚ) / (n : ℚ) ^ m) * (shiftedMatrix rows m).det)) /
        ((n.factorial : ℚ) * (shiftedMatrix rows 0).det) := by
      rw [← hfact]
      ring
    _ = _ := by
      have hn : (n.factorial : ℚ) ≠ 0 := by positivity
      rw [mul_div_mul_left _ _ hn]
      ring

end A1C9.VirtualCharacter
