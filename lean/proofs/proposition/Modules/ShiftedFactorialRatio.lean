import SubgroupDeterminant
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer

open scoped BigOperators
open Matrix Polynomial

namespace A1C9.VirtualCharacter

def rowNode {d : ℕ} (rows : RowIndex d → ℕ) (i : RowIndex d) : ℕ :=
  rows i + (d - i.val)

def firstColumnReplacement {d : ℕ} (a : RowIndex d → ℕ) (m : ℕ) :
    Matrix (RowIndex d) (RowIndex d) ℚ :=
  fun i j => Fin.cases ((a i).descFactorial (m + d) : ℚ)
    (fun k => ((a i).descFactorial (d - k.succ.val) : ℚ)) j

private theorem factorial_mul_invFact_sub (a k : ℕ) :
    (a.factorial : ℚ) * invFact ((a : ℤ) - (k : ℤ)) = (a.descFactorial k : ℚ) := by
  by_cases h : k ≤ a
  · have h' : 0 ≤ (a : ℤ) - (k : ℤ) := by omega
    have ht : ((a : ℤ) - (k : ℤ)).toNat = a - k := by omega
    rw [invFact, ite_eq_left h', ht]
    have hf : (a.factorial : ℚ) = ((a - k).factorial : ℚ) * (a.descFactorial k : ℚ) := by
      exact_mod_cast (Nat.factorial_mul_descFactorial h).symm
    rw [hf]
    have hn : ((a - k).factorial : ℚ) ≠ 0 := by positivity
    field_simp [hn]
  · have h' : ¬ 0 ≤ (a : ℤ) - (k : ℤ) := by omega
    rw [invFact, ite_eq_right h', mul_zero, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]
    rfl

theorem shifted_det_mul_factorials {d : ℕ} (rows : RowIndex d → ℕ) (m : ℕ) :
    (∏ i, ((rowNode rows i).factorial : ℚ)) * (shiftedMatrix rows m).det =
      (firstColumnReplacement (rowNode rows) m).det := by
  rw [← Matrix.det_mul_column]
  congr 1
  ext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · change ((rowNode rows i).factorial : ℚ) *
      invFact (hookIndex rows i 0 - (m : ℤ)) =
        ((rowNode rows i).descFactorial (m + d) : ℚ)
    rw [← factorial_mul_invFact_sub]
    congr 2
    simp [rowNode, hookIndex, Nat.cast_sub (show i.val ≤ d by omega)]
    omega
  · change ((rowNode rows i).factorial : ℚ) * invFact (hookIndex rows i k.succ) =
        ((rowNode rows i).descFactorial (d - k.succ.val) : ℚ)
    rw [← factorial_mul_invFact_sub]
    congr 2
    simp [rowNode, hookIndex, Nat.cast_sub (show i.val ≤ d by omega)]
    omega

theorem straight_falling_det_ne_zero {d : ℕ} (a : RowIndex d → ℕ)
    (ha : StrictAnti a) : (firstColumnReplacement a 0).det ≠ 0 := by
  let aQ := fun i : RowIndex d => (a i : ℚ)
  have hInj : Function.Injective aQ := fun i j h =>
    ha.injective (by change (a i : ℚ) = (a j : ℚ) at h; exact_mod_cast h)
  have he : (firstColumnReplacement a 0).submatrix id Fin.rev =
      Matrix.of (fun i j => (descPochhammer ℚ j.val).eval (aQ i)) := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, descPochhammer_eval_eq_descFactorial]
    change firstColumnReplacement a 0 i j.rev = ((a i).descFactorial j.val : ℚ)
    have hk (k : RowIndex d) :
        firstColumnReplacement a 0 i k = ((a i).descFactorial k.rev.val : ℚ) := by
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [firstColumnReplacement]
      · simp [firstColumnReplacement, Fin.val_rev]
    simpa only [Fin.rev_rev] using hk j.rev
  have hd :
      ((firstColumnReplacement a 0).submatrix id Fin.rev).det =
        (Matrix.vandermonde aQ).det := by
    rw [he]
    exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde aQ
      (fun j => descPochhammer ℚ j.val)
      (fun j => descPochhammer_natDegree _ _)
      (fun j => monic_descPochhammer _ _)).symm
  intro hn
  have hz : ((firstColumnReplacement a 0).submatrix id Fin.rev).det = 0 := by
    rw [show (Fin.rev : RowIndex d → RowIndex d) =
      ⇑(Fin.revPerm : Equiv.Perm (RowIndex d)) from rfl, Matrix.det_permute', hn, mul_zero]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hInj (hd.symm.trans hz)

theorem shifted_det_ratio {d : ℕ} (rows : RowIndex d → ℕ) (m : ℕ) :
    (shiftedMatrix rows m).det / (shiftedMatrix rows 0).det =
      (firstColumnReplacement (rowNode rows) m).det /
        (firstColumnReplacement (rowNode rows) 0).det := by
  rw [← shifted_det_mul_factorials, ← shifted_det_mul_factorials]
  have hf : (∏ i, ((rowNode rows i).factorial : ℚ)) ≠ 0 := by positivity
  exact (mul_div_mul_left _ _ hf).symm

theorem shifted_det_straight_ne_zero {d : ℕ} (rows : RowIndex d → ℕ)
    (ha : StrictAnti (rowNode rows)) : (shiftedMatrix rows 0).det ≠ 0 := by
  intro h
  apply straight_falling_det_ne_zero (rowNode rows) ha
  rw [← shifted_det_mul_factorials, h, mul_zero]

end A1C9.VirtualCharacter
