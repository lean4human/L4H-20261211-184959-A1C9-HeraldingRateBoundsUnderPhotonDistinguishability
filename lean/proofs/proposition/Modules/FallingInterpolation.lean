import CentralScalar
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped BigOperators Classical Matrix
open Polynomial Matrix

namespace A1C9.VirtualCharacter

/-- Use the already pinned polynomial columns, with their descending degrees. -/
private noncomputable def fallingColumns (d : ℕ) (j : RowIndex d) : ℚ[X] :=
  descPochhammer ℚ (d - j.val)

private theorem fallingColumns_zero (d : ℕ) :
    fallingColumns d 0 = descPochhammer ℚ d := by simp [fallingColumns]

private theorem eval_fallingColumns {d : ℕ} (a : RowIndex d → ℕ) (i j : RowIndex d) :
    (fallingColumns d j).eval (a i : ℚ) = firstColumnReplacement a 0 i j := by
  rw [fallingColumns, descPochhammer_eval_eq_descFactorial]
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [firstColumnReplacement]
  · simp [firstColumnReplacement]

/-- Every polynomial of degree at most d has coordinates in the d+1 descending
monic falling powers. Its coefficient at d is the first coordinate. -/
private theorem fallingCoordinates {d : ℕ} (a : RowIndex d → ℕ) (ha : StrictAnti a)
    (p : ℚ[X]) (hp : p.natDegree ≤ d) :
    ∃ c : RowIndex d → ℚ, p = ∑ j, C (c j) * fallingColumns d j ∧ p.coeff d = c 0 := by
  classical
  let v : RowIndex d → ℚ := fun i => a i
  let A := firstColumnReplacement a 0
  have hA : A.det ≠ 0 := straight_falling_det_ne_zero a ha
  let c : RowIndex d → ℚ := A⁻¹ *ᵥ fun i => p.eval (v i)
  have hunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hAc : A *ᵥ c = fun i => p.eval (v i) := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  let q : ℚ[X] := ∑ j, C (c j) * fallingColumns d j
  have hqdeg : q.degree < (d + 1 : ℕ) := by
    have hle : q.natDegree ≤ d := by
      apply Polynomial.natDegree_sum_le_of_forall_le _ _
      intro j _
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (by rw [fallingColumns, descPochhammer_natDegree]; omega)
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hle) (by exact_mod_cast Nat.lt_succ_self d)
  have heval (i : RowIndex d) : p.eval (v i) = q.eval (v i) := by
    have hi := congrFun hAc i
    simp only [Matrix.mulVec, dotProduct, A] at hi
    simpa only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      ← eval_fallingColumns, mul_comm] using hi.symm
  have hinj : Function.Injective v := fun i j h => ha.injective (by change (a i : ℚ) = (a j : ℚ) at h; exact_mod_cast h)
  have hpdeg : p.degree < (d + 1 : ℕ) :=
    lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self d)
  have he : p = q := by
    let s : Finset (RowIndex d) := Finset.univ
    calc
      p = Lagrange.interpolate s v (fun i => q.eval (v i)) :=
        Lagrange.eq_interpolate_of_eval_eq _ hinj.injOn (by simpa [s] using hpdeg)
          (fun i _ => heval i)
      _ = q := (Lagrange.eq_interpolate hinj.injOn (by simpa [s] using hqdeg)).symm
  refine ⟨c, he, ?_⟩
  rw [he]
  simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  rw [Finset.sum_eq_single (0 : RowIndex d)]
  · rw [fallingColumns_zero]
    have hh : (descPochhammer ℚ d).coeff d = 1 := by
      simpa only [descPochhammer_natDegree] using (monic_descPochhammer ℚ d).coeff_natDegree
    rw [hh, mul_one]
  · intro j _ hj
    have hjv : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    have hlt : (fallingColumns d j).natDegree < d := by
      rw [fallingColumns, descPochhammer_natDegree]
      have hle := j.isLt
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · simp

/-- A column replacement divided by the original monic determinant equals the
top coefficient of the interpolating polynomial. This avoids cofactor signs. -/
theorem fallingDetRatio_eq_lagrange {d : ℕ} (a : RowIndex d → ℕ)
    (ha : StrictAnti a) (m : ℕ) :
    (firstColumnReplacement a m).det / (firstColumnReplacement a 0).det =
      ∑ i : RowIndex d, ((a i).descFactorial (m + d) : ℚ) /
        ∏ j ∈ (Finset.univ : Finset (RowIndex d)).erase i, ((a i : ℚ) - (a j : ℚ)) := by
  classical
  let v : RowIndex d → ℚ := fun i => a i
  let f : RowIndex d → ℚ := fun i => (a i).descFactorial (m + d)
  let s : Finset (RowIndex d) := Finset.univ
  let p := Lagrange.interpolate s v f
  have hinj : Function.Injective v := fun i j h => ha.injective (by change (a i : ℚ) = (a j : ℚ) at h; exact_mod_cast h)
  have hp : p.natDegree ≤ d := by
    apply Polynomial.natDegree_le_of_degree_le
    simpa [p, s] using Lagrange.degree_interpolate_le (s := s) f hinj.injOn
  obtain ⟨c, hc, hc0⟩ := fallingCoordinates a ha p hp
  have hf (i : RowIndex d) : f i = ∑ j, (c j) • firstColumnReplacement a 0 i j := by
    have h := Lagrange.eval_interpolate_at_node f hinj.injOn (Finset.mem_univ i)
    change p.eval (v i) = f i at h
    rw [hc] at h
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      v, eval_fallingColumns, smul_eq_mul] using h.symm
  have he : firstColumnReplacement a m = (firstColumnReplacement a 0).updateCol 0 f := by
    ext i j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [firstColumnReplacement, f]
    · simp [firstColumnReplacement]
  rw [he, show f = (fun i => ∑ j, (c j) • firstColumnReplacement a 0 i j) from funext hf,
    Matrix.det_updateCol_sum, smul_eq_mul,
    mul_div_cancel_right₀ _ (straight_falling_det_ne_zero a ha), ← hc0]
  simp only [p, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, s]
  apply Finset.sum_congr rfl
  intro i hi
  have hd : (Lagrange.basis s v i).natDegree = d := by
    simpa [s] using (Lagrange.natDegree_basis (v := v) hinj.injOn hi)
  have hl := Lagrange.leadingCoeff_basis (v := v) hinj.injOn hi
  have hcoef : (Lagrange.basis s v i).coeff d = (Lagrange.basis s v i).leadingCoeff := by
    rw [Polynomial.leadingCoeff, hd]
  rw [hcoef, hl, div_eq_mul_inv]

end A1C9.VirtualCharacter
