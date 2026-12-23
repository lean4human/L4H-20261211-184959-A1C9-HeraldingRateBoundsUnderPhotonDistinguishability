import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

open scoped BigOperators
open Matrix Polynomial

namespace A1C9.VirtualCharacter

variable {K : Type*} [CommRing K]

/-- Cauchy entries after clearing each row's denominators. -/
def rowCleared {d : ℕ} (x y : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  fun i j => ∏ k ∈ Finset.univ.erase j, (1 - x i * y k)

noncomputable def rowPolynomial {d : ℕ} (y : Fin d → K) (j : Fin d) : K[X] :=
  ∏ k ∈ Finset.univ.erase j, (1 - Polynomial.C (y k) * Polynomial.X)

noncomputable def rowCoefficients {d : ℕ} (y : Fin d → K) : Matrix (Fin d) (Fin d) K :=
  fun i j => (rowPolynomial y j).coeff i.val

private theorem natDegree_rowPolynomial {d : ℕ} (y : Fin d → K) (j : Fin d) :
    (rowPolynomial y j).natDegree < d := by
  classical
  have h₁ (k : Fin d) : (1 - Polynomial.C (y k) * Polynomial.X).natDegree ≤ 1 := by
    have h : (Polynomial.C (y k) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_mul_le.trans (by simpa using Polynomial.natDegree_X_le (R := K))
    simpa using
      Polynomial.natDegree_sub_le_of_le (by simp : (1 : K[X]).natDegree ≤ 1) h
  have h₂ : (rowPolynomial y j).natDegree ≤ d - 1 := by
    unfold rowPolynomial
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin d)).erase j, 1 :=
        Finset.sum_le_sum (fun k _ => h₁ k)
      _ = d - 1 := by simp
  have hj : j.val < d := j.isLt
  omega

private theorem eval_rowPolynomial {d : ℕ} (y : Fin d → K) (j : Fin d) (a : K) :
    (rowPolynomial y j).eval a = ∏ k ∈ Finset.univ.erase j, (1 - a * y k) := by
  change (Polynomial.evalRingHom a) (rowPolynomial y j) = _
  unfold rowPolynomial
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp only [map_sub, map_one, map_mul]
  change 1 - (Polynomial.C (y k)).eval a * Polynomial.X.eval a = _
  simp only [Polynomial.eval_C, Polynomial.eval_X, mul_comm (y k)]

theorem rowCleared_eq_vandermonde_mul {d : ℕ} (x y : Fin d → K) :
    rowCleared x y = Matrix.vandermonde x * rowCoefficients y := by
  ext i j
  change (∏ k ∈ Finset.univ.erase j, (1 - x i * y k)) =
    ∑ k : Fin d, x i ^ k.val * (rowPolynomial y j).coeff k.val
  rw [← eval_rowPolynomial]
  conv_lhs =>
    rw [(rowPolynomial y j).as_sum_range' d (natDegree_rowPolynomial y j)]
  calc
    _ = ∑ k ∈ Finset.range d, x i ^ k * (rowPolynomial y j).coeff k := by
      change (Polynomial.evalRingHom (x i)) (∑ k ∈ Finset.range d,
        Polynomial.monomial k ((rowPolynomial y j).coeff k)) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      change (Polynomial.monomial k ((rowPolynomial y j).coeff k)).eval (x i) = _
      rw [Polynomial.eval_monomial, mul_comm]
    _ = _ := (Fin.sum_univ_eq_sum_range _ _).symm

section Field

variable {F : Type*} [Field F]

private theorem rowCleared_inv_diagonal {d : ℕ} (y : Fin d → F)
    (hy : ∀ i, y i ≠ 0) :
    rowCleared (fun i => (y i)⁻¹) y =
      Matrix.diagonal (fun i => ∏ k ∈ Finset.univ.erase i, (1 - (y i)⁻¹ * y k)) := by
  classical
  ext i j
  by_cases hij : i = j
  · subst j
    simp [rowCleared]
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
      (by simp [hy i])

/-- Interpolation by evaluating at the inverse column coordinates.
Only the explicit diagonal product needs to be paired afterward. -/
theorem det_rowCleared_crossmul {d : ℕ} (x y : Fin d → F)
    (hy : ∀ i, y i ≠ 0) :
    (rowCleared x y).det * (Matrix.vandermonde (fun i => (y i)⁻¹)).det =
      (Matrix.vandermonde x).det *
        ∏ i, ∏ k ∈ Finset.univ.erase i, (1 - (y i)⁻¹ * y k) := by
  have h := congrArg Matrix.det (rowCleared_inv_diagonal y hy)
  rw [Matrix.det_diagonal, rowCleared_eq_vandermonde_mul, Matrix.det_mul] at h
  rw [rowCleared_eq_vandermonde_mul, Matrix.det_mul, ← h]
  ring

/-- Pair the two orientations of each off-diagonal factor. -/
theorem diagonalProduct_eq_vandermonde {d : ℕ} (y : Fin d → F)
    (hy : ∀ i, y i ≠ 0) :
    (∏ i, ∏ k ∈ Finset.univ.erase i, (1 - (y i)⁻¹ * y k)) =
      (Matrix.vandermonde y).det *
        (Matrix.vandermonde (fun i => (y i)⁻¹)).det := by
  classical
  let place := fun p : Fin d × Fin d => 1 - (y p.1)⁻¹ * y p.2
  let all := (Finset.univ : Finset (Fin d × Fin d))
  let off := all.filter fun p => p.1 ≠ p.2
  let upper := all.filter fun p => p.1 < p.2
  let lower := all.filter fun p => p.2 < p.1
  have hoff : off = upper ∪ lower := by
    ext ⟨i, j⟩
    simp only [off, upper, lower, Finset.mem_filter, all, Finset.mem_univ,
      true_and, Finset.mem_union]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint upper lower := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (lt_asymm (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2)
  have hswap : (∏ p ∈ lower, place p) = ∏ p ∈ upper, place p.swap := by
    refine Finset.prod_equiv (Equiv.prodComm _ _) ?_ ?_
    · intro p
      simp [upper, lower, all]
    · intro p _
      simp
  have hprod (P : Fin d → Fin d → Prop) [DecidableRel P] (f : Fin d × Fin d → F) :
      (∏ p ∈ all.filter (fun p => P p.1 p.2), f p) =
        ∏ i, ∏ j ∈ Finset.univ.filter (P i), f (i,j) := by
    classical
    let s := all.filter (fun p => P p.1 p.2)
    have hmap : ∀ p ∈ s, p.1 ∈ (Finset.univ : Finset (Fin d)) :=
      fun _ _ => Finset.mem_univ _
    rw [show all.filter (fun p => P p.1 p.2) = s from rfl,
      ← Finset.prod_fiberwise_of_maps_to hmap f]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_bij (fun p _ => p.2)
    · intro p hp
      have h := (Finset.mem_filter.mp hp)
      have h' : P p.1 p.2 := (Finset.mem_filter.mp h.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 ▸ h'⟩
    · intro a ha b hb hab
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      exact Prod.ext (ha'.trans hb'.symm) hab
    · intro j hj
      refine ⟨(i,j), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩, rfl⟩
    · intro p hp
      have he : (i, p.2) = p := Prod.ext (Finset.mem_filter.mp hp).2.symm rfl
      rw [he]
  have hpair : ∀ p : Fin d × Fin d,
      place p * place p.swap =
        (y p.2 - y p.1) * ((y p.2)⁻¹ - (y p.1)⁻¹) := by
    intro p
    change (1 - (y p.1)⁻¹ * y p.2) * (1 - (y p.2)⁻¹ * y p.1) = _
    field_simp [hy p.1, hy p.2]
  calc
    _ = ∏ p ∈ off, place p := by
      change _ = ∏ p ∈ all.filter (fun p => p.1 ≠ p.2), place p
      rw [hprod (· ≠ ·) place]
      refine Finset.prod_congr rfl fun i _ => ?_
      apply Finset.prod_congr
      · ext j
        simp [ne_comm]
      · intro j _
        rfl
    _ = ∏ p ∈ upper, place p * place p.swap := by
      rw [hoff, Finset.prod_union hdisj, hswap, Finset.prod_mul_distrib]
    _ = _ := by
      change (∏ p ∈ all.filter (fun p => p.1 < p.2), place p * place p.swap) = _
      rw [hprod (· < ·) (fun p => place p * place p.swap), Matrix.det_vandermonde,
        Matrix.det_vandermonde, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr
      · ext j
        simp
      · intro j _
        exact hpair (i,j)

theorem det_rowCleared {d : ℕ} (x y : Fin d → F)
    (hy : ∀ i, y i ≠ 0) (hi : Function.Injective y) :
    (rowCleared x y).det = (Matrix.vandermonde x).det * (Matrix.vandermonde y).det := by
  have h := det_rowCleared_crossmul x y hy
  rw [diagonalProduct_eq_vandermonde y hy, ← mul_assoc] at h
  exact mul_right_cancel₀ (Matrix.det_vandermonde_ne_zero_iff.mpr
    (inv_injective.comp hi)) h

end Field

end A1C9.VirtualCharacter
