import VirtualSubgroupScalar

open scoped BigOperators Classical
open Matrix Polynomial

namespace A1C9.VirtualCharacter

/-- For decreasing row nodes the straight falling determinant is positive.
Reversing both rows and columns exchanges it with a Vandermonde on
increasing nodes, with no determinant sign change. -/
theorem straight_falling_det_pos {d : ℕ} (a : RowIndex d → ℕ) (ha : StrictAnti a) :
    0 < (firstColumnReplacement a 0).det := by
  let r : Equiv.Perm (RowIndex d) := Fin.revPerm
  let b (i : RowIndex d) : ℚ := a (r i)
  have hb : StrictMono b := by
    intro i j hij
    have h := ha (Fin.rev_lt_rev.mpr hij)
    change (a (r i) : ℚ) < (a (r j) : ℚ)
    exact_mod_cast h
  have he : (firstColumnReplacement a 0).submatrix r r =
      Matrix.of (fun i j => (descPochhammer ℚ j.val).eval (b i)) := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, descPochhammer_eval_eq_descFactorial]
    have hk (k : RowIndex d) :
        firstColumnReplacement a 0 (r i) k = ((a (r i)).descFactorial k.rev.val : ℚ) := by
      refine Fin.cases ?_ (fun j => ?_) k
      · simp [firstColumnReplacement]
      · simp [firstColumnReplacement, Fin.val_rev]
    simpa only [r, b, Fin.revPerm_apply, Fin.rev_rev] using hk j.rev
  rw [← Matrix.det_submatrix_equiv_self r (firstColumnReplacement a 0), he,
    ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde b
      (fun j => descPochhammer ℚ j.val) (fun j => descPochhammer_natDegree _ _)
      (fun j => monic_descPochhammer _ _), Matrix.det_vandermonde]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
    sub_pos.mpr (hb (Finset.mem_Ioi.mp hj))

theorem determinantCharacter_degree_pos {n d : ℕ} (rows : RowIndex d → ℕ)
    (hn : ∑ i, rows i = n) (hrows : Antitone rows) :
    0 < (determinantCharacter n rows 1).re := by
  have hnode : StrictAnti (rowNode rows) := by
    intro i j hij
    have h₁ := hrows hij.le
    have hi : i.val < j.val := hij
    have hj := j.isLt
    simp only [rowNode]
    omega
  have hdet : 0 < (shiftedMatrix rows 0).det := by
    have h := straight_falling_det_pos (rowNode rows) hnode
    rw [← shifted_det_mul_factorials] at h
    have hp : (0 : ℚ) < ∏ i, ((rowNode rows i).factorial : ℚ) := by positivity
    exact pos_of_mul_pos_right h hp.le
  rw [determinantCharacter_one rows hn]
  have hcoeff := prefix_det_coeff_eq_shifted_det rows 0 (Nat.zero_le _)
  rw [Nat.sub_zero, hn] at hcoeff
  rw [hcoeff]
  have hp : (0 : ℚ) < (n.factorial : ℚ) * (shiftedMatrix rows 0).det :=
    mul_pos (by positivity) hdet
  have hcomplex : (n.factorial : ℂ) * ((shiftedMatrix rows 0).det : ℂ) =
      (((n.factorial : ℚ) * (shiftedMatrix rows 0).det : ℚ) : ℂ) := by
    simp
  rw [hcomplex]
  rw [Complex.ratCast_re]
  exact_mod_cast hp

/-- Exact central scalar whenever the represented irreducible has the
determinant character. The character-identification step is independent. -/
theorem frozenCentral_eq_fallingDetScalar_of_character {n d : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [Representation.IsIrreducible ρ]
    (rows : RowIndex d → ℕ) (hn : ∑ i, rows i = n)
    (hdegree : 0 < Module.finrank ℂ V)
    (hchar : ρ.character = determinantCharacter n rows) :
    frozenCentral ρ = ((fallingDetScalar rows : ℂ) • (1 : Module.End ℂ V)) := by
  have hdim : determinantCharacter n rows 1 = (Module.finrank ℂ V : ℂ) := by
    rw [← hchar, Representation.char_one]
  rw [frozenCentral_irreducible_eq_normalizedTrace ρ hdegree, hchar, ← hdim,
    normalized_determinantCharacter_eq_fallingDetScalar rows hn]

end A1C9.VirtualCharacter
