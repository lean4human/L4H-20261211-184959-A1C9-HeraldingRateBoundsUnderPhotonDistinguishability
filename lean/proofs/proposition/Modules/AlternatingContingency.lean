import CauchyFiniteReduction

open scoped BigOperators

namespace A1C9.VirtualCharacter

def staircase {d : ℕ} (i : Fin d) : ℕ := i.val

private theorem rowColExponent_add {d : ℕ} (a b : Fin d → ℕ) :
    rowExponent a + colExponent b = bidegrees a b := by
  ext w
  cases w <;> simp [rowExponent, colExponent, Finsupp.add_apply]

private theorem product_row_powers {d : ℕ} (a : Fin d → ℕ) :
    (∏ i, rowVars d i ^ a i) = MvPolynomial.monomial (rowExponent a) 1 := by
  classical
  rw [show (∏ i, rowVars d i ^ a i) =
      ∏ w : Variables d, MvPolynomial.X (R := ℤ) w ^ (rowExponent a) w by
    rw [Fintype.prod_sum_type]
    simp [rowVars, rowExponent]]
  rw [MvPolynomial.prod_X_pow]
  have he : Finsupp.indicator (Finset.univ : Finset (Variables d))
      (fun w _ => rowExponent a w) = rowExponent a := by
    ext w
    exact Finsupp.indicator_of_mem (Finset.mem_univ w) _
  rw [he]

private theorem product_col_powers {d : ℕ} (b : Fin d → ℕ) :
    (∏ j, colVars d j ^ b j) = MvPolynomial.monomial (colExponent b) 1 := by
  classical
  rw [show (∏ j, colVars d j ^ b j) =
      ∏ w : Variables d, MvPolynomial.X (R := ℤ) w ^ (colExponent b) w by
    rw [Fintype.prod_sum_type]
    simp [colVars, colExponent]]
  rw [MvPolynomial.prod_X_pow]
  have he : Finsupp.indicator (Finset.univ : Finset (Variables d))
      (fun w _ => colExponent b w) = colExponent b := by
    ext w
    exact Finsupp.indicator_of_mem (Finset.mem_univ w) _
  rw [he]

noncomputable def cellDegrees {d B : ℕ} (counts : Fin d × Fin d → Fin (B + 1)) : Variables d →₀ ℕ :=
  ∑ p, cellExponent p.1 p.2 (counts p).val

def tableMargins {d B : ℕ} (counts : Fin d × Fin d → Fin (B + 1))
    (a b : Fin d → ℕ) : Prop :=
  (∀ i, (∑ j, (counts (i,j)).val) = a i) ∧
    (∀ j, (∑ i, (counts (i,j)).val) = b j)

instance {d B : ℕ} (counts : Fin d × Fin d → Fin (B + 1)) (a b : Fin d → ℕ) :
    Decidable (tableMargins counts a b) := by
  unfold tableMargins
  infer_instance

theorem cellDegrees_eq_iff_margins {d B : ℕ}
    (counts : Fin d × Fin d → Fin (B + 1)) (a b : Fin d → ℕ) :
    cellDegrees counts = bidegrees a b ↔ tableMargins counts a b := by
  classical
  have hl (i : Fin d) : cellDegrees counts (.inl i) = ∑ j, (counts (i,j)).val := by
    simp only [cellDegrees, Finsupp.finsetSum_apply, Fintype.sum_prod_type,
      cellExponent, Finsupp.add_apply, Finsupp.single_apply, Sum.inl.injEq,
      Sum.inr_ne_inl, ite_false, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hr (j : Fin d) : cellDegrees counts (.inr j) = ∑ i, (counts (i,j)).val := by
    simp only [cellDegrees, Finsupp.finsetSum_apply, Fintype.sum_prod_type,
      cellExponent, Finsupp.add_apply, Finsupp.single_apply, Sum.inr.injEq,
      Sum.inl_ne_inr, ite_false, zero_add, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  constructor
  · intro h
    exact ⟨fun i => (hl i).symm.trans (by rw [h, bidegrees_inl]),
      fun j => (hr j).symm.trans (by rw [h, bidegrees_inr])⟩
  · rintro ⟨ha, hb⟩
    ext p
    cases p with
    | inl i => rw [hl, ha, bidegrees_inl]
    | inr j => rw [hr, hb, bidegrees_inr]

/-- Exact count of all bounded nonnegative tables with the requested margins. -/
theorem coeff_geometricProduct_eq_count {d B : ℕ} (a b : Fin d → ℕ) :
    (geometricProduct B).coeff (bidegrees a b) =
      (((Finset.univ : Finset (Fin d × Fin d → Fin (B + 1))).filter
        (fun M => tableMargins M a b)).card : ℤ) := by
  classical
  unfold geometricProduct
  rw [← Fintype.prod_prod_type' (geometricMatrix (d := d) B)]
  simp only [geometricMatrix, Finset.prod_univ_sum, Fintype.piFinset_univ,
    ← MvPolynomial.monomial_sum_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  change (∑ M : Fin d × Fin d → Fin (B + 1),
    if cellDegrees M = bidegrees a b then (1 : ℤ) else 0) = _
  simp_rw [cellDegrees_eq_iff_margins]
  rw [← Finset.sum_filter]
  simp

/-- Algebraic expansion of the alternants before taking the contingency coefficient.
The permutations use increasing degree order on both factors. -/
theorem doubleVandermonde_expansion {d : ℕ} :
    doubleVandermonde d =
      ∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
        MvPolynomial.monomial
          (bidegrees (fun i => staircase (σ i)) (fun j => staircase (τ j)))
          ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) := by
  classical
  unfold doubleVandermonde
  rw [← Matrix.det_transpose (Matrix.vandermonde (rowVars d)),
    ← Matrix.det_transpose (Matrix.vandermonde (colVars d)),
    Matrix.det_apply', Matrix.det_apply', Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply]
  rw [product_row_powers (fun i => (σ i).val),
    product_col_powers (fun j => (τ j).val)]
  calc
    _ = MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) *
        (MvPolynomial.monomial (rowExponent (staircase ∘ σ)) 1 *
          MvPolynomial.monomial (colExponent (staircase ∘ τ)) 1) := by
      rw [map_mul]
      ac_rfl
    _ = _ := by
      rw [MvPolynomial.monomial_mul_monomial, one_mul, rowColExponent_add,
        MvPolynomial.C_mul_monomial, mul_one]
      rfl

/-- The sign-weighted contingency coefficient sum is delta on strict lists.
Negative margins correspond to the branches excluded by the coefficient shift. -/
theorem alternatingContingency_delta {d B : ℕ} (a b : Fin d → ℕ)
    (ha : ∀ i, a i ≤ B) (hb : ∀ j, b j ≤ B) (hA : StrictAnti a) (hB : StrictAnti b) :
    (∑ σ : Equiv.Perm (Fin d), ∑ τ : Equiv.Perm (Fin d),
      if bidegrees (fun i => staircase (σ i)) (fun j => staircase (τ j)) ≤ bidegrees a b then
        (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
          (geometricProduct B).coeff
            (bidegrees a b - bidegrees (fun i => staircase (σ i)) (fun j => staircase (τ j)))
      else 0) = if a = b then 1 else 0 := by
  classical
  have h := finiteAlternantOrthogonality a b ha hb hA hB
  rw [doubleVandermonde_expansion] at h
  simp only [Finset.sum_mul, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial_mul'] at h
  exact h

end A1C9.VirtualCharacter
