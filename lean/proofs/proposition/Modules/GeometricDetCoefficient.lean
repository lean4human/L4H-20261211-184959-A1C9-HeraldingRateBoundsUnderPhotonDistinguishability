import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic

open scoped BigOperators
open Matrix

namespace A1C9.VirtualCharacter

abbrev Variables (d : ℕ) := Fin d ⊕ Fin d
abbrev BiPolynomial (d : ℕ) := MvPolynomial (Variables d) ℤ

noncomputable def bidegrees {d : ℕ} (a b : Fin d → ℕ) : Variables d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim a b)

noncomputable def rowExponent {d : ℕ} (a : Fin d → ℕ) : Variables d →₀ ℕ :=
  bidegrees a (fun _ => 0)

noncomputable def colExponent {d : ℕ} (b : Fin d → ℕ) : Variables d →₀ ℕ :=
  bidegrees (fun _ => 0) b

noncomputable def cellExponent {d : ℕ} (i j : Fin d) (k : ℕ) : Variables d →₀ ℕ :=
  Finsupp.single (.inl i) k + Finsupp.single (.inr j) k

noncomputable def geometricMatrix {d : ℕ} (B : ℕ) : Matrix (Fin d) (Fin d) (BiPolynomial d) :=
  fun i j => ∑ k : Fin (B + 1), MvPolynomial.monomial (cellExponent i j k.val) 1

@[simp] theorem bidegrees_inl {d : ℕ} (a b : Fin d → ℕ) (i : Fin d) :
    bidegrees a b (.inl i) = a i := rfl

@[simp] theorem bidegrees_inr {d : ℕ} (a b : Fin d → ℕ) (i : Fin d) :
    bidegrees a b (.inr i) = b i := rfl

private theorem monomial_prod_one {ι ν : Type*} [Fintype ι] (e : ι → ν →₀ ℕ) :
    (∏ i, MvPolynomial.monomial (e i) (1 : ℤ)) =
      MvPolynomial.monomial (∑ i, e i) 1 := by
  exact (MvPolynomial.monomial_sum_one Finset.univ e).symm

private theorem matchedGeometricProduct {d B : ℕ} (σ : Equiv.Perm (Fin d))
    (a b : Fin d → ℕ) (hb : ∀ j, b j ≤ B) :
    (∏ j, geometricMatrix B (σ j) j).coeff (bidegrees a b) =
      if ∀ j, a (σ j) = b j then 1 else 0 := by
  classical
  simp only [geometricMatrix, Finset.prod_univ_sum, Fintype.piFinset_univ,
    monomial_prod_one, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  let f (k : Fin d → Fin (B + 1)) := ∑ j, cellExponent (σ j) j (k j).val
  let target : Fin d → Fin (B + 1) := fun j => ⟨b j, Nat.lt_succ_of_le (hb j)⟩
  have hright (k : Fin d → Fin (B + 1)) (j : Fin d) : f k (.inr j) = (k j).val := by
    change (∑ i, cellExponent (σ i) i (k i).val) (.inr j) = _
    simp [cellExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  have hleft (k : Fin d → Fin (B + 1)) (j : Fin d) : f k (.inl (σ j)) = (k j).val := by
    change (∑ i, cellExponent (σ i) i (k i).val) (.inl (σ j)) = _
    simp [cellExponent, Finsupp.finsetSum_apply, Finsupp.single_apply, σ.injective.eq_iff]
  have hmatch (k : Fin d → Fin (B + 1)) :
      f k = bidegrees a b ↔ (∀ j, a (σ j) = b j) ∧ k = target := by
    constructor
    · intro h
      have hR (j : Fin d) : (k j).val = b j := by
        rw [← hright k j, h, bidegrees_inr]
      have hL (j : Fin d) : (k j).val = a (σ j) := by
        rw [← hleft k j, h, bidegrees_inl]
      exact ⟨fun j => (hL j).symm.trans (hR j), funext fun j => Fin.ext (hR j)⟩
    · rintro ⟨h, rfl⟩
      ext w
      cases w with
      | inl i =>
        obtain ⟨j, rfl⟩ := σ.surjective i
        simp only [hleft, bidegrees_inl, h, target]
      | inr j =>
        simp only [hright, bidegrees_inr, target]
  change (∑ k : Fin d → Fin (B + 1), if f k = bidegrees a b then (1 : ℤ) else 0) = _
  simp_rw [hmatch]
  by_cases h : ∀ j, a (σ j) = b j <;> simp [h, target]

/-- Coefficient of the finite geometric determinant at two strict index lists.
The proof uses no rational determinant identity. -/
theorem coeff_geometricDet_strict {d B : ℕ} (a b : Fin d → ℕ)
    (hb : ∀ j, b j ≤ B)
    (hA : StrictAnti a) (hB : StrictAnti b) :
    (geometricMatrix (d := d) B).det.coeff (bidegrees a b) =
      if a = b then 1 else 0 := by
  classical
  rw [Matrix.det_apply']
  simp only [MvPolynomial.coeff_sum]
  have hterm (σ : Equiv.Perm (Fin d)) :
      (∀ j, a (σ j) = b j) ↔ a = b ∧ σ = 1 := by
    constructor
    · intro h
      have hσ : StrictMono σ := by
        intro i j hij
        apply hA.lt_iff_gt.mp
        rw [h i, h j]
        exact hB hij
      have he : σ = 1 := by
        apply Equiv.ext
        intro i
        exact hσ.apply_eq
      subst σ
      exact ⟨funext fun j => h j, rfl⟩
    · rintro ⟨rfl, rfl⟩ j
      rfl
  have hsum : ∀ σ : Equiv.Perm (Fin d),
        (MvPolynomial.C (Equiv.Perm.sign σ : ℤ) * ∏ j, geometricMatrix B (σ j) j).coeff (bidegrees a b) =
        if a = b ∧ σ = 1 then (Equiv.Perm.sign σ : ℤ) else 0 := by
    intro σ
    rw [MvPolynomial.coeff_C_mul, matchedGeometricProduct σ a b hb]
    by_cases h : a = b ∧ σ = 1
    · simp [h]
    · simp [show ¬ ∀ j, a (σ j) = b j from fun hm => h ((hterm σ).mp hm), h]
  calc
    _ = ∑ σ : Equiv.Perm (Fin d),
        if a = b ∧ σ = 1 then (Equiv.Perm.sign σ : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro σ _
      have he : (↑(↑(Equiv.Perm.sign σ) : ℤ) : BiPolynomial d) =
          MvPolynomial.C (Equiv.Perm.sign σ : ℤ) :=
        (map_intCast (MvPolynomial.C : ℤ →+* BiPolynomial d) _).symm
      rw [he]
      exact hsum σ
    _ = _ := by
      by_cases h : a = b <;> simp [h]

end A1C9.VirtualCharacter
