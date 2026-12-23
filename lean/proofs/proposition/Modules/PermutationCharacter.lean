import WordContingency
import Mathlib.RepresentationTheory.Character
import Mathlib.Algebra.MonoidAlgebra.Module

open scoped BigOperators Classical
open MonoidAlgebra

namespace A1C9.VirtualCharacter

variable {G X Y : Type*} [Group G] [Fintype G] [Fintype X] [Fintype Y]
  [MulAction G X] [MulAction G Y]

noncomputable def fixedCount (X : Type*) [Fintype X] [MulAction G X] (g : G) : ℕ :=
  Nat.card (MulAction.fixedBy X g)

omit [Fintype G] in
theorem fixedCount_inv (g : G) : fixedCount X g⁻¹ = fixedCount X g := by
  apply Nat.card_congr
  refine (Equiv.refl X).subtypeEquiv fun x => ?_
  change g⁻¹ • x = x ↔ g • x = x
  constructor <;> intro h
  · have h' := congrArg (g • ·) h
    simpa [smul_smul] using h'.symm
  · have h' := congrArg (g⁻¹ • ·) h
    simpa [smul_smul] using h'.symm

omit [Fintype G] in
theorem fixedCount_prod (g : G) :
    fixedCount (X × Y) g = fixedCount X g * fixedCount Y g := by
  unfold fixedCount
  rw [← Nat.card_prod]
  let e : MulAction.fixedBy (X × Y) g ≃ MulAction.fixedBy X g × MulAction.fixedBy Y g :=
    ((Equiv.refl (X × Y)).subtypeEquiv (fun z => Prod.ext_iff)).trans
      (Equiv.subtypeProdEquivProd (p := fun x : X => g • x = x)
        (q := fun y : Y => g • y = y))
  exact Nat.card_congr e

omit [Fintype G] in
theorem representation_character_eq_fixedCount (g : G) :
    (Representation.ofMulAction ℂ G X).character g = (fixedCount X g : ℂ) := by
  classical
  rw [Representation.character,
    LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis X ℂ)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    MonoidAlgebra.basis_apply, Representation.ofMulAction_single]
  have h (x : X) : (MonoidAlgebra.basis X ℂ).repr
      (MonoidAlgebra.single (g • x) 1) x = if g • x = x then (1 : ℂ) else 0 := by
    simp [MonoidAlgebra.basis, Finsupp.single_apply, eq_comm]
  simp_rw [h]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, fixedCount, MulAction.fixedBy,
    Nat.card_eq_fintype_card]
  exact_mod_cast (Fintype.card_subtype (fun x : X => g • x = x)).symm

noncomputable def charPair {H : Type*} [Group H] [Fintype H] (f h : H → ℂ) : ℂ :=
  (Fintype.card H : ℂ)⁻¹ * ∑ g, f g * h g⁻¹

theorem charPair_fixedCounts :
    charPair (fun g : G => (fixedCount X g : ℂ))
      (fun g : G => (fixedCount Y g : ℂ)) =
      (Fintype.card (Quotient (MulAction.orbitRel G (X × Y))) : ℂ) := by
  classical
  have h : (∑ g : G, fixedCount (X × Y) g) =
      Fintype.card (Quotient (MulAction.orbitRel G (X × Y))) * Fintype.card G := by
    simpa only [fixedCount, Fintype.card_eq_nat_card] using
      (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := G) (X := X × Y))
  have hp : (∑ g : G, ((fixedCount X g : ℂ) * (fixedCount Y g⁻¹ : ℂ))) =
      (∑ g : G, (fixedCount (X × Y) g : ℂ)) := by
    simp_rw [fixedCount_inv, fixedCount_prod, Nat.cast_mul]
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [charPair, hp, ← Nat.cast_sum]
  rw [h, Nat.cast_mul]
  field_simp [hn]

section Content

variable {n d : ℕ}

/-- Actual Young permutation character; negative margins denote zero. -/
noncomputable def youngPermutationCharacter {n d : ℕ} (a : Fin d → ℤ) :
    Equiv.Perm (Fin n) → ℂ :=
  if ∀ i, 0 ≤ a i then fun g => (fixedCount (ContentWord n (fun i => (a i).toNat)) g : ℂ)
  else 0

theorem charPair_content_eq_card_contingency {n d : ℕ}
    (a b : Fin d → ℕ) (ha : ∑ i, a i = n) :
    charPair (fun g : Equiv.Perm (Fin n) => (fixedCount (ContentWord n a) g : ℂ))
      (fun g : Equiv.Perm (Fin n) => (fixedCount (ContentWord n b) g : ℂ)) =
      (Fintype.card (Contingency n d a b) : ℂ) := by
  rw [charPair_fixedCounts]
  exact_mod_cast Fintype.card_congr (contingencyOrbitEquiv (b := b) ha)

theorem charPair_content_eq_coefficient {B : ℕ} (a b : Fin d → ℕ)
    (ha : ∑ i, a i = n) (hBn : n ≤ B) :
    charPair (fun g : Equiv.Perm (Fin n) => (fixedCount (ContentWord n a) g : ℂ))
      (fun g : Equiv.Perm (Fin n) => (fixedCount (ContentWord n b) g : ℂ)) =
      ((geometricProduct B).coeff (bidegrees a b) : ℂ) := by
  rw [charPair_content_eq_card_contingency a b ha, coeff_geometricProduct_eq_count]
  norm_cast
  rw [← Fintype.card_subtype]
  symm
  apply Fintype.card_congr
  let bound (M : {T : Fin d × Fin d → Fin (B + 1) // tableMargins T a b})
      (p : Fin d × Fin d) : (M.val p).val ≤ n := by
    have h₁ : (M.val p).val ≤ a p.1 := by
      rw [← M.property.1 p.1]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le ((M.val (p.1,j)).val))
        (Finset.mem_univ p.2)
    have h₂ : a p.1 ≤ n := by
      rw [← ha]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ p.1)
    exact h₁.trans h₂
  exact
    { toFun := fun M => ⟨fun p => ⟨(M.val p).val,
          Nat.lt_succ_of_le (bound M p)⟩, M.property⟩
      invFun := fun M => ⟨fun p => ⟨(M.val p).val,
          Nat.lt_succ_of_le ((Nat.le_of_lt_succ (M.val p).isLt).trans hBn)⟩, M.property⟩
      left_inv := fun M => Subtype.ext (funext fun p => Fin.ext rfl)
      right_inv := fun M => Subtype.ext (funext fun p => Fin.ext rfl) }

end Content

end A1C9.VirtualCharacter
