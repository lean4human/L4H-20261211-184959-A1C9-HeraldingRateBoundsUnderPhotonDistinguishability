import FrozenOrbitCore
import FrozenLowerTransfer

open scoped Classical InnerProductSpace

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [AddCommGroup I]

/-- Transport a lower bound on the actual word operator to the rate, using
the exact orbit expectation and norm. -/
theorem le_symmetrizedRate_of_word_bound (c : ℚ) {q : ℕ} (a : I → Fin q)
    (h : ∀ x : WordHilbert I q,
      (c : ℝ) * ‖x‖ ^ 2 ≤ (⟪x, frozenCentral (wordRep q) x⟫_ℂ).re) :
    c ≤ A1C9.symmetrizedRate A1C9.addTranslate (fun i => (a i).val) := by
  classical

  have h' := h (orbitIndicator a)
  rw [orbitIndicator_quadratic, orbitIndicator_norm_sq, mul_comm (c : ℝ)] at h'

  have hc : (0 : ℝ) < (finiteOrbit a).card :=
    by exact_mod_cast Finset.card_pos.mpr ⟨a, finiteOrbit_self a⟩
  exact_mod_cast le_of_mul_le_mul_left h' hc

/-- Recover the literal Nat-valued label predicate by indexing the finite
label image. No a priori bound on the label values is used. -/
theorem le_literal_symmetrizedRate_of_word_bound (a : I → ℕ) (c : ℚ)
    (h : ∀ q (x : WordHilbert I q), (c:ℝ)*‖x‖^2 ≤ (⟪x, frozenCentral (wordRep q) x⟫_ℂ).re) :
    c ≤ A1C9.symmetrizedRate A1C9.addTranslate a := by
  classical
  let q := (Finset.univ.image a).card
  let e : (Finset.univ.image a : Finset ℕ) ≃ Fin q :=
    Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let b (i : I) : Fin q := e ⟨a i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hiff (i j : I) : (b i).val = (b j).val ↔ a i = a j := by
    rw [Fin.val_inj, e.injective.eq_iff]
    exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩
  have hk (g : I) :
      A1C9.kernel (fun i => (b i).val)
        (A1C9.translated A1C9.addTranslate g (fun i => (b i).val)) =
        A1C9.kernel a (A1C9.translated A1C9.addTranslate g a) := by
    unfold A1C9.kernel A1C9.translated
    simp_rw [hiff]
  have hs : A1C9.stabilizerSize A1C9.addTranslate (fun i => (b i).val) =
      A1C9.stabilizerSize A1C9.addTranslate a := by
    unfold A1C9.stabilizerSize A1C9.stabilizers A1C9.translated
    simp_rw [funext_iff, hiff]
  have heq : A1C9.symmetrizedRate A1C9.addTranslate (fun i => (b i).val) =
      A1C9.symmetrizedRate A1C9.addTranslate a := by
    simp only [A1C9.symmetrizedRate, A1C9.orbitSum, hk, hs]
  rw [← heq]
  exact le_symmetrizedRate_of_word_bound c b (h q)


end A1C9.VirtualCharacter
