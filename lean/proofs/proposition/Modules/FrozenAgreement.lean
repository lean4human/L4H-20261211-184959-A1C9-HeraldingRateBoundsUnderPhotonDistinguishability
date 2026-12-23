import FiberFactor

open scoped BigOperators Classical Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

variable {I L : Type} [Fintype I]

noncomputable def labelSites (a : I → L) (l : L) : Finset I :=
  Finset.univ.filter (fun i => a i = l)

private noncomputable def sitesEquiv (a : I → L) (l : L) :
    ↥(labelSites a l) ≃ {i // a i = l} where
  toFun i := ⟨i.val, (Finset.mem_filter.mp i.property).2⟩
  invFun i := ⟨i.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem fiberPolynomial_eq_agreement (a b : I → L) (l : L)
    (h : (labelSites a l).card = (labelSites b l).card) :
    fiberPolynomial a b l =
      agreementPolynomial (labelSites a l).card
        (commonSites (labelSites a l) (labelSites b l)).card := by
  classical
  rw [← fiber_sum_eq_agreementPolynomial _ _ h]
  unfold fiberPolynomial
  apply Fintype.sum_equiv ((sitesEquiv a l).symm.equivCongr (sitesEquiv b l).symm)
  intro e
  apply Fintype.prod_equiv (sitesEquiv a l).symm
  intro i
  rfl

noncomputable def usedLabels (a : I → ℕ) : Finset ℕ := Finset.univ.image a

noncomputable def usedWord (a : I → ℕ) (i : I) : ↥(usedLabels a) :=
  ⟨a i, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩

variable [AddCommGroup I]

theorem translated_labelSites_card (a : I → L) (g : I) (l : L) :
    (labelSites a l).card = (labelSites (fun i => a (i+g)) l).card := by
  let e : {i // a i = l} ≃ {i // a (i+g) = l} :=
    (Equiv.addRight g).symm.subtypeEquiv (fun i => by
      change a i = l ↔ a ((Equiv.addRight g) ((Equiv.addRight g).symm i)) = l
      rw [Equiv.apply_symm_apply])
  simpa only [Fintype.card_coe] using
    (Fintype.card_congr ((sitesEquiv a l).trans
      (e.trans (sitesEquiv (fun i => a (i+g)) l).symm)))

private theorem matchingPolynomial_usedWord (a : I → ℕ) (g : I) :
    matchingPolynomial a (fun i => a (i+g)) =
      matchingPolynomial (usedWord a) (fun i => usedWord a (i+g)) := by
  classical
  unfold matchingPolynomial
  apply Finset.sum_congr rfl
  intro s _
  have h : (∀ i, a i = a (s i+g)) ↔ (∀ i, usedWord a i = usedWord a (s i+g)) :=
    ⟨fun h i => Subtype.ext (h i), fun h i => congrArg Subtype.val (h i)⟩
  by_cases hs : ∀ i, a i = a (s i+g)
  · rw [ite_eq_left hs, ite_eq_left (h.mp hs)]
  · rw [ite_eq_right hs, ite_eq_right (fun ht => hs (h.mpr ht))]

noncomputable def labelMultiplicity (a : I → ℕ) (l : ↥(usedLabels a)) : ℕ :=
  (labelSites (usedWord a) l).card

noncomputable def labelAgreement (a : I → ℕ) (g : I) (l : ↥(usedLabels a)) : ℕ :=
  (commonSites (labelSites (usedWord a) l)
    (labelSites (fun i => usedWord a (i+g)) l)).card

theorem frozen_translated_kernel_eq_agreement (a : I → ℕ) (g : I) :
    A1C9.kernel a (A1C9.translated A1C9.addTranslate g a) =
      -(A1C9.inverseSize I) *
        (∏ l : ↥(usedLabels a), agreementPolynomial (labelMultiplicity a l)
          (labelAgreement a g l)).derivative.eval (A1C9.inverseSize I) := by
  rw [frozen_translated_kernel_eq_euler, matchingPolynomial_usedWord,
    matchingPolynomial_eq_fiberProduct]
  congr 3
  apply Finset.prod_congr rfl
  intro l _
  exact fiberPolynomial_eq_agreement _ _ l (translated_labelSites_card _ _ _)

end A1C9.VirtualCharacter
