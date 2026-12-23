import TranslationMoment

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [AddCommGroup I]

omit [AddCommGroup I] in
theorem labelMultiplicity_sum (a : I → ℕ) :
    ∑ l, labelMultiplicity a l = Fintype.card I := by
  classical
  rw [← Finset.card_univ (α := I), Finset.card_eq_sum_card_fiberwise
    (f := usedWord a) (s := Finset.univ) (t := Finset.univ) (by simp)]
  apply Finset.sum_congr rfl
  intro l _
  unfold labelMultiplicity labelSites
  congr 1
  ext i
  simp only [Finset.mem_filter]

theorem commonSites_card {S : Type} (A B : Finset S) :
    (commonSites A B).card = (A ∩ B).card := by
  classical
  let e : ↥(commonSites A B) ≃ ↥(A ∩ B) :=
    { toFun := fun i => ⟨i.val.val, Finset.mem_inter.mpr
        ⟨i.val.property, (Finset.mem_filter.mp i.property).2⟩⟩
      invFun := fun i => ⟨⟨i.val, (Finset.mem_inter.mp i.property).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp i.property).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem labelDeficit_eq_filter (a : I → ℕ) (g : I) (l : ↥(usedLabels a)) :
    labelDeficit a g l =
      ((Finset.univ.filter fun i => usedWord a i ≠ usedWord a (i+g)).filter
        fun i => usedWord a i = l).card := by
  classical
  let A := labelSites (usedWord a) l
  let B := labelSites (fun i => usedWord a (i+g)) l
  change A.card - (commonSites A B).card = _
  rw [commonSites_card]
  have h₁ : A.filter (fun i => i ∈ B) = A ∩ B := by ext i; simp
  rw [← h₁]
  have h₂ : A.filter (fun i => i ∉ B) =
      (Finset.univ.filter fun i => usedWord a i ≠ usedWord a (i+g)).filter
        (fun i => usedWord a i = l) := by
    ext i
    simp only [Finset.mem_filter, labelSites, A, B, Finset.mem_univ, true_and]
    by_cases hi : usedWord a i = l
    · simp [hi, ne_comm]
    · simp [hi]
  have h := Finset.card_filter_add_card_filter_not (s := A) (fun i => i ∈ B)
  rw [← h₂]
  omega

theorem deficitCount_eq_filter (a : I → ℕ) (g : I) :
    deficitCount a g =
      (Finset.univ.filter fun i => usedWord a i ≠ usedWord a (i+g)).card := by
  classical
  unfold deficitCount
  simp_rw [labelDeficit_eq_filter]
  exact (Finset.card_eq_sum_card_fiberwise (t := Finset.univ) (by simp)).symm

theorem labelDeficit_double_le (a : I → ℕ) (g : I) (l : ↥(usedLabels a)) :
    2 * labelDeficit a g l ≤ deficitCount a g := by
  classical
  let A := labelSites (usedWord a) l
  let B := labelSites (fun i => usedWord a (i+g)) l
  have he : A.card = B.card := translated_labelSites_card _ _ _
  have h1 : (A \ B).card = labelDeficit a g l := by
    change (A \ B).card = A.card - (commonSites A B).card
    rw [commonSites_card, Finset.card_sdiff, Finset.inter_comm B A]
  have h2 : (B \ A).card = labelDeficit a g l := by
    change (B \ A).card = A.card - (commonSites A B).card
    rw [commonSites_card, Finset.card_sdiff, he]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  rw [deficitCount_eq_filter]
  have hsub : ((A \ B) ∪ (B \ A)) ⊆
      Finset.univ.filter (fun i => usedWord a i ≠ usedWord a (i+g)) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro h
    have hb : i ∈ A ↔ i ∈ B := by simp [A, B, labelSites, h]
    rcases Finset.mem_union.mp hi with hi | hi
    · exact (Finset.mem_sdiff.mp hi).2 (hb.mp (Finset.mem_sdiff.mp hi).1)
    · exact (Finset.mem_sdiff.mp hi).2 (hb.mpr (Finset.mem_sdiff.mp hi).1)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, h1, h2] at hc
  omega

theorem deficitCount_le_card (a : I → ℕ) (g : I) :
    deficitCount a g ≤ Fintype.card I := by
  classical
  rw [deficitCount_eq_filter]
  exact (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem labelAgreements_sum (a : I → ℕ) (g : I) :
    ∑ l, labelAgreement a g l = Fintype.card I - deficitCount a g := by
  classical
  have h (l : ↥(usedLabels a)) :
      labelAgreement a g l + labelDeficit a g l = labelMultiplicity a l := by
    have := labelAgreement_le_multiplicity a g l
    unfold labelDeficit
    omega
  have hsum : (∑ l, labelAgreement a g l) + deficitCount a g = Fintype.card I := by
    rw [deficitCount, ← Finset.sum_add_distrib]
    simp_rw [h]
    exact labelMultiplicity_sum a
  omega

end A1C9.VirtualCharacter
