import MatchingFibers

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type}

/-- Count bijections between equally large subsets that fix a specified
subcollection of their common elements. -/
theorem card_matchingFixing (A B : Finset I) (hcard : A.card = B.card)
    (T : Finset A) (hT : ∀ t ∈ T, t.val ∈ B) :
    Fintype.card {e : A ≃ B // ∀ t ∈ T, (e t).val = t.val} =
      (A.card - T.card).factorial := by
  classical
  let em : T ↪ B :=
    ⟨fun t => ⟨t.val.val, hT t.val t.property⟩,
      fun x y h => Subtype.ext (Subtype.ext (congrArg (fun z : B => z.val) h))⟩
  let U := Finset.univ.map em
  have hu : U.card = T.card := by simp [U]
  let P (x : A) : Prop := x ∈ T
  let Q (x : B) : Prop := x ∈ U
  let dt : {x : A // P x} ≃ {y : B // Q y} := Equiv.ofBijective
    (fun x => ⟨em x, Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun _ _ h => em.injective (congrArg Subtype.val h), fun y => by
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp y.property
      exact ⟨x, Subtype.ext hx⟩⟩
  have hA : Fintype.card {x : A // ¬ P x} = A.card - T.card := by
    change Fintype.card {x : A // x ∉ T} = _
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe]
  have hB : Fintype.card {y : B // ¬ Q y} = A.card - T.card := by
    change Fintype.card {y : B // y ∉ U} = _
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe, ← hcard, hu]
  let dc : {x : A // ¬ P x} ≃ {y : B // ¬ Q y} :=
    Fintype.equivOfCardEq (hA.trans hB.symm)
  let e₀ : A ≃ B := (Equiv.sumCompl P).symm.trans ((dt.sumCongr dc).trans (Equiv.sumCompl Q))
  have h₀ (t : A) (ht : t ∈ T) : (e₀ t).val = t.val := by
    have hp : P t := ht
    simp only [e₀, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hp,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
    rfl
  let E : {e : A ≃ B // ∀ t ∈ T, (e t).val = t.val} ≃
      {s : Equiv.Perm A // ∀ t, ¬ (t ∉ T) → s t = t} :=
    ((Equiv.refl A).equivCongr e₀.symm).subtypeEquiv (fun e => by
      constructor
      · intro h x hx
        apply e₀.injective
        change e₀ (e₀.symm (e x)) = e₀ x
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext ((h x (not_not.mp hx)).trans (h₀ x (not_not.mp hx)).symm)
      · intro h x hx
        have he := congrArg e₀ (h x (not_not_intro hx))
        change e₀ (e₀.symm (e x)) = e₀ x at he
        rw [Equiv.apply_symm_apply] at he
        exact (congrArg Subtype.val he).trans (h₀ x hx))
  exact (Fintype.card_congr (E.trans (Equiv.Perm.subtypeEquivSubtypePerm
    (fun x : A => x ∉ T)).symm)).trans ((Fintype.card_perm).trans (by rw [hA]))

end A1C9.VirtualCharacter
