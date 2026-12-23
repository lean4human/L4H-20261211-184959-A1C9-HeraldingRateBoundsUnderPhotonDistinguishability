import DeficitCounts

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [AddCommGroup I]

noncomputable def agreementCount (a : I → ℕ) (g : I) : ℕ :=
  ((Finset.univ : Finset I).filter (fun i => usedWord a i = usedWord a (i+g))).card

theorem agreementCount_eq_card_sub_deficit (a : I → ℕ) (g : I) :
    agreementCount a g = Fintype.card I - deficitCount a g := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
    (fun i => usedWord a i = usedWord a (i+g))
  change agreementCount a g + _ = _ at h
  rw [← deficitCount_eq_filter, Finset.card_univ] at h
  omega

noncomputable def collisionCount (a : I → ℕ) : ℕ :=
  ∑ l, (labelMultiplicity a l).choose 2

private theorem totalAgreement (a : I → ℕ) :
    ∑ g, agreementCount a g = ∑ l, (labelMultiplicity a l)^2 := by
  classical
  let f := usedWord a
  have hag (g : I) : agreementCount a g = ∑ i : I, if f i = f (i+g) then 1 else 0 := by
    unfold agreementCount
    rw [Finset.sum_boole]
    exact congrArg Finset.card (Finset.ext (fun i => by simp only [Finset.mem_filter, f]))
  simp_rw [hag]
  rw [Finset.sum_comm]
  calc
    _ = ∑ i : I, labelMultiplicity a (f i) := by
      apply Finset.sum_congr rfl
      intro i _
      calc
        _ = ∑ k : I, if f k = f i then 1 else 0 := by
          apply Fintype.sum_equiv (Equiv.addLeft i)
          intro g
          change (if f i = f (i+g) then (1 : ℕ) else 0) =
            if f (i+g) = f i then 1 else 0
          by_cases he : f i = f (i+g)
          · rw [ite_eq_left he, ite_eq_left he.symm]
          · rw [ite_eq_right he, ite_eq_right (Ne.symm he)]
        _ = _ := by
          rw [Finset.sum_boole]
          unfold labelMultiplicity labelSites f
          exact congrArg Finset.card (Finset.ext (fun j => by simp only [Finset.mem_filter]))
    _ = _ := by
      rw [← Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset I))
        (t := (Finset.univ : Finset ↥(usedLabels a))) (g := f)
        (fun _ _ => Finset.mem_univ _) (labelMultiplicity a)]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_const, nsmul_eq_mul, pow_two]
      have he : ((Finset.univ : Finset I).filter (fun j => f j = l)).card =
          labelMultiplicity a l := by
        unfold labelMultiplicity labelSites f
        exact congrArg Finset.card (Finset.ext (fun j => by simp only [Finset.mem_filter]))
      rw [he, Nat.cast_id]

theorem nonzeroShift_agreement_sum (a : I → ℕ) :
    (∑ g ∈ (Finset.univ : Finset I).erase 0, agreementCount a g) =
      2 * collisionCount a := by
  classical
  have h₀ : agreementCount a 0 = Fintype.card I := by
    simp [agreementCount]
  have he := Finset.sum_erase_add Finset.univ (agreementCount a) (Finset.mem_univ (0 : I))
  rw [h₀, totalAgreement, ← labelMultiplicity_sum a] at he
  unfold collisionCount
  rw [Finset.mul_sum]
  have h (m : ℕ) : m^2 = 2*m.choose 2 + m := by
    cases m with
    | zero => decide
    | succ m =>
      have hm := (Nat.add_one_mul_choose_eq m 1).symm
      rw [Nat.choose_one_right] at hm
      simp only [show 1+1 = (2 : ℕ) by decide] at hm
      rw [mul_comm 2, hm, pow_two]
      ring
  have hm (l : ↥(usedLabels a)) := h (labelMultiplicity a l)
  simp_rw [hm, Finset.sum_add_distrib] at he
  omega

end A1C9.VirtualCharacter
