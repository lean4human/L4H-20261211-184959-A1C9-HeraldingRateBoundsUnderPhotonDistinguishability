import ForcedMatching

open scoped BigOperators Classical Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

/-- The sites in the source fiber which also belong to the destination fiber. -/
noncomputable def commonSites {I : Type} (A B : Finset I) : Finset A :=
  Finset.univ.filter (fun i : A => i.val ∈ B)

/-- The single-class polynomial for multiplicity `m` and agreement count `c`. -/
noncomputable def agreementPolynomial (m c : ℕ) : ℚ[X] :=
  ∑ k ∈ Finset.range (c + 1),
    (c.choose k : ℕ) • (C ((m - k).factorial : ℚ) * (-X) ^ (m - k))

theorem fiber_sum_eq_agreementPolynomial {I : Type} (A B : Finset I)
    (hcard : A.card = B.card) :
    (∑ e : A ≃ B,
      ∏ i : A, (C (if i.val = (e i).val then (1 : ℚ) else 0) - X)) =
    agreementPolynomial A.card (commonSites A B).card := by
  classical
  let F (e : A ≃ B) (i : A) : ℚ[X] := C (if i.val = (e i).val then 1 else 0)
  let G (T : Finset A) : ℚ[X] := (-X) ^ (A.card - T.card)
  have hexpand (e : A ≃ B) :
      (∏ i : A, (F e i - X)) =
        ∑ T ∈ (Finset.univ : Finset A).powerset,
          (if ∀ i ∈ T, (e i).val = i.val then 1 else 0) * G T := by
    simp only [sub_eq_add_neg]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T _
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ T),
      Finset.card_univ, Fintype.card_coe]
    congr 1
    by_cases h : ∀ i ∈ T, (e i).val = i.val
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one (fun i hi => by simp [F, (h i hi).symm])
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨i, hi, hne⟩ := h
      exact Finset.prod_eq_zero hi (by simp [F, Ne.symm hne])
  have hcount (T : Finset A) (hT : T ⊆ commonSites A B) :
      (∑ e : A ≃ B, if ∀ i ∈ T, (e i).val = i.val then (1 : ℚ[X]) else 0) =
        C ((A.card - T.card).factorial : ℚ) := by
    have ht (i : A) (hi : i ∈ T) : i.val ∈ B :=
      (Finset.mem_filter.mp (hT hi)).2
    rw [← Finset.sum_filter,
      Finset.sum_subtype _ (fun e : A ≃ B => Finset.mem_filter_univ e),
      Finset.sum_const, Finset.card_univ, card_matchingFixing A B hcard T ht]
    simp
  change (∑ e : A ≃ B, ∏ i : A, (F e i - X)) = _
  simp only [hexpand]
  rw [Finset.sum_comm]
  calc
    _ = ∑ T ∈ (Finset.univ : Finset A).powerset,
      if T ⊆ commonSites A B then C ((A.card - T.card).factorial : ℚ) * G T else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      rw [← Finset.sum_mul]
      by_cases ht : T ⊆ commonSites A B
      · rw [ite_eq_left ht, hcount T ht]
      · rw [ite_eq_right ht]
        have hf (e : A ≃ B) : ¬ ∀ i ∈ T, (e i).val = i.val := by
          intro h
          apply ht
          intro i hi
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i hi ▸ (e i).property⟩
        simp only [ite_eq_right (hf _), Finset.sum_const_zero, zero_mul]
    _ = ∑ T ∈ (commonSites A B).powerset, C ((A.card - T.card).factorial : ℚ) * G T := by
      rw [← Finset.sum_filter]
      congr 1
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    _ = agreementPolynomial A.card (commonSites A B).card := by
      unfold G agreementPolynomial
      exact Finset.sum_powerset_apply_card
        (fun k => C ((A.card - k).factorial : ℚ) * (-X) ^ (A.card - k))

end A1C9.VirtualCharacter
