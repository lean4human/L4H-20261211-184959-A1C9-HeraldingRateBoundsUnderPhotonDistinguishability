import AgreementBudget
import TranslationSign
import IdentityMoments

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

open A1C9

variable {I : Type} [Fintype I] [AddCommGroup I]

theorem deficitCount_pos_iff (a : I → ℕ) (g : I) :
    0 < deficitCount a g ↔ translated addTranslate g a ≠ a := by
  classical
  rw [deficitCount_eq_filter, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩ he
    exact (Finset.mem_filter.mp hi).2 (Subtype.ext ((congrFun he i).symm))
  · intro h
    unfold translated addTranslate at h
    have hn : ∃ i, a i ≠ a (i+g) := by
      by_contra! h'
      exact h (funext (fun i => (h' i).symm))
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hh => hi (congrArg Subtype.val hh)⟩⟩

theorem deficitCount_two_le (a : I → ℕ) (g : I)
    (h : translated addTranslate g a ≠ a) : 2 ≤ deficitCount a g := by
  have hp := (deficitCount_pos_iff a g).mpr h
  by_contra! hh
  have hz (l : ↥(usedLabels a)) : labelDeficit a g l = 0 := by
    have := labelDeficit_double_le a g l
    omega
  have hsum : deficitCount a g = 0 := by simp [deficitCount, hz]
  omega

/-- Form the exact pure upper from a bound on eligible odd-deficit translations
and an identity-plus-error budget against the injective endpoint. -/
theorem frozen_pure_upper_of_kernel_budget (a ds : I → ℕ) (hds : Function.Injective ds)
    (hn : 2 < Fintype.card I) (β τ : ℚ) (hβ : 0 ≤ β) (hτ : 0 ≤ τ)
    (hodd : ∀ g : I, Odd (deficitCount a g) →
      (inverseSize I)^(deficitCount a g) * (deficitCount a g : ℚ) *
        (∏ l, ((labelDeficit a g l).factorial : ℚ)) ≤
          β * (agreementCount a g : ℚ) + τ)
    (hbudget : kernel a a + β * (2 * collisionCount a : ℕ) +
        (Fintype.card I : ℚ) * τ ≤
      (1-inverseSize I)^(Fintype.card I-1) +
        (Fintype.card I-1 : ℕ) * (-inverseSize I)^(Fintype.card I-1)) :
    symmetrizedRate addTranslate a ≤ symmetrizedRate addTranslate ds := by
  classical
  let f := fun g : I => translated addTranslate g a
  let S := (Finset.univ : Finset I).filter (fun g => f g ≠ a)
  have hzero : f 0 = a := by
    funext i
    exact congrArg a (add_zero i)
  have hsub : S ⊆ (Finset.univ : Finset I).erase 0 := by
    intro g hg
    have hg' := (Finset.mem_filter.mp hg).2
    exact Finset.mem_erase.mpr ⟨fun he => hg' (he.symm ▸ hzero), Finset.mem_univ _⟩
  have hS : S.image f = (orbitWords a).erase a := by
    ext b
    simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, orbitWords, f]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨hg, g, rfl⟩
    · rintro ⟨hb, g, rfl⟩
      exact ⟨g, hb, rfl⟩
  let cost := fun g : I => β * (agreementCount a g : ℚ) + τ
  have hcost (g : I) : 0 ≤ cost g :=
    add_nonneg (mul_nonneg hβ (by positivity)) hτ
  have hk (g : I) (hg : g ∈ S) : kernel a (f g) ≤ cost g := by
    have hd : 0 < deficitCount a g := (deficitCount_pos_iff a g).mpr (Finset.mem_filter.mp hg).2
    rcases Nat.even_or_odd (deficitCount a g) with he | ho
    · exact (translatedKernel_nonpos_of_even_deficit a g hn hd he).trans (hcost g)
    · exact (translatedKernel_le_of_odd_deficit a g (by omega) ho).trans (hodd g ho)
  have hsum : (∑ b ∈ (orbitWords a).erase a, kernel a b) ≤ ∑ g ∈ S, cost g := by
    rw [← hS, ← Finset.sum_fiberwise_of_maps_to (t := S.image f)
      (fun g hg => Finset.mem_image_of_mem f hg) cost]
    apply Finset.sum_le_sum
    intro b hb
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hb
    have hg' : g ∈ S.filter (fun j => f j = f g) := Finset.mem_filter.mpr ⟨hg, rfl⟩
    exact (hk g hg).trans (Finset.single_le_sum (fun j _ => hcost j) hg')
  have hsumCost : (∑ g ∈ S, cost g) ≤ β * (2 * collisionCount a : ℕ) +
        (Fintype.card I : ℚ) * τ := by
    have hc₁ : (∑ g ∈ S, agreementCount a g) ≤ 2 * collisionCount a := by
      rw [← nonzeroShift_agreement_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro; omega)
    have hc₂ : S.card ≤ Fintype.card I := Finset.card_le_univ _
    unfold cost
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_const, nsmul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (by exact_mod_cast hc₁) hβ)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc₂) hτ)
  have ha : a ∈ orbitWords a := by
    unfold orbitWords
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hzero⟩
  have hsplit := Finset.sum_erase_add (orbitWords a) (kernel a) ha
  rw [frozen_distinct_rate ds hds, symmetrizedRate_eq_sum_orbitWords, ← hsplit]
  calc
    _ ≤ (β * (2 * collisionCount a : ℕ) + (Fintype.card I : ℚ) * τ) + kernel a a :=
      add_le_add_left (hsum.trans hsumCost) _
    _ = kernel a a + β * (2 * collisionCount a : ℕ) + (Fintype.card I : ℚ) * τ := by ring
    _ ≤ _ := hbudget

end A1C9.VirtualCharacter
