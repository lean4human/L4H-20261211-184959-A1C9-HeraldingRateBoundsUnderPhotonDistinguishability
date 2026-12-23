import RowScalar
import TranslationFibers
import A1C9WeightExpansion
import Mathlib.GroupTheory.Perm.Finite

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem card_supportedPermutations (s : Finset I) :
    Fintype.card (supportedPermutations s) = s.card.factorial := by
  classical
  have h (σ : Equiv.Perm I) :
      σ ∈ (Equiv.Perm.ofSubtype : Equiv.Perm s →* Equiv.Perm I).range ↔
        σ ∈ supportedPermutations s := by
    rw [Equiv.Perm.mem_range_ofSubtype_iff]
    change (↑σ.support : Set I) ⊆ Set.ofPred (· ∈ s) ↔ ∀ i, i ∉ s → σ i = i
    simp only [Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq, Equiv.Perm.mem_support]
    exact ⟨fun hf i hi => not_not.mp (fun hne => hi (hf i hne)),
      fun hf i hi => by_contra fun hn => hi (hf i hn)⟩
  let e : Equiv.Perm s ≃ supportedPermutations s := Equiv.ofBijective
    (fun σ => ⟨Equiv.Perm.ofSubtype σ, (h _).mp ⟨σ,rfl⟩⟩) ⟨
      fun _ _ hσ => Equiv.Perm.ofSubtype_injective (congrArg Subtype.val hσ),
      fun σ => by
        obtain ⟨ρ,hρ⟩ := (h σ.val).mpr σ.property
        exact ⟨ρ,Subtype.ext hρ⟩⟩
  rw [← Fintype.card_congr e, Fintype.card_perm, Fintype.card_coe]

theorem sum_frozen_weights_eq_idealPolynomial :
    (∑ σ : Equiv.Perm I, A1C9.permutationWeight σ) =
      photonPolynomial (Fintype.card I) (Fintype.card I) := by
  classical
  let n := Fintype.card I
  simp_rw [permutationWeight_eq_supported_sum]
  rw [Finset.sum_comm]
  have hs (s : Finset I) :
      (∑ σ : Equiv.Perm I, if σ ∈ supportedPermutations s then
          subgroupCoefficient n s.card else 0) =
        (s.card.factorial : ℚ) * subgroupCoefficient n s.card := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ : Finset (Equiv.Perm I)).filter
        fun σ => σ ∈ supportedPermutations s).card = Fintype.card (supportedPermutations s) :=
      (Fintype.card_subtype _).symm
    rw [hc, card_supportedPermutations]
  change (∑ s ∈ (Finset.univ : Finset I).powerset, ∑ σ : Equiv.Perm I,
    if σ ∈ supportedPermutations s then subgroupCoefficient n s.card else 0) = _
  simp_rw [hs]
  have hm : ∀ s ∈ (Finset.univ : Finset I).powerset, s.card ∈ Finset.range (n+1) :=
    fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s))
  rw [← Finset.sum_fiberwise_of_maps_to' hm (fun m => (m.factorial : ℚ) * subgroupCoefficient n m)]
  unfold photonPolynomial
  apply Finset.sum_congr rfl
  intro m _
  have he : ((Finset.univ : Finset I).powerset.filter fun s => s.card = m) =
      (Finset.univ : Finset I).powersetCard m := by ext s; simp [Finset.mem_powersetCard]
  rw [he, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  unfold subgroupCoefficient
  ring

omit [DecidableEq I] in
theorem idealRate_eq_photonPolynomial [AddCommGroup I] :
    A1C9.idealRate (A1C9.addTranslate : I → I → I) =
      photonPolynomial (Fintype.card I) (Fintype.card I) := by
  classical
  unfold A1C9.idealRate
  rw [A1C9.symmetrizedRate_eq_sum_orbitWords]
  have h : A1C9.orbitWords (fun _ : I => (0 : ℕ)) = {fun _ => 0} := by
    ext b
    simp only [A1C9.orbitWords, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, hb⟩ => hb.symm, fun hb => ⟨0, hb.symm⟩⟩
  rw [h, Finset.sum_singleton]
  unfold A1C9.kernel
  simp only [implies_true, ite_true]
  exact @sum_frozen_weights_eq_idealPolynomial I _ (fun a b => Classical.propDecidable (a = b))

end A1C9.VirtualCharacter
