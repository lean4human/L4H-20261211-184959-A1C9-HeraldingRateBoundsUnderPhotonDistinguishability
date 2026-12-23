import FrozenIdealScalar

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

open A1C9

variable {I : Type} [Fintype I] [AddCommGroup I]

omit [AddCommGroup I] in
private theorem kernel_of_one_match (a b : I → ℕ) (σ : Equiv.Perm I)
    (h : ∀ τ : Equiv.Perm I, (∀ i, a i = b (τ i)) ↔ τ = σ) :
    kernel a b = permutationWeight σ := by
  classical
  unfold kernel
  have hs : (fun τ : Equiv.Perm I =>
      if ∀ i, a i = b (τ i) then permutationWeight τ else 0) =
    fun τ => if τ = σ then permutationWeight τ else 0 := by
    funext τ
    by_cases he : τ = σ
    · rw [ite_eq_left ((h τ).2 he), ite_eq_left he]
    · rw [ite_eq_right (mt (h τ).1 he), ite_eq_right he]
  rw [hs]
  simp

private theorem permutationWeight_of_constant_fixedIndicator (σ : Equiv.Perm I) (v : ℚ)
    (h : ∀ i, (if i = σ i then (1 : ℚ) else 0) = v) :
    permutationWeight σ = (v - inverseSize I)^(Fintype.card I - 1) := by
  classical
  unfold permutationWeight
  simp only [h, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Finset.sum_const, nsmul_eq_mul]
  unfold inverseSize
  have hn : (Fintype.card I : ℚ) ≠ 0 := by positivity
  field_simp

/-- The distinct-label comparison endpoint is independent of the injective labels. -/
theorem frozen_distinct_rate (a : I → ℕ) (ha : Function.Injective a) :
    symmetrizedRate addTranslate a =
      (1-inverseSize I)^(Fintype.card I-1) +
        (Fintype.card I-1 : ℕ) * (-inverseSize I)^(Fintype.card I-1) := by
  classical
  let σ (g : I) : Equiv.Perm I := Equiv.addRight (-g)
  have hw (g : I) : kernel a (translated addTranslate g a) = permutationWeight (σ g) := by
    apply kernel_of_one_match
    intro τ
    constructor
    · intro h
      ext i
      have ht : τ i + g = i := (ha (h i)).symm
      change τ i = i + -g
      exact (eq_sub_of_add_eq ht).trans (sub_eq_add_neg _ _)
    · rintro rfl i
      change a i = a ((i + -g) + g)
      simp [add_assoc]
  have hs : stabilizerSize addTranslate a = 1 := by
    unfold stabilizerSize stabilizers
    have he : ((Finset.univ : Finset I).filter fun g => translated addTranslate g a = a)
        = {0} := by
      ext g
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h
        have ht : (0 : I) + g = 0 := ha (congrFun h 0)
        simpa using ht
      · rintro rfl
        funext i
        simp [translated, addTranslate]
    rw [he, Finset.card_singleton]
  have hweight (g : I) : permutationWeight (σ g) =
      if g = 0 then (1-inverseSize I)^(Fintype.card I-1)
      else (-inverseSize I)^(Fintype.card I-1) := by
    by_cases hg : g = 0
    · rw [ite_eq_left hg]
      apply permutationWeight_of_constant_fixedIndicator
      intro i
      simp [σ,hg]
    · rw [ite_eq_right hg, ← zero_sub (inverseSize I)]
      apply permutationWeight_of_constant_fixedIndicator
      intro i
      have hne : i ≠ σ g i := by
        intro h
        change i = i + -g at h
        have hh : -g = 0 := add_left_cancel (h.symm.trans (add_zero i).symm)
        exact hg (neg_eq_zero.mp hh)
      rw [ite_eq_right hne]
  unfold symmetrizedRate orbitSum
  rw [hs, Nat.cast_one, div_one]
  simp_rw [hw,hweight]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0)]
  rw [ite_eq_left rfl, add_comm]
  congr 1
  calc
    _ = ∑ _g ∈ (Finset.univ : Finset I).erase 0, (-inverseSize I)^(Fintype.card I-1) := by
      apply Finset.sum_congr rfl
      intro g hg
      rw [ite_eq_right (Finset.ne_of_mem_erase hg)]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]

end A1C9.VirtualCharacter
