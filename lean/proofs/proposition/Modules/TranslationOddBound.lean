import DeficitCounts

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [AddCommGroup I]

theorem labelMoments_size (a : I → ℕ) (g : I) (l : ↥(usedLabels a)) :
    labelDeficit a g l + labelAgreement a g l ≤ Fintype.card I := by
  have h₁ := labelAgreement_le_multiplicity a g l
  have h₂ : labelMultiplicity a l ≤ Fintype.card I := by
    exact (Finset.card_le_univ (labelSites (usedWord a) l))
  unfold labelDeficit
  omega

theorem translatedKernel_le_of_odd_deficit (a : I → ℕ) (g : I)
    (hn : 0 < Fintype.card I) (hodd : Odd (deficitCount a g)) :
    A1C9.kernel a (A1C9.translated A1C9.addTranslate g a) ≤
      (A1C9.inverseSize I)^(deficitCount a g) * (deficitCount a g : ℚ) *
        ∏ l, ((labelDeficit a g l).factorial : ℚ) := by
  classical
  have hd : 0 < deficitCount a g := by
    obtain ⟨k, hk⟩ := hodd
    omega
  rw [frozen_translated_kernel_eq_moments a g hd, hodd.neg_pow]
  let q := A1C9.inverseSize I
  let d := deficitCount a g
  let j := labelDeficit a g
  let c := labelAgreement a g
  let A (l : ↥(usedLabels a)) := factorialMoment q (j l) (c l)
  have hq : 0 ≤ q := by dsimp [q, A1C9.inverseSize]; positivity
  have hA (l : ↥(usedLabels a)) : 0 ≤ A l :=
    factorialMoment_nonneg _ _ _ hn (labelMoments_size a g l)
  have hprod : (∏ l, A l) ≤ ∏ l, ((j l).factorial : ℚ) := by
    apply Finset.prod_le_prod₀ (fun l _ => hA l)
    intro l _
    exact factorialMoment_le_factorial _ _ _ hn (labelMoments_size a g l)
  let B (l : ↥(usedLabels a)) := q * (c l : ℚ) *
    factorialMoment q (j l+1) (c l-1) *
      ∏ w ∈ (Finset.univ : Finset ↥(usedLabels a)).erase l, A w
  have hB (l : ↥(usedLabels a)) : 0 ≤ B l := by
    by_cases hc : c l = 0
    · simp [B, hc]
    have hb : 0 ≤ factorialMoment q (j l+1) (c l-1) :=
      factorialMoment_nonneg _ _ _ hn (by
        have hh : j l + c l ≤ Fintype.card I := labelMoments_size a g l
        omega)
    exact mul_nonneg (mul_nonneg (mul_nonneg hq (by positivity)) hb)
      (Finset.prod_nonneg (fun w _ => hA w))
  have hs : 0 ≤ ∑ l, B l := Finset.sum_nonneg (fun l _ => hB l)
  change -(q^d) * (-(d : ℚ) * (∏ l, A l) + ∑ l, B l) ≤ _
  calc
    _ = q^d * ((d : ℚ) * (∏ l, A l) - ∑ l, B l) := by ring
    _ ≤ q^d * ((d : ℚ) * ∏ l, ((j l).factorial : ℚ)) :=
      mul_le_mul_of_nonneg_left
        ((sub_le_self _ hs).trans (mul_le_mul_of_nonneg_left hprod (by positivity)))
        (pow_nonneg hq _)
    _ = _ := by rw [mul_assoc]

end A1C9.VirtualCharacter
