import TranslationFibers

open scoped Classical
namespace A1C9

variable {I : Type} [Fintype I] [AddCommGroup I]

theorem heraldingRate_eq (a : I → ℕ) :
    heraldingRate addTranslate a =
      (stabilizerSize addTranslate a : ℚ) * symmetrizedRate addTranslate a /
        (Fintype.card I : ℚ) := by
  have hs : (stabilizerSize addTranslate a : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (stabilizerSize_pos a))
  unfold heraldingRate symmetrizedRate
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hs]

theorem pointwise_lower (a : I → ℕ)
    (hI : 0 ≤ idealRate (addTranslate : I → I → I))
    (hp : idealRate (addTranslate : I → I → I) ≤ symmetrizedRate addTranslate a) :
    inverseSize I * idealRate (addTranslate : I → I → I) ≤ heraldingRate addTranslate a := by
  have hn : (0 : ℚ) < Fintype.card I := by
    exact_mod_cast (Fintype.card_pos (α := I))
  have hs : (1 : ℚ) ≤ stabilizerSize addTranslate a := by
    have hs' : 1 ≤ stabilizerSize addTranslate a := stabilizerSize_pos a
    exact_mod_cast hs'
  rw [heraldingRate_eq, inverseSize, one_div_mul_eq_div]
  apply (div_le_div_iff_of_pos_right hn).mpr
  calc
    idealRate (addTranslate : I → I → I) = 1 * idealRate (addTranslate : I → I → I) := by simp
    _ ≤ (stabilizerSize addTranslate a : ℚ) * idealRate (addTranslate : I → I → I) :=
      mul_le_mul_of_nonneg_right hs hI
    _ ≤ (stabilizerSize addTranslate a : ℚ) * symmetrizedRate addTranslate a :=
      mul_le_mul_of_nonneg_left hp (by positivity)

theorem pointwise_upper (a : I → ℕ) (D : ℚ)
    (hD : 0 ≤ D) (hp : symmetrizedRate addTranslate a ≤ D)
    (k : ℕ) (hk : errorCount a = k) :
    heraldingRate addTranslate a ≤
      (Nat.gcd k (Fintype.card I) : ℚ) * inverseSize I * D := by
  have hn : (0 : ℚ) < Fintype.card I := by
    exact_mod_cast (Fintype.card_pos (α := I))
  have hg : 0 < Nat.gcd k (Fintype.card I) :=
    Nat.gcd_pos_of_pos_right _ Fintype.card_pos
  have hs : stabilizerSize addTranslate a ≤ Nat.gcd k (Fintype.card I) := by
    apply Nat.le_of_dvd hg
    rw [← hk]
    exact stabilizerSize_dvd_gcd a
  have hsq : (stabilizerSize addTranslate a : ℚ) ≤ (Nat.gcd k (Fintype.card I) : ℚ) := by
    exact_mod_cast hs
  have hnum : (stabilizerSize addTranslate a : ℚ) * symmetrizedRate addTranslate a ≤
      (Nat.gcd k (Fintype.card I) : ℚ) * D := by
    calc
      _ ≤ (stabilizerSize addTranslate a : ℚ) * D :=
        mul_le_mul_of_nonneg_left hp (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hsq hD
  calc
    heraldingRate addTranslate a = (stabilizerSize addTranslate a : ℚ) *
        symmetrizedRate addTranslate a / (Fintype.card I : ℚ) := heraldingRate_eq a
    _ ≤ ((Nat.gcd k (Fintype.card I) : ℚ) * D) / (Fintype.card I : ℚ) :=
      (div_le_div_iff_of_pos_right hn).mpr hnum
    _ = _ := by unfold inverseSize; ring

omit [AddCommGroup I] in
theorem supportInputs_nonempty (k : ℕ) (hk : k ≤ Fintype.card I) :
    (supportInputs I k).Nonempty := by
  classical
  unfold supportInputs
  exact Finset.powersetCard_nonempty.mpr (by simpa only [Finset.card_univ] using hk)

omit [AddCommGroup I] in
theorem errorInputs_nonempty (q k : ℕ) (hq : 0 < q) (hk : k ≤ Fintype.card I) :
    (errorInputs I q k).Nonempty := by
  classical
  obtain ⟨s, hs⟩ := supportInputs_nonempty k hk
  unfold supportInputs at hs
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  let one : Fin (q + 1) := ⟨1, by omega⟩
  let labels : I → Fin (q + 1) := fun i => if i ∈ s then one else 0
  unfold errorInputs
  refine ⟨labels, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  have he : errorSupport (fun i => (labels i).val) = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [errorSupport, labels, one, hi]
  change (errorSupport (fun i => (labels i).val)).card = k
  rw [he, hcard]

omit [AddCommGroup I] in
theorem supportedLabels_errorCount (a : I → ℕ) (ha : ∀ i, a i ≠ 0)
    (s : Finset I) (k : ℕ) (hs : s ∈ supportInputs I k) :
    errorCount (fun i => if i ∈ s then a i else 0) = k := by
  classical
  unfold supportInputs at hs
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  have h : errorSupport (fun i => if i ∈ s then a i else 0) = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [errorSupport, hi, ha i]
  exact (congrArg Finset.card h).trans hcard

theorem mean_bounds {J : Type} (s : Finset J) (r : J → ℚ) (L U : ℚ)
    (hne : s.Nonempty) (h : ∀ j ∈ s, L ≤ r j ∧ r j ≤ U) :
    L ≤ rateMean s r ∧ rateMean s r ≤ U := by
  classical
  have hc : (0 : ℚ) < s.card := by exact_mod_cast Finset.card_pos.mpr hne
  have hl := Finset.sum_le_sum (fun j hj => (h j hj).1)
  have hu := Finset.sum_le_sum (fun j hj => (h j hj).2)
  simp only [Finset.sum_const, nsmul_eq_mul] at hl hu
  unfold rateMean
  constructor
  · apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hl
  · apply (div_le_iff₀ hc).mpr
    simpa only [mul_comm] using hu

theorem mixture_of_pure (hp : PureBounds (addTranslate : I → I → I))
    (hI : 0 ≤ idealRate (addTranslate : I → I → I))
    (hD : ∀ a : I → ℕ, Function.Injective a → (∀ i, a i ≠ 0) →
      0 ≤ symmetrizedRate addTranslate a) :
    MixtureBounds (addTranslate : I → I → I) := by
  classical
  intro ds hds hds0 k hk
  dsimp only
  have hpoint (a : I → ℕ) (ha : errorCount a = k) :
      inverseSize I * idealRate (addTranslate : I → I → I) ≤ heraldingRate addTranslate a ∧
        heraldingRate addTranslate a ≤ (Nat.gcd k (Fintype.card I) : ℚ) *
          inverseSize I * symmetrizedRate addTranslate ds := by
    obtain ⟨hl, hu⟩ := hp a ds hds hds0
    exact ⟨pointwise_lower a hI hl, pointwise_upper a _ (hD ds hds hds0) hu k ha⟩
  constructor
  · intro q hq
    apply mean_bounds _ _ _ _ (errorInputs_nonempty q k hq hk)
    intro a ha
    unfold errorInputs at ha
    exact hpoint _ (Finset.mem_filter.mp ha).2
  · apply mean_bounds _ _ _ _ (supportInputs_nonempty k hk)
    intro s hs
    unfold supportedHeraldingRate
    exact hpoint _ (supportedLabels_errorCount ds hds0 s k hs)

theorem protocol_of_pure (hp : PureBounds (addTranslate : I → I → I))
    (hI : 0 ≤ idealRate (addTranslate : I → I → I)) :
    Protocol (addTranslate : I → I → I) := by
  refine ⟨hp, mixture_of_pure hp hI ?_⟩
  intro a ha ha0
  exact hI.trans (hp a a ha ha0).1

end A1C9
