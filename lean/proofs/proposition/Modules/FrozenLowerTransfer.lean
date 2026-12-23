import IdealAudit

open A1C9

namespace A1C9.VirtualCharacter

theorem frozen_mixture_lower_of_pure_lower
    {I : Type} [Fintype I] [AddCommGroup I] (hn : 2 < Fintype.card I)
    (hl : ∀ a : I → ℕ, idealRate (addTranslate : I → I → I) ≤
      symmetrizedRate addTranslate a)
    (a : I → ℕ) (k : ℕ) (hk : k ≤ Fintype.card I) :
    (∀ q : ℕ, 0 < q →
      inverseSize I * idealRate (addTranslate : I → I → I) ≤ rateMean (errorInputs I q k)
        (fun labels => heraldingRate addTranslate (fun i => (labels i).val))) ∧
    inverseSize I * idealRate (addTranslate : I → I → I) ≤
      rateMean (supportInputs I k) (supportedHeraldingRate addTranslate a) := by
  classical
  have hI := (frozen_idealRate_positive (I := I) hn).le
  have hp (b : I → ℕ) := pointwise_lower b hI (hl b)
  have hmean {J : Type} (s : Finset J) (r : J → ℚ) (hne : s.Nonempty)
      (h : ∀ j ∈ s, inverseSize I * idealRate (addTranslate : I → I → I) ≤ r j) :
      inverseSize I * idealRate (addTranslate : I → I → I) ≤ rateMean s r := by
    unfold rateMean
    apply (le_div_iff₀ (by exact_mod_cast Finset.card_pos.mpr hne)).mpr
    have hsum := Finset.sum_le_sum h
    simpa [mul_comm] using hsum
  constructor
  · intro q hq
    exact hmean _ _ (errorInputs_nonempty q k hq hk) (fun labels _ => hp _)
  · exact hmean _ _ (supportInputs_nonempty k hk) (fun s _ => hp _)

end A1C9.VirtualCharacter
