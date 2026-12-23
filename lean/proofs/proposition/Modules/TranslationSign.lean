import TranslationOddBound
import TranslationBracket

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [AddCommGroup I]

theorem translatedKernel_nonpos_of_even_deficit (a : I → ℕ) (g : I)
    (hn : 2 < Fintype.card I) (hd : 0 < deficitCount a g)
    (heven : Even (deficitCount a g)) :
    A1C9.kernel a (A1C9.translated A1C9.addTranslate g a) ≤ 0 := by
  rw [frozen_translated_kernel_eq_moments a g hd]
  apply mul_nonpos_of_nonneg_of_nonpos (heven.pow_nonneg _)
  have hd₂ : 2 ≤ deficitCount a g := by
    obtain ⟨k, hk⟩ := heven
    omega
  apply translatedMomentBracket_nonpos (Fintype.card I) (deficitCount a g)
    (labelDeficit a g) (labelAgreement a g) hn hd₂ (deficitCount_le_card a g)
    (labelDeficit_double_le a g) _ (labelAgreements_sum a g)
  exact labelMoments_size a g

end A1C9.VirtualCharacter
