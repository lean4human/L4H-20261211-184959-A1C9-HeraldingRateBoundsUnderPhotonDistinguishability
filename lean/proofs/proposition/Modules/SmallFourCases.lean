import SmallGroups

namespace A1C9.VirtualCharacter

open A1C9

theorem cyclicThreeUpperCheck :
    patternBatch 3 addTranslate (2/3) (sitePatterns 3) = true := by decide +kernel

theorem cyclicFourUpperCheck :
    patternBatch 4 addTranslate (3/8) (sitePatterns 4) = true := by decide +kernel

theorem cyclicFiveUpperCheck :
    patternBatch 5 addTranslate (52/125) (sitePatterns 5) = true := by decide +kernel

theorem bitFourUpperCheck :
    patternBatch 4 (bitTranslate 2) (3/8) (sitePatterns 4) = true := by decide +kernel

theorem cyclicThreeRate (a : Fin 3 → ℕ) :
    symmetrizedRate addTranslate a ≤ 2/3 :=
  rate_le_of_batch _ cyclicThreeUpperCheck a

theorem cyclicFourRate (a : Fin 4 → ℕ) :
    symmetrizedRate addTranslate a ≤ 3/8 :=
  rate_le_of_batch _ cyclicFourUpperCheck a

theorem cyclicFiveRate (a : Fin 5 → ℕ) :
    symmetrizedRate addTranslate a ≤ 52/125 :=
  rate_le_of_batch _ cyclicFiveUpperCheck a

theorem bitFourRate (a : (Fin 2 → Fin 2) → ℕ) :
    symmetrizedRate addTranslate a ≤ 3/8 := by
  let _ := bitGroup 2
  rw [rate_bit_reindex]
  exact rate_le_of_batch _ bitFourUpperCheck _

end A1C9.VirtualCharacter
