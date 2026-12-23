import LiteralLegData63
import LegRecurrence0
import LegRecurrence1
import LegRecurrence2
import LegRecurrence3
import LegRecurrence4
import LegRecurrence5
import LegRecurrence6

namespace A1C9.VirtualCharacter

theorem literalLegZeros63 : literalLegZeroCheck literalLegTable63 7 63 = true := by
  decide +kernel

theorem literalLegRows63 (h : ℕ) (hh : h < 7) (m : ℕ) (hm : m ≤ 63) :
    literalLegStepRow literalLegTable63 h m 7 = true := by
  interval_cases h
  · by_cases hm16 : m < 16
    · exact literalLegStepBlock_sound _ literalLegBlock_0_0 (by omega) (by omega)
    by_cases hm32 : m < 32
    · exact literalLegStepBlock_sound _ literalLegBlock_0_16 (by omega) (by omega)
    by_cases hm48 : m < 48
    · exact literalLegStepBlock_sound _ literalLegBlock_0_32 (by omega) (by omega)
    · exact literalLegStepBlock_sound _ literalLegBlock_0_48 (by omega) (by omega)
  · by_cases hm16 : m < 16
    · exact literalLegStepBlock_sound _ literalLegBlock_1_0 (by omega) (by omega)
    by_cases hm32 : m < 32
    · exact literalLegStepBlock_sound _ literalLegBlock_1_16 (by omega) (by omega)
    by_cases hm48 : m < 48
    · exact literalLegStepBlock_sound _ literalLegBlock_1_32 (by omega) (by omega)
    · exact literalLegStepBlock_sound _ literalLegBlock_1_48 (by omega) (by omega)
  · by_cases hm16 : m < 16
    · exact literalLegStepBlock_sound _ literalLegBlock_2_0 (by omega) (by omega)
    by_cases hm32 : m < 32
    · exact literalLegStepBlock_sound _ literalLegBlock_2_16 (by omega) (by omega)
    by_cases hm48 : m < 48
    · exact literalLegStepBlock_sound _ literalLegBlock_2_32 (by omega) (by omega)
    · exact literalLegStepBlock_sound _ literalLegBlock_2_48 (by omega) (by omega)
  · by_cases hm16 : m < 16
    · exact literalLegStepBlock_sound _ literalLegBlock_3_0 (by omega) (by omega)
    by_cases hm32 : m < 32
    · exact literalLegStepBlock_sound _ literalLegBlock_3_16 (by omega) (by omega)
    by_cases hm48 : m < 48
    · exact literalLegStepBlock_sound _ literalLegBlock_3_32 (by omega) (by omega)
    · exact literalLegStepBlock_sound _ literalLegBlock_3_48 (by omega) (by omega)
  · by_cases hm16 : m < 16
    · exact literalLegStepBlock_sound _ literalLegBlock_4_0 (by omega) (by omega)
    by_cases hm32 : m < 32
    · exact literalLegStepBlock_sound _ literalLegBlock_4_16 (by omega) (by omega)
    by_cases hm48 : m < 48
    · exact literalLegStepBlock_sound _ literalLegBlock_4_32 (by omega) (by omega)
    · exact literalLegStepBlock_sound _ literalLegBlock_4_48 (by omega) (by omega)
  · by_cases hm16 : m < 16
    · exact literalLegStepBlock_sound _ literalLegBlock_5_0 (by omega) (by omega)
    by_cases hm32 : m < 32
    · exact literalLegStepBlock_sound _ literalLegBlock_5_16 (by omega) (by omega)
    by_cases hm48 : m < 48
    · exact literalLegStepBlock_sound _ literalLegBlock_5_32 (by omega) (by omega)
    · exact literalLegStepBlock_sound _ literalLegBlock_5_48 (by omega) (by omega)
  · by_cases hm16 : m < 16
    · exact literalLegStepBlock_sound _ literalLegBlock_6_0 (by omega) (by omega)
    by_cases hm32 : m < 32
    · exact literalLegStepBlock_sound _ literalLegBlock_6_16 (by omega) (by omega)
    by_cases hm48 : m < 48
    · exact literalLegStepBlock_sound _ literalLegBlock_6_32 (by omega) (by omega)
    · exact literalLegStepBlock_sound _ literalLegBlock_6_48 (by omega) (by omega)

theorem legElementary_le_literalLegTable63 (legs : List ℕ) (hl : legs.length ≤ 7)
    (hm : legs.sum ≤ 63) {k : ℕ} (hk : k ≤ 7) :
    legElementary legs k ≤ literalLegEntry literalLegTable63 legs.length legs.sum k :=
  legElementary_le_of_literalLegChecks literalLegTable63 literalLegZeros63
    literalLegRows63 legs hl hm hk

end A1C9.VirtualCharacter
