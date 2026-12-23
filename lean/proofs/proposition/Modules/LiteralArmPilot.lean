import LiteralArmPrefix

namespace A1C9.VirtualCharacter

theorem literalArmPrefixCheck_63_7_11 :
    literalArmPrefixCheck 63 7 11 literalLegTable63 = true := by
  decide +kernel

theorem partition_lower_63_7_head11 (p : Nat.Partition 63)
    (hd : (diagonalRows (partitionRows p)).card = 7)
    (ha : (partitionArmList p).head? = some 11) :
    photonPolynomial 63 63 ≤ frobeniusScalar (partitionRows p) := by
  apply partition_lower_of_literalArmPrefixCheck (H := 7) (M := 63)
    (by decide) p hd.le le_rfl ha literalLegTable63 literalLegZeros63 literalLegRows63
  rw [hd]
  exact literalArmPrefixCheck_63_7_11

end A1C9.VirtualCharacter
