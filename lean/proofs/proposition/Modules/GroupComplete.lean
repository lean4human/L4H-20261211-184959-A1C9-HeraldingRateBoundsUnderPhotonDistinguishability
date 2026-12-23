import SmallSizeGroup

namespace A1C9.VirtualCharacter

theorem smallGroupCheck_33 : smallGroupCheck 33 := by decide +kernel
theorem smallGroupCheck_34 : smallGroupCheck 34 := by decide +kernel
theorem smallGroupCheck_35 : smallGroupCheck 35 := by decide +kernel
theorem smallGroupCheck_36 : smallGroupCheck 36 := by decide +kernel
theorem smallGroupCheck_37 : smallGroupCheck 37 := by decide +kernel

theorem partition_lower_complete :
    ∀ n : ℕ, 2 < n → ∀ p : Nat.Partition n,
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  apply partition_lower_of_size_gap_checks
  intro n h33 h37 p h4
  apply LT.lt.le
  apply partition_lower_of_smallGroupCheck h33 h37 p h4
  interval_cases n
  · exact smallGroupCheck_33
  · exact smallGroupCheck_34
  · exact smallGroupCheck_35
  · exact smallGroupCheck_36
  · exact smallGroupCheck_37

end A1C9.VirtualCharacter
