import GroupArithmetic
import SmallJoined
import SmallLowComplete

namespace A1C9.VirtualCharacter

theorem groupPoissonCheck_39 : groupPoissonCheck 39 := by decide +kernel
theorem groupPoissonCheck_40 : groupPoissonCheck 40 := by decide +kernel
theorem groupPoissonCheck_41 : groupPoissonCheck 41 := by decide +kernel
theorem groupPoissonCheck_42 : groupPoissonCheck 42 := by decide +kernel
theorem groupPoissonCheck_43 : groupPoissonCheck 43 := by decide +kernel
theorem groupPoissonCheck_44 : groupPoissonCheck 44 := by decide +kernel
theorem groupPoissonCheck_45 : groupPoissonCheck 45 := by decide +kernel
theorem groupPoissonCheck_46 : groupPoissonCheck 46 := by decide +kernel
theorem groupPoissonCheck_47 : groupPoissonCheck 47 := by decide +kernel
theorem groupPoissonCheck_48 : groupPoissonCheck 48 := by decide +kernel
theorem groupPoissonCheck_49 : groupPoissonCheck 49 := by decide +kernel
theorem groupPoissonCheck_50 : groupPoissonCheck 50 := by decide +kernel
theorem groupPoissonCheck_51 : groupPoissonCheck 51 := by decide +kernel
theorem groupPoissonCheck_52 : groupPoissonCheck 52 := by decide +kernel
theorem groupPoissonCheck_53 : groupPoissonCheck 53 := by decide +kernel
theorem groupPoissonCheck_54 : groupPoissonCheck 54 := by decide +kernel
theorem groupPoissonCheck_55 : groupPoissonCheck 55 := by decide +kernel
theorem groupPoissonCheck_56 : groupPoissonCheck 56 := by decide +kernel
theorem groupPoissonCheck_57 : groupPoissonCheck 57 := by decide +kernel
theorem groupPoissonCheck_58 : groupPoissonCheck 58 := by decide +kernel
theorem groupPoissonCheck_59 : groupPoissonCheck 59 := by decide +kernel
theorem groupPoissonCheck_60 : groupPoissonCheck 60 := by decide +kernel
theorem groupPoissonCheck_61 : groupPoissonCheck 61 := by decide +kernel
theorem groupPoissonCheck_62 : groupPoissonCheck 62 := by decide +kernel

theorem groupPoissonCheck_of_range {n : ℕ} (h38 : 38 ≤ n) (h63 : n ≤ 63) :
    groupPoissonCheck n := by
  interval_cases n
  · exact groupPoissonCheck_38
  · exact groupPoissonCheck_39
  · exact groupPoissonCheck_40
  · exact groupPoissonCheck_41
  · exact groupPoissonCheck_42
  · exact groupPoissonCheck_43
  · exact groupPoissonCheck_44
  · exact groupPoissonCheck_45
  · exact groupPoissonCheck_46
  · exact groupPoissonCheck_47
  · exact groupPoissonCheck_48
  · exact groupPoissonCheck_49
  · exact groupPoissonCheck_50
  · exact groupPoissonCheck_51
  · exact groupPoissonCheck_52
  · exact groupPoissonCheck_53
  · exact groupPoissonCheck_54
  · exact groupPoissonCheck_55
  · exact groupPoissonCheck_56
  · exact groupPoissonCheck_57
  · exact groupPoissonCheck_58
  · exact groupPoissonCheck_59
  · exact groupPoissonCheck_60
  · exact groupPoissonCheck_61
  · exact groupPoissonCheck_62
  · exact groupPoissonCheck_63

/-- Every partition at these sizes, with no coordinate-enumeration premise. -/
theorem partition_lower_38_to_63 {n : ℕ} (h38 : 38 ≤ n) (h63 : n ≤ 63)
    (p : Nat.Partition n) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  by_cases hd : (diagonalRows (partitionRows p)).card ≤ 3
  · exact partition_lower_at_most_three_13_to_63 (by omega) (by omega) p hd
  · exact (partition_lower_of_groupPoissonCheck (by omega) h63 p (by omega)
      (groupPoissonCheck_of_range h38 h63)).le

theorem partition_lower_of_size_gap_checks
    (h : ∀ n : ℕ, 33 ≤ n → n ≤ 37 → ∀ p : Nat.Partition n,
      4 ≤ (diagonalRows (partitionRows p)).card →
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p)) :
    ∀ n : ℕ, 2 < n → ∀ p : Nat.Partition n,
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  intro n hn p
  by_cases large : 64 ≤ n
  · exact partition_lower_ge64 large p
  by_cases mid : 38 ≤ n
  · exact partition_lower_38_to_63 mid (by omega) p
  by_cases low : n ≤ 32
  · exact partition_lower_three_to_32 hn low p
  by_cases hd : (diagonalRows (partitionRows p)).card ≤ 3
  · exact partition_lower_at_most_three_13_to_63 (by omega) (by omega) p hd
  · exact h n (by omega) (by omega) p (by omega)

end A1C9.VirtualCharacter
