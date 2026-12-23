import SmallPrefix

namespace A1C9.VirtualCharacter

theorem partition_lower_three_to_32 {n : ℕ} (hn : 2 < n) (h32 : n ≤ 32)
    (p : Nat.Partition n) : photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  by_cases h13 : 13 ≤ n
  · exact partition_lower_all_13_to_32 h13 h32 p
  interval_cases n
  · exact partition_lower_three p
  · exact partition_lower_four p
  · exact partition_lower_size5 p
  · exact partition_lower_size6 p
  · exact partition_lower_size7 p
  · exact partition_lower_size8 p
  · exact partition_lower_size9 p
  · exact partition_lower_size10 p
  · exact partition_lower_size11 p
  · exact partition_lower_size12 p

end A1C9.VirtualCharacter
