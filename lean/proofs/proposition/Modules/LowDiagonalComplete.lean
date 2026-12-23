import TwoDiagonalFiniteAssembly
import HookFinite
import LowDiagonalTail

namespace A1C9.VirtualCharacter

theorem partition_lower_at_most_two_diagonal_ge64 {n : ℕ} (hn : 64 ≤ n)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card ≤ 2) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  by_cases h100 : 100 ≤ n
  · have hd0 := partition_diagonal_card_pos (by omega) p
    by_cases h1 : (diagonalRows (partitionRows p)).card = 1
    · by_cases h110 : 110 ≤ n
      · exact partition_lower_one_diagonal_ge110 h110 p h1
      · exact partition_lower_hook_100_to_109 h100 (by omega) p h1
    · exact (partition_lower_two_diagonal_ge100 h100 p (by omega)).le
  · exact partition_lower_at_most_two_64_to_99 hn (by omega) p hd

/-- All partitions at n≥64, with the existing three and four-diagonal branches. -/
theorem partition_lower_ge64 {n : ℕ} (hn : 64 ≤ n) (p : Nat.Partition n) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_ge64_of_low_diagonal
    (fun _ hn p hd => partition_lower_at_most_two_diagonal_ge64 hn p hd)
    (fun _ hn p hd => partition_lower_three_diagonal_ge64 hn p hd) n hn p

end A1C9.VirtualCharacter
