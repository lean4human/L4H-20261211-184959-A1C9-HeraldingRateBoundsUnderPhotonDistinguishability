import TwoDiagonalBoundary

namespace A1C9.VirtualCharacter

theorem twoBoundaryMonotone_100 : twoBoundaryMonotone 100 = true := by decide +kernel

theorem twoBoundaryMonotone_101 : twoBoundaryMonotone 101 = true := by decide +kernel

theorem twoBoundaryMonotone_102 : twoBoundaryMonotone 102 = true := by decide +kernel

theorem twoBoundaryMonotone_103 : twoBoundaryMonotone 103 = true := by decide +kernel

theorem twoBoundaryMonotone_104 : twoBoundaryMonotone 104 = true := by decide +kernel

theorem twoBoundaryMonotone_105 : twoBoundaryMonotone 105 = true := by decide +kernel

theorem twoBoundaryMonotone_106 : twoBoundaryMonotone 106 = true := by decide +kernel

theorem twoBoundaryMonotone_107 : twoBoundaryMonotone 107 = true := by decide +kernel

theorem twoBoundaryMonotone_108 : twoBoundaryMonotone 108 = true := by decide +kernel

theorem twoBoundaryMonotone_109 : twoBoundaryMonotone 109 = true := by decide +kernel

theorem partition_lower_hook_100_to_109 {n : ℕ} (hn : 100 ≤ n) (h110 : n < 110)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card = 1) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  have h : twoBoundaryMonotone n = true := by
    interval_cases n
    · exact twoBoundaryMonotone_100
    · exact twoBoundaryMonotone_101
    · exact twoBoundaryMonotone_102
    · exact twoBoundaryMonotone_103
    · exact twoBoundaryMonotone_104
    · exact twoBoundaryMonotone_105
    · exact twoBoundaryMonotone_106
    · exact twoBoundaryMonotone_107
    · exact twoBoundaryMonotone_108
    · exact twoBoundaryMonotone_109
  apply partition_lower_one_of_G (by omega) p hd
  intro a ha han
  have hg := lowG_nonneg_gap_of_adjacent (n := n) han
    (fun _ hk hk' => lowDiagonalG_adjacent_of_twoBoundaryMonotone h (by omega) hk')
  linarith only [hg]

end A1C9.VirtualCharacter
