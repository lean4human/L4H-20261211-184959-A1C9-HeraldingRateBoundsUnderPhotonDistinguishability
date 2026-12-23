import TwoFinite00
import TwoFinite01
import TwoFinite02
import TwoFinite03
import TwoFinite04
import TwoFinite05
import TwoFinite06
import TwoDiagonalPilot
namespace A1C9.VirtualCharacter
theorem partition_lower_at_most_two_64_to_99 {n : ℕ} (hn : 64 ≤ n) (h100 : n < 100)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card ≤ 2) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  have h : twoBoundaryMonotone n = true ∧ twoBoundaryRows n = true := by
    interval_cases n
    · exact twoBoundaryChecks_64
    · exact twoBoundaryChecks_65
    · exact twoBoundaryChecks_66
    · exact twoBoundaryChecks_67
    · exact twoBoundaryChecks_68
    · exact twoBoundaryChecks_69
    · exact twoBoundaryChecks_70
    · exact twoBoundaryChecks_71
    · exact twoBoundaryChecks_72
    · exact twoBoundaryChecks_73
    · exact twoBoundaryChecks_74
    · exact twoBoundaryChecks_75
    · exact twoBoundaryChecks_76
    · exact twoBoundaryChecks_77
    · exact twoBoundaryChecks_78
    · exact twoBoundaryChecks_79
    · exact twoBoundaryChecks_80
    · exact twoBoundaryChecks_81
    · exact twoBoundaryChecks_82
    · exact twoBoundaryChecks_83
    · exact twoBoundaryChecks_84
    · exact twoBoundaryChecks_85
    · exact twoBoundaryChecks_86
    · exact twoBoundaryChecks_87
    · exact twoBoundaryChecks_88
    · exact twoBoundaryChecks_89
    · exact twoBoundaryChecks_90
    · exact twoBoundaryChecks_91
    · exact twoBoundaryChecks_92
    · exact twoBoundaryChecks_93
    · exact twoBoundaryChecks_94
    · exact twoBoundaryChecks_95
    · exact twoBoundaryChecks_96
    · exact twoBoundaryChecks_97
    · exact twoBoundaryChecks_98
    · exact twoBoundaryChecks_99
  exact partition_lower_at_most_two_of_boundary (by omega) h.1 h.2 p hd

end A1C9.VirtualCharacter
