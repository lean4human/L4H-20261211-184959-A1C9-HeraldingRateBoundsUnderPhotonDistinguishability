import ThreeDiagonalBoundarySize
import ThreeDiagonalTail

namespace A1C9.VirtualCharacter

theorem threeBoundaryChecks_65 : threeBoundaryGCheck 65 = true ∧ threeBoundaryRowsCheck 65 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_66 : threeBoundaryGCheck 66 = true ∧ threeBoundaryRowsCheck 66 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_67 : threeBoundaryGCheck 67 = true ∧ threeBoundaryRowsCheck 67 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_68 : threeBoundaryGCheck 68 = true ∧ threeBoundaryRowsCheck 68 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_69 : threeBoundaryGCheck 69 = true ∧ threeBoundaryRowsCheck 69 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_70 : threeBoundaryGCheck 70 = true ∧ threeBoundaryRowsCheck 70 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_71 : threeBoundaryGCheck 71 = true ∧ threeBoundaryRowsCheck 71 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_72 : threeBoundaryGCheck 72 = true ∧ threeBoundaryRowsCheck 72 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_73 : threeBoundaryGCheck 73 = true ∧ threeBoundaryRowsCheck 73 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_74 : threeBoundaryGCheck 74 = true ∧ threeBoundaryRowsCheck 74 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_75 : threeBoundaryGCheck 75 = true ∧ threeBoundaryRowsCheck 75 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_76 : threeBoundaryGCheck 76 = true ∧ threeBoundaryRowsCheck 76 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_77 : threeBoundaryGCheck 77 = true ∧ threeBoundaryRowsCheck 77 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_78 : threeBoundaryGCheck 78 = true ∧ threeBoundaryRowsCheck 78 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem threeBoundaryChecks_79 : threeBoundaryGCheck 79 = true ∧ threeBoundaryRowsCheck 79 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem partition_lower_three_diagonal_ge64 {n : ℕ} (hn : 64 ≤ n)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card = 3) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  by_cases h80 : 80 ≤ n
  · exact partition_lower_three_diagonal_ge80 h80 p hd
  · have h : threeBoundaryGCheck n = true ∧ threeBoundaryRowsCheck n = true := by
      interval_cases n
      · exact ⟨threeBoundaryGCheck_64, threeBoundaryRowsCheck_64⟩
      · exact threeBoundaryChecks_65
      · exact threeBoundaryChecks_66
      · exact threeBoundaryChecks_67
      · exact threeBoundaryChecks_68
      · exact threeBoundaryChecks_69
      · exact threeBoundaryChecks_70
      · exact threeBoundaryChecks_71
      · exact threeBoundaryChecks_72
      · exact threeBoundaryChecks_73
      · exact threeBoundaryChecks_74
      · exact threeBoundaryChecks_75
      · exact threeBoundaryChecks_76
      · exact threeBoundaryChecks_77
      · exact threeBoundaryChecks_78
      · exact threeBoundaryChecks_79
    exact partition_three_of_boundaryChecks_packed (by omega) h.1 h.2 p hd

end A1C9.VirtualCharacter
