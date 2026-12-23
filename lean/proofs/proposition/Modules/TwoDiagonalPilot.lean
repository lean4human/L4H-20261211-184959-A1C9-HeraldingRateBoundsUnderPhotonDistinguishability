import TwoDiagonalBoundary

namespace A1C9.VirtualCharacter

theorem twoBoundaryChecks_4 : twoBoundaryMonotone 4 = true ∧ twoBoundaryRows 4 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem twoBoundaryChecks_99 : twoBoundaryMonotone 99 = true ∧ twoBoundaryRows 99 = true := by
  exact ⟨by decide +kernel, by decide +kernel⟩

theorem two_diagonal_equality_at_4 :
    coordinateScalar 4 ![2,1] ![1,0] = photonPolynomial 4 4 := by
  decide +kernel

end A1C9.VirtualCharacter
