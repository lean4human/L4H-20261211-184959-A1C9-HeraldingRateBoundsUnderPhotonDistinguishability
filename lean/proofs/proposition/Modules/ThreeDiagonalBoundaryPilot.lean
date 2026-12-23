import ThreeDiagonalBoundary

namespace A1C9.VirtualCharacter

/-- First size in the requested range: complete monotonicity and convexity. -/
theorem threeBoundaryGCheck_64 : threeBoundaryGCheck 64 = true := by decide +kernel

/-- One nontrivial active arm row. -/
theorem threeBoundaryBudgetRow_64_30 : threeBoundaryBudgetRow 64 30 = true := by
  decide +kernel

end A1C9.VirtualCharacter
