import SmallArmChecker

namespace A1C9.VirtualCharacter

def lowSmallCheck (n : ℕ) : Bool :=
  twoBoundaryMonotone n && twoBoundaryRows n &&
    threeBoundaryGCheck n && threeBoundaryRowsCheck n

theorem partition_lower_of_lowSmallCheck {n : ℕ} (hn : 0 < n) (hc : lowSmallCheck n = true)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card ≤ 3) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  have H : (twoBoundaryMonotone n = true ∧ twoBoundaryRows n = true) ∧
      threeBoundaryGCheck n = true ∧ threeBoundaryRowsCheck n = true := by
    simp only [lowSmallCheck, Bool.and_eq_true_iff] at hc
    tauto
  by_cases h₂ : (diagonalRows (partitionRows p)).card ≤ 2
  · exact partition_lower_at_most_two_of_boundary hn H.1.1 H.1.2 p h₂
  · exact (partition_three_of_boundaryChecks_packed hn H.2.1 H.2.2 p (by omega)).le

end A1C9.VirtualCharacter
