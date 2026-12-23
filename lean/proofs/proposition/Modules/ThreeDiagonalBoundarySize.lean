import ThreeDiagonalBoundaryPilot

namespace A1C9.VirtualCharacter

/-- Check every admissible first-arm row at a fixed size. -/
def threeBoundaryRowsCheck (n : ℕ) : Bool :=
  (List.range n).all (threeBoundaryBudgetRow n)

theorem partition_three_of_boundaryChecks_packed {n : ℕ} (hn : 0 < n)
    (hG : threeBoundaryGCheck n = true) (hrows : threeBoundaryRowsCheck n = true)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card = 3) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) :=
  partition_three_of_boundaryChecks hn hG
    (fun a ha => List.all_eq_true.mp hrows a (List.mem_range.mpr ha)) p hd

theorem threeBoundaryRowsCheck_64 : threeBoundaryRowsCheck 64 = true := by decide +kernel

theorem partition_three_at_64 (p : Nat.Partition 64)
    (hd : (diagonalRows (partitionRows p)).card = 3) :
    photonPolynomial 64 64 < frobeniusScalar (partitionRows p) :=
  partition_three_of_boundaryChecks_packed (by decide) threeBoundaryGCheck_64
    threeBoundaryRowsCheck_64 p hd

end A1C9.VirtualCharacter
