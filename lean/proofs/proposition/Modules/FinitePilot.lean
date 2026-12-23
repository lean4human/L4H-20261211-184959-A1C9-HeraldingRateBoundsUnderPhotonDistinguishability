import FiniteComparison

namespace A1C9.VirtualCharacter

/-- A finite checker indexed by the diagram size, diagonal length, and arm budget.
The legs then have the remaining budget. -/
def finiteCoordinateCheck (n : ℕ) : Bool :=
  (List.range (n+2)).all fun h =>
    (List.range (n+1)).all fun a =>
      (strictCoordinateLists 1 h (a+1) a).all fun as =>
        (strictCoordinateLists 0 h (n-a+1) (n-a)).all fun bs =>
          decide (photonPolynomial n n ≤ coordinateScalar n
            (fun i : Fin h => as[i.val]?.getD 0) (fun i : Fin h => bs[i.val]?.getD 0))

theorem partition_lower_of_finiteCoordinateCheck {n : ℕ} (hn : finiteCoordinateCheck n)
    (p : Nat.Partition n) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  let h := (diagonalRows (partitionRows p)).card
  let a := (partitionArmList p).sum
  let b := (partitionLegList p).sum
  have hsum : a+b = n := partition_coordinateLists_sum p
  have hh : h < n+2 := by
    have hcard : h ≤ n+1 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    omega
  have ha : a < n+1 := by omega
  have hba : n-a = b := by omega
  simp only [finiteCoordinateCheck, List.all_eq_true, decide_eq_true_eq] at hn
  have hbound := hn h (List.mem_range.mpr hh) a (List.mem_range.mpr ha)
    (partitionArmList p) (partition_armList_mem p) (partitionLegList p)
    (by rw [hba]; exact partition_legList_mem p)
  rw [← partition_coordinateScalar_eq p]
  simpa [partitionArmList, partitionLegList, h] using hbound

theorem finiteCoordinateCheck_three : finiteCoordinateCheck 3 := by decide +kernel

theorem finiteCoordinateCheck_four : finiteCoordinateCheck 4 := by decide +kernel

theorem partition_lower_three (p : Nat.Partition 3) :
    photonPolynomial 3 3 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck finiteCoordinateCheck_three p

theorem partition_lower_four (p : Nat.Partition 4) :
    photonPolynomial 4 4 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck finiteCoordinateCheck_four p


theorem partition_lower_size5 (p : Nat.Partition 5) :
    photonPolynomial 5 5 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck (by decide +kernel) p

theorem partition_lower_size6 (p : Nat.Partition 6) :
    photonPolynomial 6 6 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck (by decide +kernel) p

theorem partition_lower_size7 (p : Nat.Partition 7) :
    photonPolynomial 7 7 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck (by decide +kernel) p

theorem partition_lower_size8 (p : Nat.Partition 8) :
    photonPolynomial 8 8 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck (by decide +kernel) p

theorem partition_lower_size9 (p : Nat.Partition 9) :
    photonPolynomial 9 9 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck (by decide +kernel) p

theorem partition_lower_size10 (p : Nat.Partition 10) :
    photonPolynomial 10 10 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck (by decide +kernel) p

theorem partition_lower_size11 (p : Nat.Partition 11) :
    photonPolynomial 11 11 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck (by decide +kernel) p

theorem partition_lower_size12 (p : Nat.Partition 12) :
    photonPolynomial 12 12 ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_finiteCoordinateCheck (by decide +kernel) p

end A1C9.VirtualCharacter
