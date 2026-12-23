import ThreeDiagonalResidues
import PointwiseEndpoint

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- Reindex exactly three diagonal cells by the naturally ordered Fin 3. -/
theorem partition_three_of_budget {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hd : (diagonalRows (partitionRows p)).card = 3)
    (hmono : ∀ k, 1 ≤ k → k < n → lowDiagonalG n (k+1) ≤ lowDiagonalG n k)
    (hconv : ∀ k, 1 ≤ k → k+1 < n →
      lowDiagonalG n (k+1)-lowDiagonalG n (k+2) ≤ lowDiagonalG n k-lowDiagonalG n (k+1))
    (hbudget : ∀ a b c : ℕ, 1 ≤ c → c < b → b < a → a+b+c+3 ≤ n →
      threePoleB ((n : ℚ)-a) b c*(lowDiagonalG n b-lowDiagonalG n a) <
        3*(n : ℚ)*((a : ℚ)-b)*(lowDiagonalG n a-lowDiagonalG n n)) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  classical
  have H := partition_coordinateScalar_eq p
  have Ha : StrictAnti (fun i => rowArm (partitionRows p) (partitionDiagonalIndex p i)) := by
    intro i j hij
    exact partition_arm_strictAntiOn p (partitionDiagonalIndex p i).property
      (partitionDiagonalIndex p j).property ((partitionDiagonalIndex p).strictMono hij)
  have Hl : StrictAnti (fun i => rowLeg (partitionRows p) (partitionDiagonalIndex p i)) := by
    intro i j hij
    exact partition_leg_strictAntiOn p (partitionDiagonalIndex p i).property
      (partitionDiagonalIndex p j).property ((partitionDiagonalIndex p).strictMono hij)
  have Hpos (i : Fin (diagonalRows (partitionRows p)).card) :
      1 ≤ rowArm (partitionRows p) (partitionDiagonalIndex p i) :=
    partition_arm_pos p (partitionDiagonalIndex p i).property
  have Hsum :
      (∑ i, rowArm (partitionRows p) (partitionDiagonalIndex p i)) +
      (∑ i, rowLeg (partitionRows p) (partitionDiagonalIndex p i)) = n := by
    have hs := partition_coordinateLists_sum p
    simpa only [partitionArmList, partitionLegList, List.sum_ofFn] using hs
  have applyBudget (m : ℕ) (a l : Fin m → ℕ) (hm : m = 3)
      (has : StrictAnti a) (hls : StrictAnti l) (hap : ∀ i, 1 ≤ a i)
      (hsum : (∑ i, a i) + (∑ i, l i) = n) :
      photonPolynomial n n < coordinateScalar n a l := by
    subst m
    have ha₁ : a 1 < a 0 := has (by decide : (0 : Fin 3) < 1)
    have ha₂ : a 2 < a 1 := has (by decide : (1 : Fin 3) < 2)
    have hl₁ : l 1 < l 0 := hls (by decide : (0 : Fin 3) < 1)
    have hl₂ : l 2 < l 1 := hls (by decide : (1 : Fin 3) < 2)
    simp only [Fin.sum_univ_three] at hsum
    have habc : a 0+a 1+a 2+3 ≤ n := by omega
    have hs : a 0+a 1+a 2+l 0+l 1+l 2 = n := by omega
    have hapos := hap 2
    exact coordinateScalar_three_lower hn a l ha₁ ha₂ hs
      (sub_nonneg.mp (lowG_nonneg_gap_of_adjacent (n := n) ha₁.le
        (fun k hk hka => hmono k (by omega) (by omega))))
      (fun k hk hka => hconv k (by omega) (by omega))
      (hbudget _ _ _ hapos ha₂ ha₁ habc)
  rw [← H]
  exact applyBudget _ _ _ hd Ha Hl Hpos Hsum

/-- Join the exact three-cell branch to the already checked large-diagonal branch. -/
theorem partition_lower_ge64_of_low_diagonal
    (h₁₂ : ∀ n : ℕ, 64 ≤ n → ∀ p : Nat.Partition n,
      (diagonalRows (partitionRows p)).card ≤ 2 →
        photonPolynomial n n ≤ frobeniusScalar (partitionRows p))
    (h₃ : ∀ n : ℕ, 64 ≤ n → ∀ p : Nat.Partition n,
      (diagonalRows (partitionRows p)).card = 3 →
        photonPolynomial n n < frobeniusScalar (partitionRows p)) :
    ∀ n : ℕ, 64 ≤ n → ∀ p : Nat.Partition n,
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  intro n hn p
  by_cases hd : (diagonalRows (partitionRows p)).card ≤ 2
  · exact h₁₂ n hn p hd
  by_cases he : (diagonalRows (partitionRows p)).card = 3
  · exact (h₃ n hn p he).le
  · exact (partition_lower_four_diagonal_ge64 hn p (by omega)).le

end A1C9.VirtualCharacter
