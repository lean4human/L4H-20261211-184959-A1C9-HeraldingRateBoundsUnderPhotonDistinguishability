import SmallCertificateSound
import SmallLegTable

open scoped BigOperators

namespace A1C9.VirtualCharacter

def armListCoord (h : ℕ) (as : List ℕ) : Fin h → ℕ := fun i => as[i.val]?.getD 0

/-- The certified leg bound is shared by all rows of the same size and diagonal. -/
def armBudgetCheck (n h total : ℕ) : Bool :=
  let vals := Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i)
  let upper := (legTable n h h)[n-total]!
  let g : ℕ → ℤ := fun k => vals[k]!
  (strictCoordinateLists 1 h (total+1) total).all fun as =>
    let a := armListCoord h as
    decide ((n:ℤ)*armScale a*g n ≤
      lowerArmEnvelope a g (fun j => upper[j]!) (n-total))

def armSizeCheck (n h : ℕ) : Bool :=
  (List.range (n+1)).all fun a =>
    if h*(h+1)/2 ≤ a ∧ a+h*(h-1)/2 ≤ n then armBudgetCheck n h a else true

private theorem wide_lookup (n k : ℕ) (hk : k ≤ n) :
    (Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i))[k]! =
      lowDiagonalWide n k := by
  rw [getElem!_pos]
  · exact Array.getElem_ofFn _
  · simpa using Nat.lt_succ_of_le hk

theorem partition_lower_of_armBudgetCheck {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hcheck : armBudgetCheck n (diagonalRows (partitionRows p)).card (partitionArmList p).sum = true) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  classical
  let h := (diagonalRows (partitionRows p)).card
  let arms := partitionArmList p
  let legs := partitionLegList p
  let a := armListCoord h arms
  have ha (i : Fin h) : a i = rowArm (partitionRows p) (partitionDiagonalIndex p i) := by
    have hi : i.val < (diagonalRows (partitionRows p)).card := i.isLt
    simp [a, arms, armListCoord, partitionArmList, hi]
  have hl (i : Fin h) : legs[i.val]?.getD 0 = rowLeg (partitionRows p) (partitionDiagonalIndex p i) := by
    have hi : i.val < (diagonalRows (partitionRows p)).card := i.isLt
    simp [legs, partitionLegList, hi]
  have hlen : legs.length = h := by simp [legs, h, partitionLegList]
  have hsum : arms.sum + legs.sum = n := partition_coordinateLists_sum p
  have hA i : 1 ≤ a i := by
    rw [ha]
    exact partition_arm_pos p (partitionDiagonalIndex p i).property
  have haN (i : Fin h) : a i ≤ n := by
    have hm : a i ∈ arms := by rw [ha]; simp [arms, partitionArmList, List.mem_ofFn]
    exact (List.le_sum_of_mem hm).trans (by omega)
  have hinj : Function.Injective a := by
    apply StrictAnti.injective
    intro i j hij
    rw [ha, ha]
    exact partition_arm_strictAntiOn p (partitionDiagonalIndex p i).property
      (partitionDiagonalIndex p j).property ((partitionDiagonalIndex p).strictMono hij)
  have hu (j : ℕ) (hj : j ≤ h) : legElementary legs j ≤ legTableUpper n h h legs.sum j := by
    have he := legElementary_le_legTableUpper n h legs hlen.le (by omega) j hj
    rwa [hlen] at he
  have hB : n-arms.sum = legs.sum := by omega
  change armBudgetCheck n h arms.sum = true at hcheck
  unfold armBudgetCheck at hcheck
  have hh := List.all_eq_true.mp hcheck arms (partition_armList_mem p)
  simp only [decide_eq_true_eq] at hh
  let g : ℕ → ℤ := fun k => (Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i))[k]!
  change (n:ℤ)*armScale a*g n ≤ lowerArmEnvelope a g (legTableUpper n h h (n-arms.sum)) (n-arms.sum) at hh
  have hc : (n:ℤ)*armScale a*lowDiagonalWide n n ≤
      lowerArmEnvelope a (lowDiagonalWide n) (legTableUpper n h h legs.sum) legs.sum := by
    have hg (j : ℕ) : armCoeff a g j = armCoeff a (lowDiagonalWide n) j := by
      unfold armCoeff
      apply Finset.sum_congr rfl
      intro i _
      rw [show g (a i) = lowDiagonalWide n (a i) from wide_lookup n _ (haN i)]
    rw [hB, show g n = lowDiagonalWide n n from wide_lookup n _ le_rfl] at hh
    unfold lowerArmEnvelope at hh ⊢
    simpa only [hg] using hh
  have bound := coordinateScalar_lower_of_armEnvelope hn a legs hlen hinj hA haN _ hu hc
  rw [funext ha, funext hl, partition_coordinateScalar_eq p] at bound
  exact bound

end A1C9.VirtualCharacter
