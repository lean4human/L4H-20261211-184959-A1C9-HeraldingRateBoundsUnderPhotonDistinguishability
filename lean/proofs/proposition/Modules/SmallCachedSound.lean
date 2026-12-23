import SmallArmFast

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- A literal table may be used at any size. A proof of its bounding property,
once per table, is sufficient for every size, with no repeated DP reduction. -/
def cachedArmSizeCheck (n h : ℕ) (U : Array (Array ℕ)) : Bool :=
  let vals := Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i)
  (List.range (n+1)).all fun total =>
    if h*(h+1)/2 ≤ total ∧ total+h*(h-1)/2 ≤ n then
      let upper := U[n-total]!
      fastArmBudgetCheck n h total (fun k => vals[k]!) (fun j => upper[j]!)
    else true

private theorem wide_lookup_cached (n k : ℕ) (hk : k ≤ n) :
    (Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i))[k]! =
      lowDiagonalWide n k := by
  rw [getElem!_pos]
  · exact Array.getElem_ofFn _
  · simpa using Nat.lt_succ_of_le hk

theorem partition_lower_of_cachedSizeCheck {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (U : Array (Array ℕ)) (M : ℕ) (hM : n ≤ M)
    (hU : U = legTable M (diagonalRows (partitionRows p)).card (diagonalRows (partitionRows p)).card)
    (hc : cachedArmSizeCheck n (diagonalRows (partitionRows p)).card U = true) :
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
  have hu (j : ℕ) (hj : j ≤ h) : legElementary legs j ≤ legTableUpper M h h legs.sum j := by
    have he := legElementary_le_legTableUpper M h legs hlen.le (by omega) j hj
    rwa [hlen] at he
  have hB : n-arms.sum = legs.sum := by omega
  obtain ⟨haS,hlS⟩ := partition_min_coordinate_budgets p
  change h*(h+1)/2 ≤ arms.sum at haS
  change h*(h-1)/2 ≤ legs.sum at hlS
  have hh : h*(h+1)/2 ≤ arms.sum ∧ arms.sum+h*(h-1)/2 ≤ n := ⟨haS, by omega⟩
  let g : ℕ → ℤ := fun k => (Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i))[k]!
  change cachedArmSizeCheck n h U = true at hc
  unfold cachedArmSizeCheck at hc
  have hav := List.all_eq_true.mp hc arms.sum (List.mem_range.mpr (by omega))
  simp only [ite_eq_left hh] at hav
  change fastArmBudgetCheck n h arms.sum g (fun j => (U[n-arms.sum]!)[j]!) = true at hav
  unfold fastArmBudgetCheck at hav
  have hb := List.all_eq_true.mp hav arms (partition_armList_mem p)
  simp only [decide_eq_true_eq, prepareArmWeights_apply, armEnvelopeWith] at hb
  change (n:ℤ)*armScale a*g n ≤
    lowerArmEnvelope a g (fun j => (U[n-arms.sum]!)[j]!) (n-arms.sum) at hb
  have hg (j : ℕ) : armCoeff a g j = armCoeff a (lowDiagonalWide n) j := by
    unfold armCoeff
    apply Finset.sum_congr rfl
    intro i _
    rw [show g (a i) = lowDiagonalWide n (a i) from wide_lookup_cached n _ (haN i)]
  have Hc : (n:ℤ)*armScale a*lowDiagonalWide n n ≤
      lowerArmEnvelope a (lowDiagonalWide n) (legTableUpper M h h legs.sum) legs.sum := by
    rw [hB, show g n = lowDiagonalWide n n from wide_lookup_cached n _ le_rfl, hU] at hb
    unfold lowerArmEnvelope at hb ⊢
    simpa only [hg, legTableUpper] using hb
  have bound := coordinateScalar_lower_of_armEnvelope hn a legs hlen hinj hA haN _ hu Hc
  rw [funext ha, funext hl, partition_coordinateScalar_eq p] at bound
  exact bound

end A1C9.VirtualCharacter
