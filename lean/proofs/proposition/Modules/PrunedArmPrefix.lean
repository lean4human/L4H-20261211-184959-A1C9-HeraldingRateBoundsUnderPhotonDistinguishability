import PrunedArmLists

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- Fixed first arm. The checked tail uses the original strict-coordinate
enumerator with the first arm as its exclusive cap. -/
def prunedArmPrefixCheck (n h first : ℕ) (T : Array (Array (Array ℕ))) : Bool :=
  let vals := Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i)
  let g : ℕ → ℤ := fun k => vals[k]!
  (List.range (n+1)).all fun total =>
    if first ≤ total ∧ h*(h+1)/2 ≤ total ∧ total+h*(h-1)/2 ≤ n then
      let upper := (T[h]!)[n-total]!
      (prunedStrictCoordinateLists 1 (h-1) first (total-first)).all fun tail =>
        let a := armListCoord h (first :: tail)
        let w := prepareArmWeights a g
        decide ((n:ℤ)*armScale a*g n ≤
          armEnvelopeWith a (fun i => w[i.val]!) (fun j => upper[j]!) (n-total))
    else true

private theorem wide_lookup_prefix (n k : ℕ) (hk : k ≤ n) :
    (Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i))[k]! =
      lowDiagonalWide n k := by
  rw [getElem!_pos]
  · exact Array.getElem_ofFn _
  · simpa using Nat.lt_succ_of_le hk

theorem partition_lower_of_prunedArmPrefixCheck {n H M first : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card ≤ H)
    (hnM : n ≤ M) (hfirst : (partitionArmList p).head? = some first)
    (T : Array (Array (Array ℕ)))
    (hzeros : literalLegZeroCheck T H M = true)
    (hrows : ∀ h < H, ∀ m ≤ M, literalLegStepRow T h m H = true)
    (hc : prunedArmPrefixCheck n (diagonalRows (partitionRows p)).card first T = true) :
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
  have hu (j : ℕ) (hj : j ≤ h) :
      legElementary legs j ≤ literalLegEntry T h legs.sum j := by
    have he := legElementary_le_of_literalLegChecks T hzeros hrows legs
      (by omega : legs.length ≤ H) (by omega : legs.sum ≤ M) (hj.trans hd)
    rwa [hlen] at he
  obtain ⟨tail, htail⟩ : ∃ tail, arms = first :: tail := by
    cases he : arms with
    | nil => change arms.head? = some first at hfirst; simp [he] at hfirst
    | cons x ts =>
      change arms.head? = some first at hfirst
      have hx : x = first := by simpa [he] using hfirst
      exact ⟨ts, by simp [hx]⟩
  have has : arms.Pairwise (· > ·) := by
    change (partitionArmList p).Pairwise (· > ·)
    rw [partitionArmList, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact partition_arm_strictAntiOn p (partitionDiagonalIndex p ⟨i, by simpa using hi⟩).property
      (partitionDiagonalIndex p ⟨j,by simpa using hj⟩).property
      ((partitionDiagonalIndex p).strictMono hij)
  have hlenA : arms.length = h := by simp [arms,h,partitionArmList]
  have htl : tail ∈ prunedStrictCoordinateLists 1 (h-1) first (arms.sum-first) := by
    rw [htail] at has hlenA ⊢
    have htlen : tail.length = h-1 := by simp at hlenA; omega
    obtain ⟨hh,ht⟩ := List.pairwise_cons.mp has
    have hm (x : ℕ) (hx : x ∈ tail) : 1 ≤ x := by
      have he : x ∈ partitionArmList p := by change x ∈ arms; rw [htail]; exact List.mem_cons_of_mem _ hx
      rw [partitionArmList,List.mem_ofFn] at he
      obtain ⟨i,rfl⟩ := he
      exact partition_arm_pos p (partitionDiagonalIndex p i).property
    have hv := mem_prunedStrictCoordinateLists ht hm hh
    simpa only [htlen,List.sum_cons,Nat.add_sub_cancel_left] using hv
  have hB : n-arms.sum = legs.sum := by omega
  obtain ⟨haS,hlS⟩ := partition_min_coordinate_budgets p
  change h*(h+1)/2 ≤ arms.sum at haS
  change h*(h-1)/2 ≤ legs.sum at hlS
  have hfst : first ≤ arms.sum := by rw [htail]; simp
  have hh : first ≤ arms.sum ∧ h*(h+1)/2 ≤ arms.sum ∧ arms.sum+h*(h-1)/2 ≤ n :=
    ⟨hfst,haS,by omega⟩
  let g : ℕ → ℤ := fun k => (Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i))[k]!
  change prunedArmPrefixCheck n h first T = true at hc
  unfold prunedArmPrefixCheck at hc
  have hav := List.all_eq_true.mp hc arms.sum (List.mem_range.mpr (by omega))
  simp only [ite_eq_left hh] at hav
  have hb := List.all_eq_true.mp hav tail htl
  simp only [decide_eq_true_eq, prepareArmWeights_apply, armEnvelopeWith] at hb
  rw [← htail] at hb
  change (n:ℤ)*armScale a*g n ≤
    lowerArmEnvelope a g (literalLegEntry T h (n-arms.sum)) (n-arms.sum) at hb
  have hg (j : ℕ) : armCoeff a g j = armCoeff a (lowDiagonalWide n) j := by
    unfold armCoeff
    apply Finset.sum_congr rfl
    intro i _
    rw [show g (a i) = lowDiagonalWide n (a i) from wide_lookup_prefix n _ (haN i)]
  have Hc : (n:ℤ)*armScale a*lowDiagonalWide n n ≤
      lowerArmEnvelope a (lowDiagonalWide n) (literalLegEntry T h legs.sum) legs.sum := by
    rw [hB, show g n = lowDiagonalWide n n from wide_lookup_prefix n _ le_rfl] at hb
    unfold lowerArmEnvelope at hb ⊢
    simpa only [hg] using hb
  have bound := coordinateScalar_lower_of_armEnvelope hn a legs hlen hinj hA haN _ hu Hc
  rw [funext ha, funext hl, partition_coordinateScalar_eq p] at bound
  exact bound

end A1C9.VirtualCharacter
