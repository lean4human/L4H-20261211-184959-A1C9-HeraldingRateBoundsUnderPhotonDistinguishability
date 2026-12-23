import Pruned62_7_A
import Pruned62_7_B
import Pruned62_7_C
import Pruned62_7_D

namespace A1C9.VirtualCharacter


theorem partition_arm_head_bounds_62_7 (p : Nat.Partition 62)
    (hd : (diagonalRows (partitionRows p)).card = 7) :
    ∃ first, (partitionArmList p).head? = some first ∧ 7 ≤ first ∧ first ≤ 20 := by
  let arms := partitionArmList p
  let legs := partitionLegList p
  have hlen : arms.length = 7 := by simp [arms,partitionArmList,hd]
  have hs : arms.sum+legs.sum = 62 := partition_coordinateLists_sum p
  have ha : arms.Pairwise (· > ·) := by
    change (partitionArmList p).Pairwise (· > ·)
    rw [partitionArmList,List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact partition_arm_strictAntiOn p (partitionDiagonalIndex p ⟨i, by simpa using hi⟩).property
      (partitionDiagonalIndex p ⟨j,by simpa using hj⟩).property
      ((partitionDiagonalIndex p).strictMono hij)
  have hm (x : ℕ) (hx : x ∈ arms) : 1 ≤ x := by
    change x ∈ partitionArmList p at hx
    rw [partitionArmList,List.mem_ofFn] at hx
    obtain ⟨i,rfl⟩ := hx
    exact partition_arm_pos p (partitionDiagonalIndex p i).property
  have hmin : 21 ≤ legs.sum := by
    obtain ⟨_,hl⟩ := partition_min_coordinate_budgets p
    rw [hd] at hl
    exact hl
  cases eh : arms with
  | nil => simp [eh] at hlen
  | cons x tail =>
    have htail : tail.length = 6 := by simpa [eh] using hlen
    rw [eh] at ha hs
    simp only [List.sum_cons] at hs
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp ha
    have hw : ∀ y ∈ tail, 1 ≤ y := fun y hy => hm y (by rw [eh]; exact List.mem_cons_of_mem _ hy)
    obtain ⟨hmin',hmax'⟩ := strictTail_bounds ht hw hx
    rw [htail] at hmin' hmax'
    norm_num at hmin' hmax'
    exact ⟨x, by change arms.head? = some x; rw [eh]; rfl, by omega, by omega⟩

theorem partition_lower_62_seven (p : Nat.Partition 62)
    (hd : (diagonalRows (partitionRows p)).card = 7) :
    photonPolynomial 62 62 ≤ frobeniusScalar (partitionRows p) := by
  obtain ⟨a,ha,hlo,hhi⟩ := partition_arm_head_bounds_62_7 p hd
  apply partition_lower_of_prunedArmPrefixCheck (H := 7) (M := 63) (by decide) p
    hd.le (by decide) ha literalLegTable63 literalLegZeros63 literalLegRows63
  rw [hd]
  interval_cases a
  · exact armPrefix_62_7_7
  · exact armPrefix_62_7_8
  · exact armPrefix_62_7_9
  · exact armPrefix_62_7_10
  · exact armPrefix_62_7_11
  · exact armPrefix_62_7_12
  · exact armPrefix_62_7_13
  · exact armPrefix_62_7_14
  · exact armPrefix_62_7_15
  · exact armPrefix_62_7_16
  · exact armPrefix_62_7_17
  · exact armPrefix_62_7_18
  · exact armPrefix_62_7_19
  · exact armPrefix_62_7_20

end A1C9.VirtualCharacter
