import LiteralArmPilot
import Prefix63A
import Prefix63B
import Prefix63C
import Prefix63D
import PrunedArmLists

namespace A1C9.VirtualCharacter


theorem partition_arm_head_bounds_63_7 (p : Nat.Partition 63)
    (hd : (diagonalRows (partitionRows p)).card = 7) :
    ∃ first, (partitionArmList p).head? = some first ∧ 7 ≤ first ∧ first ≤ 21 := by
  let arms := partitionArmList p
  let legs := partitionLegList p
  have hlen : arms.length = 7 := by simp [arms,partitionArmList,hd]
  have hs : arms.sum+legs.sum = 63 := partition_coordinateLists_sum p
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

theorem partition_lower_63_seven (p : Nat.Partition 63)
    (hd : (diagonalRows (partitionRows p)).card = 7) :
    photonPolynomial 63 63 ≤ frobeniusScalar (partitionRows p) := by
  obtain ⟨a,ha,hlo,h21⟩ := partition_arm_head_bounds_63_7 p hd
  by_cases h11 : a = 11
  · exact partition_lower_63_7_head11 p hd (by simpa [h11] using ha)
  apply partition_lower_of_literalArmPrefixCheck (H := 7) (M := 63) (by decide) p
    hd.le le_rfl ha literalLegTable63 literalLegZeros63 literalLegRows63
  rw [hd]
  interval_cases a
  · exact armPrefix_63_7_7
  · exact armPrefix_63_7_8
  · exact armPrefix_63_7_9
  · exact armPrefix_63_7_10
  · exact False.elim (h11 rfl)
  · exact armPrefix_63_7_12
  · exact armPrefix_63_7_13
  · exact armPrefix_63_7_14
  · exact armPrefix_63_7_15
  · exact armPrefix_63_7_16
  · exact armPrefix_63_7_17
  · exact armPrefix_63_7_18
  · exact armPrefix_63_7_19
  · exact armPrefix_63_7_20
  · exact armPrefix_63_7_21

end A1C9.VirtualCharacter
