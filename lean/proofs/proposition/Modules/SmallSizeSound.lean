import SmallArmChecker
import Mathlib.Data.Fin.Rev

open scoped BigOperators

namespace A1C9.VirtualCharacter

private theorem sum_strictMono_bounded {h m : ℕ} (a : Fin h → ℕ)
    (hm : ∀ i, m ≤ a i) (ha : StrictMono a) :
    h*m+h*(h-1)/2 ≤ ∑ i, a i := by
  have hpt (k : ℕ) (hk : k < h) : m+k ≤ a ⟨k,hk⟩ := by
    induction k with
    | zero => simpa using hm ⟨0,hk⟩
    | succ k ih =>
      have hk' : k < h := by omega
      have hp := ih hk'
      have ht := ha (show (⟨k,hk'⟩ : Fin h) < ⟨k+1,hk⟩ from Nat.lt_succ_self _)
      omega
  have hb : (∑ i : Fin h, (m+i.val)) ≤ ∑ i, a i :=
    Finset.sum_le_sum (fun i _ => hpt i.val i.isLt)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, Fin.sum_univ_eq_sum_range (fun k : ℕ => k) h,
    Finset.sum_range_id] using hb

private theorem sum_strictAnti_bounded {h m : ℕ} (a : Fin h → ℕ)
    (hm : ∀ i, m ≤ a i) (ha : StrictAnti a) :
    h*m+h*(h-1)/2 ≤ ∑ i, a i := by
  have h := sum_strictMono_bounded (a ∘ Fin.revPerm)
    (fun i => hm (Fin.revPerm i))
    (fun i j hij => ha (show (Fin.revPerm j : Fin _) < Fin.revPerm i from Fin.rev_lt_rev.mpr hij))
  change _ ≤ (∑ i, a (Fin.revPerm i)) at h
  rwa [Equiv.sum_comp] at h

theorem partition_min_coordinate_budgets {n : ℕ} (p : Nat.Partition n) :
    let h := (diagonalRows (partitionRows p)).card
    h*(h+1)/2 ≤ (partitionArmList p).sum ∧
      h*(h-1)/2 ≤ (partitionLegList p).sum := by
  dsimp only
  let h := (diagonalRows (partitionRows p)).card
  let a := fun i : Fin h => rowArm (partitionRows p) (partitionDiagonalIndex p i)
  let l := fun i : Fin h => rowLeg (partitionRows p) (partitionDiagonalIndex p i)
  have Ha : StrictAnti a := fun i j hij =>
    partition_arm_strictAntiOn p (partitionDiagonalIndex p i).property
      (partitionDiagonalIndex p j).property ((partitionDiagonalIndex p).strictMono hij)
  have Hl : StrictAnti l := fun i j hij =>
    partition_leg_strictAntiOn p (partitionDiagonalIndex p i).property
      (partitionDiagonalIndex p j).property ((partitionDiagonalIndex p).strictMono hij)
  have h₁ := sum_strictAnti_bounded (m := 1) a
    (fun i => partition_arm_pos p (partitionDiagonalIndex p i).property) Ha
  have h₂ := sum_strictAnti_bounded (m := 0) l (fun _ => Nat.zero_le _) Hl
  change h*(h+1)/2 ≤ (partitionArmList p).sum ∧ h*(h-1)/2 ≤ (partitionLegList p).sum
  have aux (k : ℕ) : k*(k+1) = k*(k-1)+2*k := by
    cases k with
    | zero => decide
    | succ k => simp only [Nat.add_sub_cancel]; ring
  have hh := aux h
  have hd : h*(h+1)/2 = h+h*(h-1)/2 := by
    rw [hh, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]
  rw [hd]
  simpa only [partitionArmList, partitionLegList, List.sum_ofFn, Nat.mul_one,
    Nat.mul_zero, zero_add, add_comm] using And.intro h₁ h₂

theorem partition_lower_of_armSizeCheck {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hcheck : armSizeCheck n (diagonalRows (partitionRows p)).card = true) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  let h := (diagonalRows (partitionRows p)).card
  let a := (partitionArmList p).sum
  have hs : a+(partitionLegList p).sum = n := partition_coordinateLists_sum p
  obtain ⟨ha,hl⟩ := partition_min_coordinate_budgets p
  have hh : h*(h+1)/2 ≤ a ∧ a+h*(h-1)/2 ≤ n := ⟨ha, by change h*(h-1)/2 ≤ _ at hl; omega⟩
  change armSizeCheck n h = true at hcheck
  unfold armSizeCheck at hcheck
  have he := List.all_eq_true.mp hcheck a (List.mem_range.mpr (by omega))
  rw [ite_eq_left hh] at he
  exact partition_lower_of_armBudgetCheck hn p he

end A1C9.VirtualCharacter
