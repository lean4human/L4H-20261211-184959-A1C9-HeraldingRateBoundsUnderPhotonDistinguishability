import SmallOddBudget
import SmallProfile

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

open A1C9

theorem profileSevenCheck :
    (profiles 7 7).all (profilePass 7 (326634/823543) (smallBeta 7) (smallTau 7)) = true := by
  decide +kernel

theorem profileEightCheck :
    (profiles 8 8).all (profilePass 8 (6588288/16777216) (smallBeta 8) (smallTau 8)) = true := by
  decide +kernel

theorem upper_seven_eight {I : Type} [Fintype I] [AddCommGroup I] (a ds : I → ℕ)
    (hds : Function.Injective ds) (hn : Fintype.card I = 7 ∨ Fintype.card I = 8) :
    symmetrizedRate addTranslate a ≤ symmetrizedRate addTranslate ds := by
  classical
  by_cases ha : Function.Injective a
  · rw [frozen_distinct_rate a ha, frozen_distinct_rate ds hds]
  let n := Fintype.card I
  let D := (1-inverseSize I)^(n-1) + ((n-1 : ℕ):ℚ) * (-inverseSize I)^(n-1)
  have check : (profiles n n).all (profilePass n D (smallBeta n) (smallTau n)) = true := by
    rcases hn with h | h
    · have hD : D = 326634/823543 := by norm_num [D,n,inverseSize,h]
      rw [hD]
      simpa only [n,h] using profileSevenCheck
    · have hD : D = 6588288/16777216 := by norm_num [D,n,inverseSize,h]
      rw [hD]
      simpa only [n,h] using profileEightCheck
  have hp := List.all_eq_true.mp check (wordProfile a) (wordProfile_mem a)
  have hcoll : 0 < collisionCount a := collisionCount_pos_of_not_injective a ha
  have hnot : (wordProfile a).all (· == 1) = false := by
    apply Bool.eq_false_iff.mpr
    intro hall
    have hv (j : ℕ) (hj : j ∈ wordProfile a) : j.choose 2 = 0 := by
      have he : j = 1 := beq_iff_eq.mp (List.all_eq_true.mp hall j hj)
      rw [he]
      decide
    have hmap : ((wordProfile a).map fun m => m.choose 2).sum = 0 :=
      List.sum_eq_zero (by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hj
        exact hv i hi)
    rw [← wordProfile_collision a, profileCollisions, hmap] at hcoll
    omega
  unfold profilePass at hp
  rw [hnot, Bool.false_or] at hp
  have hnum : profileIdentity n (wordProfile a) +
        smallBeta n * ((2*profileCollisions (wordProfile a) : ℕ):ℚ) +
        (n:ℚ)*smallTau n ≤ D := of_decide_eq_true hp
  rw [wordProfile_identity, wordProfile_collision] at hnum
  refine frozen_pure_upper_of_kernel_budget a ds hds ?_ (smallBeta n) (smallTau n) ?_ ?_
    (fun g hg => small_odd_budget a g hn hg) hnum
  · omega
  · rcases hn with h | h <;> norm_num [n, h, smallBeta]
  · rcases hn with h | h <;> norm_num [n, h, smallTau]

end A1C9.VirtualCharacter
