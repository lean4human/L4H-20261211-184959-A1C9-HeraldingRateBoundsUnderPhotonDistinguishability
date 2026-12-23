import UpperAssembly
import DeficitConcentration
import OddTail

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

open A1C9

variable {I : Type} [Fintype I] [AddCommGroup I]

theorem frozen_odd_deficit_budget (a : I → ℕ) (g : I) (hn : 9 ≤ Fintype.card I)
    (ho : Odd (deficitCount a g)) :
    (inverseSize I)^(deficitCount a g) * (deficitCount a g : ℚ) *
      (∏ l, ((labelDeficit a g l).factorial : ℚ)) ≤
        upperBeta (Fintype.card I) * (agreementCount a g : ℚ) +
          upperTau (Fintype.card I) := by
  let n := Fintype.card I
  let d := deficitCount a g
  have hod : Odd d := ho
  obtain ⟨k, hk⟩ := hod
  have hd : d = 2*k+1 := by omega
  have hdn : d ≤ n := deficitCount_le_card a g
  have hd0 : 0 < d := by omega
  have hge := deficitCount_two_le a g ((deficitCount_pos_iff a g).mp hd0)
  have hk1 : 1 ≤ k := by change 2 ≤ d at hge; omega
  have hc (l : ↥(usedLabels a)) : labelDeficit a g l ≤ k := by
    have h := labelDeficit_double_le a g l
    change 2 * labelDeficit a g l ≤ d at h
    omega
  have hnat := oddDeficit_factorial_concentration k (labelDeficit a g) hc hd
  have hprod : (∏ l, ((labelDeficit a g l).factorial : ℚ)) ≤ (k.factorial : ℚ)^2 := by
    exact_mod_cast hnat
  change (1 / (n : ℚ))^d * (d : ℚ) * _ ≤ upperBeta n * (agreementCount a g : ℚ) + upperTau n
  refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans ?_
  rw [div_pow, one_pow, div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul]
  by_cases he : d = n
  · have hnOdd : Odd n := he ▸ ho
    have hk' : n/2 = k := by omega
    rw [he, upperTau, ite_eq_left hnOdd, hk']
    exact le_add_of_nonneg_left (mul_nonneg (upperBeta_nonneg _ hn) (Nat.cast_nonneg _))
  · have hlt : d < n := by omega
    have hag := agreementCount_eq_card_sub_deficit a g
    change agreementCount a g = n-d at hag
    rw [hag, Nat.cast_sub hdn]
    refine le_add_of_nonneg_right (upperTau_nonneg n) |>.trans' ?_
    have hpos : 0 < (n : ℚ) - d := by
      exact sub_pos.mpr (by exact_mod_cast hlt)
    have h := oddBulkWeight_le_beta n k hn hk1 (by omega)
    unfold oddBulkWeight at h
    rw [← hd] at h
    have h' : (d : ℚ) * (k.factorial : ℚ)^2 /
        ((n : ℚ)^d * ((n : ℚ)-d)) ≤ upperBeta n := by
      have hv : (d : ℚ) = 2*(k : ℚ)+1 := by exact_mod_cast hd
      simpa only [hv] using h
    rw [← div_div] at h'
    exact (div_le_iff₀ hpos).mp h'

omit [AddCommGroup I] in
theorem collisionCount_pos_of_not_injective (a : I → ℕ) (ha : ¬ Function.Injective a) :
    0 < collisionCount a := by
  classical
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp ha
  let l := usedWord a i
  have hi : i ∈ labelSites (usedWord a) l :=
    by
      unfold labelSites
      rw [@Finset.mem_filter I (fun t => usedWord a t = l) (fun _ => Classical.propDecidable _) ]
      exact ⟨Finset.mem_univ _, rfl⟩
  have hj : j ∈ labelSites (usedWord a) l :=
    by
      unfold labelSites
      rw [@Finset.mem_filter I (fun t => usedWord a t = l) (fun _ => Classical.propDecidable _) ]
      exact ⟨Finset.mem_univ _, Subtype.ext hij.symm⟩
  have h2 : 2 ≤ labelMultiplicity a l := by
    change 2 ≤ (labelSites (usedWord a) l).card
    have hsub : ({i,j} : Finset I) ⊆ labelSites (usedWord a) l := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hj
    simpa [hne] using Finset.card_le_card hsub
  unfold collisionCount
  exact (Nat.choose_pos h2).trans_le (Finset.single_le_sum
    (f := fun l => (labelMultiplicity a l).choose 2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l))

end A1C9.VirtualCharacter
