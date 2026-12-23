import UpperAssembly
import DeficitConcentration

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

open A1C9

def smallBeta (n : ℕ) : ℚ := 3/((n : ℚ)^3*((n:ℚ)-3))

def smallTau (n : ℕ) : ℚ := if n = 7 then 252/823543 else 0

private theorem small_numeric_bound :
    ∀ n : Fin 9, ∀ d : Fin 9, (n.val = 7 ∨ n.val = 8) → 3 ≤ d.val → d.val ≤ n.val →
      Odd d.val →
      (1/(n.val:ℚ))^d.val * (d.val:ℚ)*((d.val/2).factorial:ℚ)^2 ≤
        smallBeta n.val * ((n.val-d.val : ℕ):ℚ) + smallTau n.val := by decide +kernel

theorem small_odd_budget {I : Type} [Fintype I] [AddCommGroup I]
    (a : I → ℕ) (g : I) (hn : Fintype.card I = 7 ∨ Fintype.card I = 8)
    (ho : Odd (deficitCount a g)) :
    (inverseSize I)^(deficitCount a g) * (deficitCount a g : ℚ) *
      (∏ l, ((labelDeficit a g l).factorial : ℚ)) ≤
        smallBeta (Fintype.card I) * (agreementCount a g : ℚ) +
          smallTau (Fintype.card I) := by
  let n := Fintype.card I
  let d := deficitCount a g
  have hdn : d ≤ n := deficitCount_le_card a g
  have hod : Odd d := ho
  obtain ⟨k,hk⟩ := hod
  have hd0 : 0 < d := by omega
  have hd2 : 2 ≤ d := deficitCount_two_le a g ((deficitCount_pos_iff a g).mp hd0)
  have hd3 : 3 ≤ d := by omega
  have hcap (l : ↥(usedLabels a)) : labelDeficit a g l ≤ k := by
    have h := labelDeficit_double_le a g l
    change 2 * labelDeficit a g l ≤ d at h
    omega
  have hprod : (∏ l, ((labelDeficit a g l).factorial : ℚ)) ≤ (k.factorial : ℚ)^2 := by
    exact_mod_cast oddDeficit_factorial_concentration k (labelDeficit a g) hcap hk
  have hk' : d/2 = k := by omega
  have H := small_numeric_bound ⟨n, by omega⟩ ⟨d, by omega⟩ hn hd3 hdn ho
  change (1/(n:ℚ))^d * (d:ℚ) * ((d/2).factorial:ℚ)^2 ≤
    smallBeta n * ((n-d : ℕ):ℚ) + smallTau n at H
  rw [hk'] at H
  rw [agreementCount_eq_card_sub_deficit]
  exact (mul_le_mul_of_nonneg_left hprod (by unfold inverseSize; positivity)).trans H

end A1C9.VirtualCharacter
