import UpperMomentBounds
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

theorem translatedMomentBracket_nonpos {L : Type} [Fintype L] [DecidableEq L]
    (n d : ℕ) (j c : L → ℕ) (hn : 2 < n) (hd : 2 ≤ d) (hdn : d ≤ n)
    (hcap : ∀ l, 2*j l ≤ d) (hsize : ∀ l, j l+c l ≤ n)
    (hcount : ∑ l, c l = n-d) :
    let q := 1 / (n : ℚ)
    (-(d : ℚ) * (∏ l, factorialMoment q (j l) (c l)) +
      ∑ l : L, q * (c l : ℚ) * factorialMoment q (j l+1) (c l-1) *
        ∏ w ∈ (Finset.univ : Finset L).erase l, factorialMoment q (j w) (c w)) ≤ 0 := by
  classical
  let q := 1 / (n : ℚ)
  let A l := factorialMoment q (j l) (c l)
  let B l := factorialMoment q (j l+1) (c l-1)
  let P := ∏ l, A l
  let T l := ∏ w ∈ (Finset.univ : Finset L).erase l, A w
  let V l := q * (c l : ℚ) * B l * T l
  let k := (n : ℚ) - (d : ℚ) / 2 - 1
  let h := (d : ℚ) / 2 + 1
  change -(d : ℚ) * P + ∑ l, V l ≤ 0
  have hn0 : 0 < n := by omega
  have hk : 0 < k := by
    dsimp [k]
    have hnq : (2 : ℚ) < n := by exact_mod_cast hn
    have hdnq : (d : ℚ) ≤ n := by exact_mod_cast hdn
    linarith
  have hA (l : L) : 0 ≤ A l := factorialMoment_nonneg n _ _ hn0 (hsize l)
  have hP : 0 ≤ P := Finset.prod_nonneg (fun l _ => hA l)
  have hlocal (l : L) : k * V l ≤ h * (c l : ℚ) * P := by
    have hj : (j l : ℚ) + 1 ≤ h := by
      dsimp [h]
      have hjq : 2*(j l : ℚ) ≤ d := by exact_mod_cast hcap l
      linarith
    have hj' : k ≤ (n : ℚ) - (j l+1) := by dsimp [k, h] at *; linarith
    by_cases hc : c l = 0
    · simp [V, hc]
    have hc' : c l - 1 + 1 = c l := by omega
    have hb : 0 ≤ B l := factorialMoment_nonneg n _ _ hn0 (by have := hsize l; omega)
    have hb' := factorialMoment_derivative_le n (j l) (c l-1) hn0
      (by rw [hc']; exact hsize l)
    rw [hc'] at hb'
    have h1 : k * B l ≤ (n : ℚ) * h * A l := calc
      _ ≤ ((n : ℚ) - (j l+1)) * B l := mul_le_mul_of_nonneg_right hj' hb
      _ ≤ (n : ℚ) * (j l+1) * A l := hb'
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hj (by positivity)) (hA l)
    have hT : 0 ≤ T l := Finset.prod_nonneg (fun w _ => hA w)
    have h2 := mul_le_mul_of_nonneg_right h1
      (show 0 ≤ q * (c l : ℚ) * T l from by positivity)
    have hp : A l * T l = P := Finset.mul_prod_erase _ _ (Finset.mem_univ l)
    have hq : (n : ℚ) * q = 1 := by
      have hnq : (0 : ℚ) < n := by exact_mod_cast hn0
      simp [q, hnq.ne']
    calc
      k * V l = (k * B l) * (q * (c l : ℚ) * T l) := by dsimp [V]; ring
      _ ≤ ((n : ℚ) * h * A l) * (q * (c l : ℚ) * T l) := h2
      _ = h * (c l : ℚ) * P := by
        calc
          _ = ((n : ℚ) * q) * (h * (c l : ℚ) * (A l * T l)) := by ring
          _ = _ := by rw [hq, hp, one_mul]
  have hs : k * (∑ l, V l) ≤ (h * ((n : ℚ) - d)) * P := by
    rw [Finset.mul_sum, ← Nat.cast_sub hdn, ← hcount, Nat.cast_sum,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum (fun l _ => hlocal l)
  have hm : h * ((n : ℚ) - d) ≤ k * d := by
    have hdq : (2 : ℚ) ≤ d := by exact_mod_cast hd
    dsimp [h, k]
    nlinarith [mul_nonneg (show (0 : ℚ) ≤ n by positivity) (sub_nonneg.mpr hdq)]
  have hf := hs.trans (mul_le_mul_of_nonneg_right hm hP)
  have ht := le_of_mul_le_mul_left (by simpa only [mul_assoc] using hf :
    k * (∑ l, V l) ≤ k * ((d : ℚ) * P)) hk
  linarith

end A1C9.VirtualCharacter
