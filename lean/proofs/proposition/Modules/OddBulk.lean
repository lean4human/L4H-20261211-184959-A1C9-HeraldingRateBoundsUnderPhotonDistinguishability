import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace A1C9.VirtualCharacter

def upperBeta (n : ℕ) : ℚ := 3 / ((n : ℚ)^3 * ((n : ℚ)-3))

def oddBulkWeight (n k : ℕ) : ℚ :=
  (2*(k : ℚ)+1) * (k.factorial : ℚ)^2 /
    ((n : ℚ)^(2*k+1) * ((n : ℚ)-(2*(k : ℚ)+1)))

theorem upperBeta_nonneg (n : ℕ) (hn : 9 ≤ n) : 0 ≤ upperBeta n := by
  have hnq : (9 : ℚ) ≤ n := by exact_mod_cast hn
  unfold upperBeta
  exact div_nonneg (by norm_num) (mul_nonneg (by positivity) (by linarith))

private theorem oddBulkWeight_step (n k : ℕ) (hn : 9 ≤ n)
    (hk : 2 ≤ k) (hs : 2*(k+1)+1 < n) :
    oddBulkWeight n (k+1) ≤ oddBulkWeight n k := by
  have hnq : (9 : ℚ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℚ) < n := by linarith
  have hkq : (2 : ℚ) ≤ k := by exact_mod_cast hk
  have hs' : (2 : ℚ)*(k+1)+1+1 ≤ n := by
    exact_mod_cast (show 2*(k+1)+1+1 ≤ n by omega)
  let d : ℚ := 2*(k : ℚ)+1
  have hd : 5 ≤ d := by dsimp [d]; linarith
  have hd0 : 0 < d := by linarith
  have hden : 1 ≤ (n : ℚ)-d-2 := by dsimp [d]; linarith
  let A := (d+2)/d
  let B := ((k : ℚ)+1)/n
  let C := ((n : ℚ)-d)/((n : ℚ)-d-2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; exact div_nonneg (by linarith) (by linarith)
  have hC' : C ≤ 3 := by
    dsimp [C]
    apply (div_le_iff₀ (by linarith : 0 < (n : ℚ)-d-2)).2
    linarith
  have hratio : A * B^2 * C ≤ 1 := by
    by_cases hk₂ : k = 2
    · have ha : A = 7/5 := by norm_num [A, d, hk₂]
      have hb : B ≤ 1/3 := by
        dsimp [B]
        apply (div_le_iff₀ hn0).2
        simp only [hk₂, Nat.cast_ofNat]
        linarith
      have hc : C ≤ 2 := by
        dsimp [C]
        apply (div_le_iff₀ (by linarith : 0 < (n : ℚ)-d-2)).2
        norm_num [d, hk₂]
        linarith
      calc
        _ ≤ (7/5 : ℚ) * (1/3)^2 * 2 :=
          mul_le_mul (mul_le_mul ha.le (pow_le_pow_left₀ hB hb _) (sq_nonneg _) (by norm_num))
            hc hC (by positivity)
        _ ≤ _ := by norm_num
    · have hh : (3 : ℚ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      have ha : A ≤ 9/7 := by
        dsimp [A]
        apply (div_le_iff₀ hd0).2
        dsimp [d]
        linarith
      have hb : B ≤ 1/2 := by
        dsimp [B]
        apply (div_le_iff₀ hn0).2
        linarith
      calc
        _ ≤ (9/7 : ℚ) * (1/2)^2 * 3 :=
          mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ hB hb _) (sq_nonneg _) (by norm_num))
            hC' hC (by positivity)
        _ ≤ _ := by norm_num
  have hbase : 0 ≤ oddBulkWeight n k := by
    unfold oddBulkWeight
    apply div_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    change 0 ≤ (n : ℚ)-d
    linarith
  have he : oddBulkWeight n (k+1) = oddBulkWeight n k * (A * B^2 * C) := by
    have hpow : 2*(k+1)+1 = (2*k+1)+2 := by omega
    unfold oddBulkWeight A B C
    rw [hpow, pow_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hd' : d+2 = 2*((k : ℚ)+1)+1 := by dsimp [d]; ring
    rw [← hd']
    change (d+2)*(((k : ℚ)+1)*(k.factorial : ℚ))^2 /
        (((n : ℚ)^(2*k+1)*(n : ℚ)^2)*((n : ℚ)-(d+2))) =
      d * (k.factorial : ℚ)^2 / ((n : ℚ)^(2*k+1)*((n : ℚ)-d)) *
        ((d+2)/d * (((k : ℚ)+1)/n)^2 * (((n : ℚ)-d)/((n : ℚ)-d-2)))
    have hn₁ : 0 < (n : ℚ)-d := by linarith
    have hn₂ : 0 < (n : ℚ)-(d+2) := by linarith
    have hn₃ : 0 < (n : ℚ)-d-2 := by linarith
    field_simp [hn0.ne', hd0.ne', hn₁.ne', hn₂.ne', hn₃.ne']
    ring
  rw [he]
  exact mul_le_of_le_one_right hbase hratio

theorem oddBulkWeight_le_beta (n k : ℕ) (hn : 9 ≤ n)
    (hk : 1 ≤ k) (hs : 2*k+1 < n) :
    oddBulkWeight n k ≤ upperBeta n := by
  induction k with
  | zero => omega
  | succ k ih =>
      rcases k with _ | k
      · norm_num [oddBulkWeight, upperBeta, Nat.factorial]
      rcases k with _ | k
      · have hnq : (9 : ℚ) ≤ n := by exact_mod_cast hn
        have hn0 : (0 : ℚ) < n := by linarith
        have h3 : 0 < (n : ℚ)-3 := by linarith
        have h5 : 0 < (n : ℚ)-5 := by linarith
        norm_num [oddBulkWeight, upperBeta, Nat.factorial]
        apply (div_le_div_iff₀ (mul_pos (pow_pos hn0 _) h5)
          (mul_pos (pow_pos hn0 _) h3)).2
        have hsmall : 20*((n : ℚ)-3) ≤ 3*(n : ℚ)^2*((n : ℚ)-5) := by
          have h1 : 20*((n : ℚ)-3) ≤ 40*((n : ℚ)-5) := by linarith
          have h2 : (40 : ℚ) ≤ 3*(n : ℚ)^2 := by nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_right h2 h5.le)
        calc
          _ = (n : ℚ)^3 * (20*((n : ℚ)-3)) := by ring
          _ ≤ (n : ℚ)^3 * (3*(n : ℚ)^2*((n : ℚ)-5)) :=
            mul_le_mul_of_nonneg_left hsmall (by positivity)
          _ = _ := by ring
      · exact (oddBulkWeight_step n (k+1+1) hn (by omega) hs).trans
          (ih (by omega) (by omega))

end A1C9.VirtualCharacter
