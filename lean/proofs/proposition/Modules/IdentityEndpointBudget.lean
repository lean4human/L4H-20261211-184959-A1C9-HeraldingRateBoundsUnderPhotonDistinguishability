import OddTail
import Mathlib.Analysis.Complex.ExponentialBounds

namespace A1C9.VirtualCharacter

def upperIdentityValue (n : ℕ) : ℚ :=
  (1 - 1/(n : ℚ))^(n-1)

def upperDistinctCorrection (n : ℕ) : ℚ :=
  ((n-1 : ℕ) : ℚ) * (- (1/(n : ℚ)))^(n-1)

def upperGapCoeff (n : ℕ) : ℚ :=
  upperIdentityValue n / (4*((n : ℚ)-1)^2)

private theorem inv_three_le_identityValue (n : ℕ) (hn : 2 ≤ n) :
    (1/3 : ℚ) ≤ upperIdentityValue n := by
  have hr : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ)-1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  let k := n-1
  have hk : (k : ℝ) = (n : ℝ)-1 := by
    simp [k, Nat.cast_sub (show 1 ≤ n by omega)]
  have hb : (1 - 1/(n : ℝ)) * (1+1/((n : ℝ)-1)) = 1 := by
    field_simp
    ring
  have hp : (1+1/((n : ℝ)-1))^k ≤ 3 := calc
    _ ≤ (Real.exp (1/((n : ℝ)-1)))^k := by
      apply pow_le_pow_left₀ (by positivity)
      simpa only [add_comm] using Real.add_one_le_exp (1/((n : ℝ)-1))
    _ = Real.exp 1 := by
      rw [← Real.exp_nat_mul, hk, mul_one_div, div_self hn1.ne']
    _ ≤ 3 := Real.exp_one_lt_three.le
  have hpos : 0 ≤ 1 - 1/(n : ℝ) := sub_nonneg.mpr ((div_le_one₀ hn0).mpr (by linarith))
  have hm := mul_le_mul_of_nonneg_left hp (pow_nonneg hpos k)
  rw [← mul_pow, hb, one_pow] at hm
  have hf : (1/3 : ℝ) ≤ (1 - 1/(n : ℝ))^k := by linarith
  have he : ((upperIdentityValue n : ℚ) : ℝ) = (1 - 1/(n : ℝ))^k := by
    simp [upperIdentityValue, k]
  change (1/3 : ℚ) ≤ upperIdentityValue n
  apply (Rat.cast_le (K := ℝ)).mp
  rw [he]
  simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using hf

private theorem gap_scaled_ge (n : ℕ) (hn : 2 ≤ n) :
    (1/12 : ℚ) ≤ (n : ℚ)^2 * upperGapCoeff n := by
  have hnq : (2 : ℚ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℚ) < 4*((n : ℚ)-1)^2 :=
    mul_pos (by norm_num) (sq_pos_of_pos (by linarith))
  unfold upperGapCoeff
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hden).2
  have h := inv_three_le_identityValue n hn
  have hpow : ((n : ℚ)-1)^2 ≤ (n : ℚ)^2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (n : ℚ))]

private theorem bulk_scaled_eq (n : ℕ) (hn : 9 ≤ n) :
    (n : ℚ)^2 * (2*upperBeta n) = 6/((n : ℚ)*((n : ℚ)-3)) := by
  have hnq : (9 : ℚ) ≤ n := by exact_mod_cast hn
  have hn0 : (n : ℚ) ≠ 0  := by positivity
  have hn3 : (n : ℚ)-3 ≠ 0 := by linarith
  unfold upperBeta
  field_simp
  ring

private theorem correction_scaled_bound (n : ℕ) (hn : 11 ≤ n) :
    (n : ℚ)^3 * upperTau n - (n : ℚ)^2 * upperDistinctCorrection n ≤ 1/1000 := by
  by_cases ho : Odd n
  · have he : Even (n-1) := by
      obtain ⟨k, hk⟩ := ho
      exact ⟨k, by omega⟩
    have hc : 0 ≤ upperDistinctCorrection n :=
      mul_nonneg (Nat.cast_nonneg _) (he.pow_nonneg _)
    linarith [upperTau_scaled_le n hn, mul_nonneg (sq_nonneg (n : ℚ)) hc]
  · have hz : upperTau n = 0 := by simp [upperTau, ho]
    have hnq : (11 : ℚ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℚ) < n := by linarith
    have hk : ((n-1 : ℕ) : ℚ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    let q : ℚ := 1 / n
    have hq0 : 0 ≤ q  := by positivity
    have hq : q ≤ 1/10 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith
    have hp : q^(n-4) ≤ 1/1000 := by
      calc
        _ ≤ q^3 := pow_le_pow_of_le_one hq0 (hq.trans (by norm_num)) (by omega)
        _ ≤ (1/10:ℚ)^3 := pow_le_pow_left₀ hq0 hq 3
        _ = _ := by norm_num
    have he : (n : ℚ)^3 * q^(n-1) = q^(n-4) := by
      rw [show n-1 = n-4+3 by omega, pow_add]
      dsimp [q]
      rw [div_pow, one_pow]
      field_simp
    have h_abs : -upperDistinctCorrection n ≤ (n : ℚ) * q^(n-1) := calc
      _ ≤ |upperDistinctCorrection n| := neg_le_abs _
      _ = ((n-1 : ℕ) : ℚ) * q^(n-1) := by
        unfold upperDistinctCorrection
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg]
        exact congrArg (fun x : ℚ => ((n-1 : ℕ) : ℚ) * x^(n-1)) (abs_of_nonneg hq0)
      _ ≤ _ := mul_le_mul_of_nonneg_right hk (pow_nonneg hq0 _)
    rw [hz]
    calc
      _ = (n : ℚ)^2 * (-upperDistinctCorrection n) := by ring
      _ ≤ (n : ℚ)^2 * ((n : ℚ) * q^(n-1)) :=
        mul_le_mul_of_nonneg_left h_abs (sq_nonneg _)
      _ = q^(n-4) := by rw [← he]; ring
      _ ≤ _ := hp

/-- All rational budget comparisons, including the distinct correction at even order. -/
theorem upper_gap_pays_budgets (n : ℕ) (B : ℚ) (hn : 9 ≤ n) (hB : 1 ≤ B) :
    2*upperBeta n*B + (n : ℚ)*upperTau n ≤
      upperGapCoeff n * B + upperDistinctCorrection n := by
  have hn0 : (0 : ℚ) < n := by
    exact_mod_cast (show 0 < n by omega)
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hn0)
  have hb0 : 0 ≤ B := by linarith
  have hgoal {b e : ℚ}
      (hbulk : (n : ℚ)^2*(2*upperBeta n) ≤ b)
      (herror : (n : ℚ)^3 * upperTau n - (n : ℚ)^2 * upperDistinctCorrection n ≤ e)
      (he : 0 ≤ e) (hgap : b+e ≤ (n : ℚ)^2 * upperGapCoeff n) :
      (n : ℚ)^2 * (2*upperBeta n*B + n*upperTau n) ≤
        (n : ℚ)^2 * (upperGapCoeff n * B + upperDistinctCorrection n) := by
    have h₁ := mul_le_mul_of_nonneg_right hbulk hb0
    have h₂ := mul_le_mul_of_nonneg_left hB he
    have h₃ := mul_le_mul_of_nonneg_right hgap hb0
    linarith
  by_cases h₉ : n = 9
  · subst n
    have hodd : Odd (9 : ℕ) := ⟨4, rfl⟩
    refine hgoal (b := 1/9) (e := 576/59049) ?_ ?_ ?_ ?_
    · norm_num [upperBeta]
    · rw [upperTau_at_nine]
      norm_num [upperDistinctCorrection]
    · norm_num
    · norm_num [upperGapCoeff, upperIdentityValue]
  by_cases h₁₀ : n = 10
  · subst n
    have hnot : ¬ Odd (10 : ℕ) := by decide
    refine hgoal (b := 3/35) (e := 1/1000000) ?_ ?_ ?_ ?_
    · norm_num [upperBeta]
    · norm_num [upperTau, hnot, upperDistinctCorrection]
    · norm_num
    · norm_num [upperGapCoeff, upperIdentityValue]
  have h11 : 11 ≤ n := by omega
  have h11q : (11 : ℚ) ≤ n := by exact_mod_cast h11
  refine hgoal (b := 3/44) (e := 1/1000) ?_ ?_ ?_ ?_
  · rw [bulk_scaled_eq n hn]
    have hden : (0:ℚ) < (n:ℚ)*((n:ℚ)-3) := mul_pos hn0 (by linarith)
    apply (div_le_iff₀ hden).2
    have hprod : (88:ℚ) ≤ (n : ℚ)*((n : ℚ)-3) := by
      calc
        (88 : ℚ) = 11*8 := by norm_num
        _ ≤ _ := mul_le_mul h11q (show (8 : ℚ) ≤ (n : ℚ)-3 by linarith)
          (by norm_num) hn0.le
    linarith
  · exact correction_scaled_bound n h11
  · norm_num
  · exact (by norm_num : (3/44+1/1000 : ℚ) ≤ 1/12).trans (gap_scaled_ge n (by omega))

end A1C9.VirtualCharacter
