import FactorialFunctional

namespace A1C9.VirtualCharacter

theorem factorialMoment_nonneg (n j c : ℕ) (hn : 0 < n) (hjc : j+c ≤ n) :
    0 ≤ factorialMoment (1 / (n : ℚ)) j c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
      rcases c with _ | c
      · simp
      rcases c with _ | c
      · rw [factorialMoment_sub, factorialMoment_zero, factorialMoment_zero, Nat.factorial_succ,
          Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hnq : (0 : ℚ) < n := by exact_mod_cast hn
        have hq : (j+1 : ℚ) ≤ n := by exact_mod_cast hjc
        have hp : 0 ≤ 1 - (j+1 : ℚ) / n := sub_nonneg.mpr ((div_le_one hnq).mpr hq)
        have hf : (0 : ℚ) ≤ j.factorial := by positivity
        convert mul_nonneg hp hf using 1
        ring
      · rw [factorialMoment_recurrence _ _ _ (Nat.succ_pos _), Nat.add_one_sub_one]
        apply add_nonneg
        · apply mul_nonneg _ (ih (c+1) (by omega) (by omega))
          have hnq : (0 : ℚ) < n := by exact_mod_cast hn
          have hq : (j : ℚ) + ((c+1 : ℕ) : ℚ) + 1 ≤ n := by exact_mod_cast hjc
          rw [mul_one_div]
          exact sub_nonneg.mpr ((div_le_one hnq).mpr hq)
        · exact mul_nonneg (by positivity) (ih c (by omega) (by omega))

theorem factorialMoment_le_factorial (n j c : ℕ) (hn : 0 < n) (hjc : j+c ≤ n) :
    factorialMoment (1 / (n : ℚ)) j c ≤ (j.factorial : ℚ) := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [factorialMoment_sub]
      exact (sub_le_self _ (mul_nonneg (by positivity)
        (factorialMoment_nonneg n (j+1) c hn (by omega)))).trans (ih (by omega))

theorem factorialMoment_derivative_le (n j c : ℕ) (hn : 0 < n)
    (hjc : j+(c+1) ≤ n) :
    ((n : ℚ) - (j+1)) * factorialMoment (1 / n) (j+1) c ≤
      (n : ℚ) * (j+1) * factorialMoment (1 / n) j (c+1) := by
  have hi := factorialMoment_succ_power (1 / (n : ℚ)) j c
  have hsub := factorialMoment_sub (1 / (n : ℚ)) j c
  have hnq : (0 : ℚ) < n := by exact_mod_cast hn
  have hA : (c : ℚ) * (1 / n) * factorialMoment (1 / n) (j+1) (c-1) ≥ 0 :=
    mul_nonneg (by positivity) (factorialMoment_nonneg n (j+1) (c-1) hn (by omega))
  have hcancel : (n : ℚ) * (j+1) * (1 / n) = j+1 := by
    field_simp
  rw [hsub, mul_sub, ← mul_assoc, hcancel, sub_mul]
  have hb : factorialMoment (1 / (n : ℚ)) (j+1) c ≤
      (j+1 : ℚ) * factorialMoment (1 / n) j c := by linarith
  linarith [mul_le_mul_of_nonneg_left hb hnq.le]

end A1C9.VirtualCharacter
