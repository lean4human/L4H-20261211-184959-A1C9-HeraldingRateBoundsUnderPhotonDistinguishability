import FactorialFunctional

namespace A1C9.VirtualCharacter

/-- Positivity under the parameter bound for the base factorial recurrence. -/
theorem factorialMoment_nonneg_of_budget (z : ℚ) (j c : ℕ)
    (hz : 0 ≤ z) (hc : ((j+c : ℕ) : ℚ)*z ≤ 1) :
    0 ≤ factorialMoment z j c := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    cases c with
    | zero => simp
    | succ c =>
      cases c with
      | zero =>
        rw [factorialMoment_sub, factorialMoment_zero, factorialMoment_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
        have h : (0 : ℚ) ≤ 1-((j : ℚ)+1)*z := by
          apply sub_nonneg.mpr
          exact_mod_cast hc
        convert mul_nonneg h (Nat.cast_nonneg j.factorial) using 1
        ring
      | succ c =>
        have hprev (b : ℕ) (hb : b ≤ c+1) : ((j+b : ℕ) : ℚ)*z ≤ 1 :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j+b ≤ j+(c+1+1) by omega)) hz).trans hc
        rw [factorialMoment_recurrence _ _ _ (Nat.succ_pos _), Nat.add_one_sub_one]
        apply add_nonneg
        · apply mul_nonneg _ (ih (c+1) (by omega) (hprev _ le_rfl))
          apply sub_nonneg.mpr
          exact_mod_cast hc
        · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hz)
            (ih c (by omega) (hprev _ (by omega)))

private theorem curvatureMoment_two_step (a b z y : ℚ) (hz : 0 ≤ z)
    (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b)
    (hz3 : 3*z ≤ 1) :
    0 ≤ (1-(3+y)*z)*a + y*z*b := by
  by_cases h : 0 ≤ 1-(3+y)*z
  · exact add_nonneg (mul_nonneg h ha) (mul_nonneg (mul_nonneg hy hz) hb)
  have hm := mul_le_mul_of_nonpos_left hab (le_of_not_ge h)
  linarith [mul_nonneg (sub_nonneg.mpr hz3) hb]

/-- The one extra moment needed after shifting the curvature polynomial. -/
theorem curvatureMoment_nonneg (z : ℚ) (c n : ℕ) (hn : 9 ≤ n)
    (hc : c ≤ n-2) (hz : 0 ≤ z) (hcap : ((n-1 : ℕ) : ℚ)*z ≤ 1) :
    0 ≤ factorialMoment z 2 c := by
  have hbudget (j k : ℕ) (h : j+k ≤ n-1) : ((j+k : ℕ) : ℚ)*z ≤ 1 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hz).trans hcap
  by_cases hc' : 2+c ≤ n-1
  · exact factorialMoment_nonneg_of_budget z 2 c hz (hbudget _ _ hc')
  have hprec : c = (c-1)+1 := by omega
  have h₁ : 0 ≤ factorialMoment z 2 (c-1) :=
    factorialMoment_nonneg_of_budget z 2 (c-1) hz (hbudget _ _ (by omega))
  have h₂ : 0 ≤ factorialMoment z 2 (c-2) :=
    factorialMoment_nonneg_of_budget z 2 (c-2) hz (hbudget _ _ (by omega))
  have h₃ : 0 ≤ factorialMoment z 3 (c-2) :=
    factorialMoment_nonneg_of_budget z 3 (c-2) hz (hbudget _ _ (by omega))
  have hrec := factorialMoment_recurrence z 2 (c-1) (by omega)
  have hrec' : factorialMoment z 2 c =
      (1-(2+((c-1 : ℕ) : ℚ)+1)*z)*factorialMoment z 2 (c-1) +
        ((c-1 : ℕ) : ℚ)*z*factorialMoment z 2 (c-2) := by
    rwa [← hprec, show c-1-1 = c-2 by omega] at hrec
  rw [hrec']
  have hz1 : (3 : ℚ)*z ≤ 1 := by
    simpa only [Nat.add_zero, Nat.cast_ofNat] using hbudget 3 0 (by omega)
  have hm : factorialMoment z 2 (c-1) ≤ factorialMoment z 2 (c-2) := by
    have h := factorialMoment_sub z 2 (c-2)
    rw [show c-2+1 = c-1 by omega] at h
    exact h.le.trans (sub_le_self _ (mul_nonneg hz h₃))
  have he : 3 + ((c-1 : ℕ) : ℚ) = 2 + ((c-1 : ℕ) : ℚ) + 1 := by ring
  rw [← he]
  exact curvatureMoment_two_step _ _ _ _ hz (Nat.cast_nonneg _) h₁ h₂ hm hz1

end A1C9.VirtualCharacter
