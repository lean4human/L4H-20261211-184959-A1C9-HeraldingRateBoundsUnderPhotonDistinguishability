import OddBulk

namespace A1C9.VirtualCharacter

def upperTau (n : ℕ) : ℚ :=
  if Odd n then (n : ℚ) * ((n/2).factorial : ℚ)^2 / (n : ℚ)^n else 0

theorem upperTau_nonneg (n : ℕ) : 0 ≤ upperTau n := by
  unfold upperTau
  split <;> positivity

/-- The full-deficit budget after multiplication by n³. -/
def scaledOddTail (k : ℕ) : ℚ :=
  (k.factorial : ℚ)^2 / ((2*k+1 : ℕ) : ℚ)^(2*k+1-4)

private theorem scaledOddTail_step (k : ℕ) (hk : 2 ≤ k) :
    scaledOddTail (k+1) ≤ scaledOddTail k := by
  let m := 2*k+1
  let n := 2*(k+1)+1
  have hn : n = m+2 := by dsimp [n, m]; omega
  have hp : n-4 = (m-4)+2 := by dsimp [n,m]; omega
  have hm0 : (0 : ℚ) < m := by dsimp [m]; positivity
  have hn0 : (0 : ℚ) < n := by dsimp [n]; positivity
  have hmn : (m : ℚ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have hkn : (k+1 : ℚ) ≤ n := by dsimp [n]; push_cast; linarith
  change (((k+1).factorial : ℕ) : ℚ)^2 / (n : ℚ)^(n-4) ≤
    (k.factorial : ℚ)^2 / (m : ℚ)^(m-4)
  rw [hp, pow_add, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  apply (div_le_div_iff₀ (mul_pos (pow_pos hn0 _) (sq_pos_of_pos hn0))
    (pow_pos hm0 _)).2
  have hprod : ((k+1 : ℚ)^2) * (m : ℚ)^(m-4) ≤ ((n : ℚ)^2) * (n : ℚ)^(m-4) :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hkn _) (pow_le_pow_left₀ hm0.le hmn _)
      (pow_nonneg hm0.le _) (sq_nonneg _)
  calc
    _ = (k.factorial : ℚ)^2 * (((k+1 : ℚ)^2) * (m : ℚ)^(m-4)) := by ring
    _ ≤ (k.factorial : ℚ)^2 * (((n : ℚ)^2) * (n : ℚ)^(m-4)) :=
      mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
    _ = _ := by ring

theorem scaledOddTail_le_of_five_le (k : ℕ) (hk : 5 ≤ k) :
    scaledOddTail k ≤ 1/1000 := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases he : k+1 = 5
    · rw [he]
      norm_num [scaledOddTail, Nat.factorial]
    · exact (scaledOddTail_step k (by omega)).trans (ih (by omega))

theorem upperTau_scaled_odd (n : ℕ) (hn : 9 ≤ n) (ho : Odd n) :
    (n : ℚ)^3 * upperTau n = scaledOddTail (n/2) := by
  obtain ⟨k, hk⟩ := ho
  have hn' : n = 2*k+1 := by omega
  have hd : n/2 = k := by omega
  have hp : (n : ℚ)^n = (n : ℚ)^(n-4) * (n : ℚ)^4 := by
    rw [← pow_add, show n-4+4 = n by omega]
  have hn0 : (0 : ℚ) < n := by positivity
  have ho' : Odd n := ⟨k, hk⟩
  unfold upperTau scaledOddTail
  rw [ite_eq_left ho', hd, ← hn', hp]
  field_simp

theorem upperTau_scaled_le (n : ℕ) (hn : 11 ≤ n) :
    (n : ℚ)^3 * upperTau n ≤ 1/1000 := by
  by_cases ho : Odd n
  · rw [upperTau_scaled_odd n (by omega) ho]
    exact scaledOddTail_le_of_five_le _ (by omega)
  · norm_num [upperTau, ho]

theorem upperTau_at_nine : ((9:ℕ):ℚ)^3 * upperTau 9 = 576/59049 := by
  have h : Odd (9:ℕ) := ⟨4, rfl⟩
  rw [upperTau_scaled_odd 9 (by decide) h]
  norm_num [scaledOddTail, Nat.factorial]

end A1C9.VirtualCharacter
