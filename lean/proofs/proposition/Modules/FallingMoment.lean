import PhotonPolynomials

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- The signed exponential moment with the factor t omitted. -/
def unweightedMoment (n r : ℕ) : ℚ :=
  ∑ a ∈ Finset.range (r + 1), (-1 : ℚ)^a * (r.descFactorial a : ℚ) / (n : ℚ)^a

@[simp] theorem unweightedMoment_zero (n : ℕ) : unweightedMoment n 0 = 1 := by
  simp [unweightedMoment]

theorem unweightedMoment_succ (n r : ℕ) :
    unweightedMoment n (r + 1) = 1 - ((r + 1 : ℕ) : ℚ) / n * unweightedMoment n r := by
  unfold unweightedMoment
  rw [Finset.sum_range_succ', Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one, div_one]
  rw [add_comm 1]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.succ_descFactorial_succ, Nat.cast_mul, pow_succ, pow_succ]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The two rational moments differ by the next finite coefficient sum. -/
theorem photonMoment_eq_unweighted_difference {n : ℕ} (hn : 0 < n) (r : ℕ) :
    photonMoment n r = (n : ℚ) * (unweightedMoment n r - unweightedMoment n (r + 1)) := by
  have hpad : unweightedMoment n r = 1 +
      ∑ a ∈ Finset.range (r + 1), (-1 : ℚ)^(a+1) * (r.descFactorial (a+1) : ℚ) /
        (n : ℚ)^(a+1) := by
    have h := Finset.sum_range_succ'
      (fun a => (-1 : ℚ)^a * (r.descFactorial a : ℚ) / (n : ℚ)^a) (r + 1)
    rw [Finset.sum_range_succ, Nat.descFactorial_of_lt (Nat.lt_succ_self r),
      Nat.cast_zero, mul_zero, zero_div, add_zero] at h
    simpa [unweightedMoment, add_comm] using h
  have hs : unweightedMoment n (r+1) = 1 +
      ∑ a ∈ Finset.range (r + 1), (-1 : ℚ)^(a+1) * ((r+1).descFactorial (a+1) : ℚ) /
        (n : ℚ)^(a+1) := by
    unfold unweightedMoment
    rw [Finset.sum_range_succ']
    simp [add_comm]
  rw [hpad, hs, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  unfold photonMoment
  apply Finset.sum_congr rfl
  intro a ha
  have har : a ≤ r := by have := Finset.mem_range.mp ha; omega
  rw [Nat.descFactorial_succ, Nat.succ_descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub har, pow_succ, pow_succ]
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  push_cast
  ring

end A1C9.VirtualCharacter
