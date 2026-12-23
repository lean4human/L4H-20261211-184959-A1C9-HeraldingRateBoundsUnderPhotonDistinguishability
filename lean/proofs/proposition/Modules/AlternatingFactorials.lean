import CurvatureMoment

open scoped BigOperators Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

def alternatingFactorial (m : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (m+1), (-1 : ℚ)^i / (i.factorial : ℚ)

theorem alternatingFactorial_succ (m : ℕ) :
    alternatingFactorial (m+1) =
      alternatingFactorial m + (-1 : ℚ)^(m+1) / ((m+1).factorial : ℚ) := by
  unfold alternatingFactorial
  rw [Finset.sum_range_succ]

private theorem reciprocal_factorial_antitone : Antitone (fun m : ℕ => 1/(m.factorial : ℚ)) := by
  intro m n h
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.factorial_le h

private theorem alternating_even_antitone : Antitone (fun k => alternatingFactorial (2*k)) := by
  apply antitone_nat_of_succ_le
  intro k
  have he : (-1 : ℚ)^(2*k) = 1 :=
    (show Even (2*k) from ⟨k, by omega⟩).neg_one_pow
  have heq : 2*(k+1) = (2*k+1)+1 := by omega
  have hodd : (-1 : ℚ)^(2*k+1) = -1 := by rw [pow_succ, he, one_mul]
  have heven : (-1 : ℚ)^((2*k+1)+1) = 1 := by rw [pow_succ, hodd]; norm_num
  rw [heq, alternatingFactorial_succ (2*k+1), alternatingFactorial_succ (2*k),
    hodd, heven]
  have h := reciprocal_factorial_antitone (show 2*k+1 ≤ (2*k+1)+1 by omega)
  dsimp only at h
  simp only [neg_div] 
  linarith only [h]

private theorem alternating_odd_monotone : Monotone (fun k => alternatingFactorial (2*k+1)) := by
  apply monotone_nat_of_le_succ
  intro k
  have ho : (-1 : ℚ)^(2*k+1) = -1 :=
    (show Odd (2*k+1) from ⟨k, rfl⟩).neg_one_pow
  have heq : 2*(k+1)+1 = ((2*k+1)+1)+1 := by omega
  have heven : (-1 : ℚ)^((2*k+1)+1) = 1 := by rw [pow_succ, ho]; norm_num
  have hodd : (-1 : ℚ)^(((2*k+1)+1)+1) = -1 := by rw [pow_succ, heven, one_mul]
  rw [heq, alternatingFactorial_succ ((2*k+1)+1), alternatingFactorial_succ (2*k+1),
    heven, hodd]
  have h := reciprocal_factorial_antitone (show (2*k+1)+1 ≤ ((2*k+1)+1)+1 by omega)
  dsimp only at h
  simp only [neg_div] 
  linarith only [h]

private theorem alternating_odd_le_even (k : ℕ) :
    alternatingFactorial (2*k+1) ≤ alternatingFactorial (2*k) := by
  have ho : (-1 : ℚ)^(2*k+1) = -1 :=
    (show Odd (2*k+1) from ⟨k, rfl⟩).neg_one_pow
  rw [alternatingFactorial_succ, ho]
  have h : (-1:ℚ) / ((2*k+1).factorial : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)
  linarith only [h]

/-- A single sufficiently long odd truncation gives all the required signs. -/
theorem alternatingFactorial_certificate (c : ℕ) :
    ∃ r : ℚ, 0 ≤ r ∧ r ≤ 3/8 ∧
      ∀ m ≤ c+2, 0 ≤ (-1:ℚ)^m * (alternatingFactorial m-r) := by
  let k := c+2
  let r := alternatingFactorial (2*k+1)
  refine ⟨r, ?_, ?_, ?_⟩
  · have h := alternating_odd_monotone (Nat.zero_le k)
    change alternatingFactorial 1 ≤ r at h
    exact (by norm_num [alternatingFactorial, Finset.sum_range_succ] : 0 ≤ alternatingFactorial 1).trans h
  · have h := alternating_even_antitone (show 2 ≤ k by dsimp [k]; omega)
    exact (alternating_odd_le_even k).trans
      (h.trans (by norm_num [alternatingFactorial, Finset.sum_range_succ, Nat.factorial]))
  · intro m hm
    rcases Nat.even_or_odd m with h | h
    · obtain ⟨j, hj⟩ := h
      have hj' : m = 2*j := by omega
      rw [hj']
      have hp : (-1 : ℚ)^(2*j) = 1 :=
        (show Even (2*j) from ⟨j, by omega⟩).neg_one_pow
      rw [hp, one_mul]
      exact sub_nonneg.mpr ((alternating_odd_le_even k).trans
        (alternating_even_antitone (show j ≤ k by dsimp [k]; omega)))
    · obtain ⟨j, hj⟩ := h
      rw [hj, (show Odd (2*j+1) from ⟨j, rfl⟩).neg_one_pow, neg_one_mul]
      exact neg_nonneg.mpr (sub_nonpos.mpr
        (alternating_odd_monotone (show j ≤ k by dsimp [k]; omega)))

end A1C9.VirtualCharacter
