import FallingMoment

open scoped BigOperators

namespace A1C9.VirtualCharacter

theorem photonMoment_succ (n r : ℕ) :
    photonMoment n (r+1) = 1 - (r+1 : ℕ) / (n : ℚ) *
      (photonMoment n r + unweightedMoment n r) := by
  unfold photonMoment unweightedMoment
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.descFactorial_zero, Nat.cast_one, zero_add, mul_one,
    div_one, mul_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm 1]
  apply congrArg (· + 1)
  apply Finset.sum_congr rfl
  intro a _
  rw [Nat.succ_descFactorial_succ, Nat.cast_mul, pow_succ, pow_succ]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem photonPolynomial_positive {n : ℕ} (hn : 2 < n) :
    0 < photonPolynomial n n := by
  have hnQ : (3 : ℚ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  have hn0 : 0 < (n : ℚ) := by linarith
  let h : ℚ := 1/n
  have hh : 0 < h := by positivity
  have h1 : h ≤ 1/3 := (div_le_iff₀ hn0).mpr (by linarith)
  have hnorm : (n : ℚ)*h = 1 := by dsimp [h]; field_simp
  have hx (r : ℕ) (hr : r < n) :
      1/(1+((r:ℚ)+1)*h) ≤ unweightedMoment n r ∧ 0 < photonMoment n r := by
    induction r using Nat.twoStepInduction with
    | zero =>
        simp only [Nat.cast_zero, zero_add, one_mul, unweightedMoment_zero]
        refine ⟨(div_le_one (by positivity)).mpr (by linarith), ?_⟩
        norm_num [photonMoment]
    | one =>
        have hA : unweightedMoment n 1 = 1-h := by
          rw [show (1:ℕ) = 0+1 by rfl, unweightedMoment_succ]
          simp [h]
        have hM0 : photonMoment n 0 = 1 := by norm_num [photonMoment]
        have hM : photonMoment n 1 = 1-2*h := by
          rw [show (1:ℕ) = 0+1 by rfl, photonMoment_succ, hM0, unweightedMoment_zero]
          push_cast
          dsimp [h]
          ring
        refine ⟨?_, by rw [hM]; linarith⟩
        rw [hA]
        norm_num only [Nat.cast_one]
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith only [mul_nonneg hh.le (show 0 ≤ 1-2*h by linarith)]
    | more r ih _ =>
        obtain ⟨hA, hM⟩ := ih (by omega)
        let p : ℚ := ((r:ℚ)+1)*h
        let q : ℚ := p+h
        have hp : 0 < p := by positivity
        have hq : 0 < q := by positivity
        have hsum : q+h ≤ 1 := by
          have hrQ : (r:ℚ)+3 ≤ n := by exact_mod_cast (show r+3 ≤ n by omega)
          dsimp [q,p]
          nlinarith only [mul_le_mul_of_nonneg_right hrQ hh.le, hnorm]
        have hA2 : unweightedMoment n (r+2) = 1-q+p*q*unweightedMoment n r := by
          rw [show r+2 = r+1+1 by rfl, unweightedMoment_succ, unweightedMoment_succ]
          push_cast
          dsimp [p,q,h]
          ring
        have hM2 : photonMoment n (r+2) = 1-2*q+
            p*q*(photonMoment n r+2*unweightedMoment n r) := by
          rw [show r+2 = r+1+1 by rfl, photonMoment_succ, photonMoment_succ,
            unweightedMoment_succ]
          push_cast
          dsimp [p,q,h]
          ring
        have hA' : 1/(1+p) ≤ unweightedMoment n r := hA
        have hmul := mul_le_mul_of_nonneg_left hA' (mul_nonneg hp.le hq.le)
        constructor
        · rw [hA2]
          have he : 1-q+p*q*(1/(1+p)) = (1-h)/(1+p) := by
            dsimp [q]
            field_simp
            ring
          have hcomp : 1/(1+p+2*h) ≤ (1-h)/(1+p) := by
            apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
            have hm := mul_nonneg hh.le (show 0 ≤ 1-p-2*h by dsimp [q] at hsum; linarith)
            nlinarith only [hm]
          have hden : 1+((↑(r+2) : ℚ)+1)*h = 1+p+2*h := by push_cast; dsimp [p]; ring
          rw [hden]
          linarith only [hmul, he, hcomp]
        · rw [hM2]
          have he : 1-2*q+2*(p*q*(1/(1+p))) = (1-q-h)/(1+p) := by
            dsimp [q]
            field_simp
            ring
          have hrem : 0 ≤ (1-q-h)/(1+p) := div_nonneg (by linarith) (by positivity)
          have hpos := mul_pos (mul_pos hp hq) hM
          linarith only [hmul, he, hrem, hpos]
  have hn' : n-1+1 = n := by omega
  have he := photonPolynomial_succ_eq_moment n (n-1)
  rw [hn', div_self hn0.ne', one_mul] at he
  rw [he]
  exact (hx (n-1) (by omega)).2

end A1C9.VirtualCharacter
