import GroupCentral

open scoped BigOperators

namespace A1C9.VirtualCharacter


/-- Uniform signed remainder at 4 ≤ h ≤ 7, in units of exp(-n).
A diagram-independent bound suffices after the same scale is removed
from the Poisson part. -/
theorem groupCorrection_lower {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hd : (diagonalRows (partitionRows p)).card ≤ 7) :
    -((14*(n:ℝ)^7+2*n)*Real.exp (-(n:ℝ))) ≤ partitionCorrectionGap p := by
  classical
  let s := diagonalRows (partitionRows p)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n:ℝ)^(s.card-1) ≤ (n:ℝ)^6 := by
    apply pow_le_pow_right₀ h₁
    change s.card ≤ 7 at hd
    omega
  have hsum :
      |∑ i ∈ s, normalizedFrobeniusResidue p i*
          photonSignedCorrection n (rowArm (partitionRows p) i-1)| ≤
        14*(n:ℝ)^7*Real.exp (-(n:ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, (n:ℝ)^6*(2*n*Real.exp (-(n:ℝ))) := by
        apply Finset.sum_le_sum
        intro i hi
        have hb := hookPair_le_size p hi hi
        have hr : rowArm (partitionRows p) i-1 < n := by omega
        rw [abs_mul]
        exact mul_le_mul ((residue_abs_le hn p hi).trans hp)
          (correction_abs_le hn hr) (abs_nonneg _) (by positivity)
      _ = (s.card:ℝ)*((n:ℝ)^6*(2*n*Real.exp (-(n:ℝ)))) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ 7*((n:ℝ)^6*(2*n*Real.exp (-(n:ℝ)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
      _ = _ := by ring
  have hrow := correction_abs_le (n := n) (r := n-1) hn (by omega)
  have h := (abs_sub _ _).trans (add_le_add hsum hrow)
  unfold partitionCorrectionGap
  apply neg_le_of_abs_le
  exact h.trans_eq (by ring)

def groupPoissonFactor (n j : ℕ) : ℚ := (n:ℚ)^j/(j.factorial:ℚ)

def groupPoissonEnvelope (n j : ℕ) : ℚ :=
  if 2*n ≤ 3*j then
    if 3*n ≤ 4*j ∧ 64*j ≤ 79*n then 3/200 else 0
  else if n ≤ 2*j then -(4/9)
  else if n ≤ 3*j then -19
  else if n ≤ 8*j then -577
  else -(6001*(n:ℚ))

def groupPoissonCheck (n : ℕ) : Prop :=
  14*(n:ℚ)^7+2*n <
    ∑ j ∈ Finset.range (2*n+1), groupPoissonFactor n j*groupPoissonEnvelope n j

instance (n : ℕ) : Decidable (groupPoissonCheck n) :=
  inferInstanceAs (Decidable (_ < _ : Prop))

theorem forwardGap_ge_groupPoissonEnvelope {n : ℕ} (h32 : 32 ≤ n) (h63 : n ≤ 63)
    (p : Nat.Partition n) (h4 : 4 ≤ (diagonalRows (partitionRows p)).card)
    (h7 : (diagonalRows (partitionRows p)).card ≤ 7) (j : ℕ) :
    (groupPoissonEnvelope n j:ℝ) ≤ forwardGap p ((j:ℝ)/n) := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  unfold groupPoissonEnvelope
  split_ifs with hpos hwin hhalf hthird heighth
  · norm_num
    exact forwardGap_ge_groupCentral h32 h63 p h4
      ((le_div_iff₀ hn').mpr (by
        have h : (3:ℝ)*n ≤ 4*j := by exact_mod_cast hwin.1
        linarith only [h]))
      ((div_le_iff₀ hn').mpr (by
        have h : (64:ℝ)*j ≤ 79*n := by exact_mod_cast hwin.2
        linarith only [h]))
  · simp only [Rat.cast_zero]
    exact forwardGap_nonneg_two_thirds hn0 p ((le_div_iff₀ hn').mpr (by
      have h : (2:ℝ)*n ≤ 3*j := by exact_mod_cast hpos
      linarith only [h]))
  · norm_num
    exact forwardGap_ge_on_half hn0 p ((le_div_iff₀ hn').mpr (by
      have h : (n:ℝ) ≤ 2*j := by exact_mod_cast hhalf
      linarith only [h]))
  · norm_num
    exact forwardGap_ge_on_third hn0 p ((le_div_iff₀ hn').mpr (by
      have h : (n:ℝ) ≤ 3*j := by exact_mod_cast hthird
      linarith only [h]))
  · norm_num
    exact forwardGap_ge_on_eighth hn0 p ((le_div_iff₀ hn').mpr (by
      have h : (n:ℝ) ≤ 8*j := by exact_mod_cast heighth
      linarith only [h]))
  · norm_num
    exact forwardGap_ge_smallBound hn0 h63 p h7 (by positivity)

private theorem groupEnvelope_support (n j : ℕ) (hj : j ∉ Finset.range (2*n+1)) :
    groupPoissonEnvelope n j = 0 := by
  have h := hj
  rw [Finset.mem_range] at h
  have hp : 2*n ≤ 3*j := by omega
  by_cases hn : n = 0
  · subst n
    have hj' : j ≠ 0 := by omega
    simp [groupPoissonEnvelope,hj']
  · have hneg : ¬(3*n ≤ 4*j ∧ 64*j ≤ 79*n) := by omega
    simp only [groupPoissonEnvelope,ite_eq_left hp,ite_eq_right hneg]

theorem partition_lower_of_groupPoissonCheck {n : ℕ} (h32 : 32 ≤ n) (h63 : n ≤ 63)
    (p : Nat.Partition n) (h4 : 4 ≤ (diagonalRows (partitionRows p)).card)
    (hc : groupPoissonCheck n) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  have hn : 0 < n := by omega
  have hd := diagonal_card_sq_le p
  have h7 : (diagonalRows (partitionRows p)).card ≤ 7 := by
    by_contra! h
    have hmul := Nat.mul_le_mul (show 8 ≤ (diagonalRows (partitionRows p)).card by omega)
      (show 8 ≤ (diagonalRows (partitionRows p)).card by omega)
    nlinarith only [hmul,hd,h63]
  let w (j : ℕ) : ℝ := poissonWeight n j * (groupPoissonEnvelope n j:ℝ)
  let D := Finset.range (2*n+1)
  have hw : HasSum w (∑ j ∈ D,w j) :=
    hasSum_sum_of_ne_finset_zero (s := D) (fun j hj => by
      unfold w
      rw [groupEnvelope_support n j hj,Rat.cast_zero,mul_zero])
  have hbound := Summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left
      (forwardGap_ge_groupPoissonEnvelope h32 h63 p h4 h7 j)
      (show 0 ≤ poissonWeight n j by unfold poissonWeight; positivity))
    hw.summable (poisson_forwardGap_summable hn p)
  rw [hw.tsum_eq] at hbound
  have hfinite :
      (∑ j ∈ D, w j) = Real.exp (-(n:ℝ))*
        (∑ j ∈ D, (groupPoissonFactor n j:ℝ)*(groupPoissonEnvelope n j:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [w,poissonWeight,groupPoissonFactor,mul_assoc]
  rw [hfinite] at hbound
  have hc' : 14*(n:ℝ)^7+2*n <
      ∑ j ∈ D, (groupPoissonFactor n j:ℝ)*(groupPoissonEnvelope n j:ℝ) := by
    unfold groupPoissonCheck at hc
    exact_mod_cast hc
  have he := mul_lt_mul_of_pos_left hc' (Real.exp_pos (-(n:ℝ)))
  have hcorr := groupCorrection_lower hn p h7
  have heq := partition_gap_eq_poisson hn p
  have hpos : 0 < (frobeniusScalar (partitionRows p):ℝ)-(photonPolynomial n n:ℝ) := by
    rw [heq]
    linarith only [he,hbound,hcorr]
  exact_mod_cast sub_pos.mp hpos

end A1C9.VirtualCharacter
