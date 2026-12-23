import SmallGroupDerivative

open scoped BigOperators

namespace A1C9.VirtualCharacter


private theorem groupLegBudget {n : ℕ} (hn33 : 33 ≤ n) (hn37 : n ≤ 37)
    (p : Nat.Partition n) (h4 : 4 ≤ (diagonalRows (partitionRows p)).card) :
    (∑ i ∈ ordinateLegs p, ordinateMean p i) ≤ 3/4 := by
  have hn : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  let s := diagonalRows (partitionRows p)
  have hs : (∑ i ∈ s,rowArm (partitionRows p) i) +
      (∑ i ∈ s,rowLeg (partitionRows p) i) = n := by
    simpa only [Finset.sum_add_distrib] using partition_diagonal_hook_sum p
  have ha : 10 ≤ (∑ i ∈ s,rowArm (partitionRows p) i) := by
    have hp := partition_min_coordinate_budgets p
    obtain ⟨hp,_⟩ := hp
    have hsum : (partitionArmList p).sum = ∑ i ∈ s, rowArm (partitionRows p) i := by
      simp only [partitionArmList,List.sum_ofFn]
      rw [← Finset.sum_coe_sort s]
      exact (partitionDiagonalIndex p).toEquiv.sum_comp (fun i => rowArm (partitionRows p) i)
    rw [hsum] at hp
    change s.card*(s.card+1)/2 ≤ (∑ i ∈ s,rowArm (partitionRows p) i) at hp
    have hs4 : 4 ≤ s.card := h4
    have mul : 4*5 ≤ s.card*(s.card+1) := Nat.mul_le_mul hs4 (by omega)
    omega
  have hlegs : (∑ j ∈ s,rowLeg (partitionRows p) j)+10 ≤ n := by omega
  unfold ordinateLegs
  rw [Finset.sum_map]
  simp only [Function.Embedding.inl_apply,ordinateMean,Sum.elim_inl,legMean,← Finset.sum_div]
  apply (div_le_iff₀ hn').mpr
  have hs' : (∑ i ∈ s, (rowLeg (partitionRows p) i:ℝ)) ≤ (n:ℝ)-10 := by
    have ht : (∑ i ∈ s, (rowLeg (partitionRows p) i:ℝ))+10 ≤ n := by exact_mod_cast hlegs
    linarith
  have hn37' : (n:ℝ) ≤ 37 := by exact_mod_cast hn37
  linarith

/-- Full available central gain, including the last small rational margin. -/
theorem forwardGap_ge_groupCentralExact {n : ℕ} (hn : 32 ≤ n) (hn63 : n ≤ 63)
    (p : Nat.Partition n) (hd : 4 ≤ (diagonalRows (partitionRows p)).card)
    {y : ℝ} (hy : 3/4 ≤ y) (hyt : y ≤ 79/64) : (39/2560:ℝ) ≤ forwardGap p y := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hn32 : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hn63' : (n:ℝ) ≤ 63 := by exact_mod_cast hn63
  have hcap (i) (hi : i ∈ ordinateSet p) : ordinateMean p i ≤ 1-3/16 := by
    have ht := ordinateMean_cap_of_diagonal_count hn0 p hd i hi
    have he : (3/16:ℝ) ≤ 12/n := (le_div_iff₀ hn').mpr (by linarith)
    linarith only [ht,he]
  obtain ⟨t,ht,hA,hB⟩ := exists_balanced_subsum (ordinateSet p) (ordinateMean p)
    (ε := 3/16) (by norm_num) (by norm_num) (fun i _ => ordinateMean_nonneg p i)
    hcap (ordinateMean_sum hn0 p)
  apply forwardGap_of_derivative hn0 p (by linarith)
  intro z hz
  have hz0 : 3/4 ≤ z := hy.trans hz.1
  have hx : 1/(n:ℝ) ≤ 1/32 := (div_le_iff₀ hn').mpr (by linarith)
  have hz1 : z ≤ 81/64 := by linarith [hz.2]
  have hg := ordinate_derivative_central_of_split (ordinateSet p) (ordinateLegs p) t
    (ordinateMean p) (ordinateLegs_subset p) ht (fun i _ => ordinateMean_nonneg p i)
    (ordinateMean_sum hn0 p) hz0 hz1 (by norm_num : (0:ℝ) ≤ 3/16) le_rfl hA hB
  refine ⟨partitionOrdinateDerivative p z,partitionFrobeniusAt_hasDerivAt hn0 p (by linarith),?_⟩
  change ((1+z)^2)⁻¹+(3/16)*(1-3/16)/10 ≤ partitionOrdinateDerivative p z at hg
  linarith only [hg]

theorem forwardGap_ge_smallThird {n : ℕ} (hn33 : 33 ≤ n) (hn37 : n ≤ 37)
    (p : Nat.Partition n) (h4 : 4 ≤ (diagonalRows (partitionRows p)).card)
    {y : ℝ} (hy : 1/3 ≤ y) : (-57/16:ℝ) ≤ forwardGap p y := by
  have hn : 0 < n := by omega
  apply forwardGap_of_derivative hn p (by linarith)
  intro z hz
  have hz' : 1/3 ≤ z := hy.trans hz.1
  have hz0 : 0 < z := by linarith
  have h := ordinateDerivative_ge_thirdImproved hn p hz' (groupLegBudget hn33 hn37 p h4)
  have hrow : ((1+z)^2)⁻¹ ≤ (9/16:ℝ) := by
    rw [← one_div]
    apply (div_le_iff₀ (by positivity)).mpr
    have hb := (sq_le_sq₀ (show (0:ℝ) ≤ 4/3 by norm_num) (show 0 ≤ 1+z by linarith)).2
      (show (4/3:ℝ) ≤ 1+z by linarith)
    nlinarith only [hb]
  exact ⟨partitionOrdinateDerivative p z,partitionFrobeniusAt_hasDerivAt hn p hz0,
    by linarith only [h,hrow]⟩

-- Exact correction with the sharper integer Durfee cap.
theorem groupCorrection_lower_dim {n d : ℕ} (hn : 0 < n) (hd0 : 0 < d)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card ≤ d) :
    -((2*(d:ℝ)*(n:ℝ)^d+2*n)*Real.exp (-(n:ℝ))) ≤ partitionCorrectionGap p := by
  classical
  let s := diagonalRows (partitionRows p)
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (n:ℝ)^(s.card-1) ≤ (n:ℝ)^(d-1) :=
    pow_le_pow_right₀ h₁ (by change s.card ≤ d at hd; omega)
  have hsum :
      |∑ i ∈ s, normalizedFrobeniusResidue p i*
          photonSignedCorrection n (rowArm (partitionRows p) i-1)| ≤
        2*(d:ℝ)*(n:ℝ)^d*Real.exp (-(n:ℝ)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, (n:ℝ)^(d-1)*(2*n*Real.exp (-(n:ℝ))) := by
        apply Finset.sum_le_sum
        intro i hi
        have hb := hookPair_le_size p hi hi
        have hr : rowArm (partitionRows p) i-1 < n := by omega
        rw [abs_mul]
        exact mul_le_mul ((residue_abs_le hn p hi).trans hp)
          (correction_abs_le hn hr) (abs_nonneg _) (by positivity)
      _ = (s.card:ℝ)*((n:ℝ)^(d-1)*(2*n*Real.exp (-(n:ℝ)))) := by
        simp only [Finset.sum_const,nsmul_eq_mul]
      _ ≤ (d:ℝ)*((n:ℝ)^(d-1)*(2*n*Real.exp (-(n:ℝ)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hd) (by positivity)
      _ = _ := by
        rw [show (n:ℝ)^d = (n:ℝ)^(d-1)*(n:ℝ) by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
        ring
  have hrow := correction_abs_le (n := n) (r := n-1) hn (by omega)
  have h := (abs_sub _ _).trans (add_le_add hsum hrow)
  unfold partitionCorrectionGap
  apply neg_le_of_abs_le
  exact h.trans_eq (by ring)


def smallGroupDim (n : ℕ) : ℕ := if n < 36 then 5 else 6

theorem smallGroup_dimCap {n : ℕ} (hn37 : n ≤ 37) (p : Nat.Partition n) :
    (diagonalRows (partitionRows p)).card ≤ smallGroupDim n := by
  have h := diagonal_card_sq_le p
  unfold smallGroupDim
  split_ifs with hh
  · by_contra! h5
    have hm := Nat.mul_le_mul (show 6 ≤ (diagonalRows (partitionRows p)).card by omega)
      (show 6 ≤ (diagonalRows (partitionRows p)).card by omega)
    nlinarith only [h,hm,hh]
  · by_contra! h6
    have hm := Nat.mul_le_mul (show 7 ≤ (diagonalRows (partitionRows p)).card by omega)
      (show 7 ≤ (diagonalRows (partitionRows p)).card by omega)
    nlinarith only [h,hm,hn37]

def smallGroupEnvelope (n j : ℕ) : ℚ :=
  if 2*n ≤ 3*j then
    if 3*n ≤ 4*j ∧ 64*j ≤ 79*n then 39/2560 else 0
  else if n ≤ 2*j then -(4/9)
  else if n ≤ 3*j then -(57/16)
  else if n ≤ 8*j then -577
  else -(6001*(n:ℚ))

def smallGroupCheck (n : ℕ) : Prop :=
  2*(smallGroupDim n:ℚ)*(n:ℚ)^(smallGroupDim n)+2*n <
    ∑ j ∈ Finset.range (2*n+1), groupPoissonFactor n j*smallGroupEnvelope n j

instance (n : ℕ) : Decidable (smallGroupCheck n) :=
  inferInstanceAs (Decidable (_ < _ : Prop))

theorem forwardGap_ge_smallGroupEnvelope {n : ℕ} (h33 : 33 ≤ n) (h37 : n ≤ 37)
    (p : Nat.Partition n) (h4 : 4 ≤ (diagonalRows (partitionRows p)).card)
    (h7 : (diagonalRows (partitionRows p)).card ≤ 7) (j : ℕ) :
    (smallGroupEnvelope n j:ℝ) ≤ forwardGap p ((j:ℝ)/n) := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  unfold smallGroupEnvelope
  split_ifs with hpos hwin hhalf hthird heighth
  · norm_num
    exact forwardGap_ge_groupCentralExact (by omega) (by omega) p h4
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
  · have heq : (((-(57/16):ℚ):ℝ)) = (-57/16:ℝ) := by norm_num
    rw [heq]
    exact forwardGap_ge_smallThird h33 h37 p h4 (y := (j:ℝ)/n) ((le_div_iff₀ hn').mpr (by
      have h : (n:ℝ) ≤ 3*j := by exact_mod_cast hthird
      linarith only [h]))
  · norm_num
    exact forwardGap_ge_on_eighth hn0 p ((le_div_iff₀ hn').mpr (by
      have h : (n:ℝ) ≤ 8*j := by exact_mod_cast heighth
      linarith only [h]))
  · norm_num
    exact forwardGap_ge_smallBound hn0 (by omega) p h7 (by positivity)

private theorem groupEnvelope_support (n j : ℕ) (hj : j ∉ Finset.range (2*n+1)) :
    smallGroupEnvelope n j = 0 := by
  have h := hj
  rw [Finset.mem_range] at h
  have hp : 2*n ≤ 3*j := by omega
  by_cases hn : n = 0
  · subst n
    have hj' : j ≠ 0 := by omega
    simp [smallGroupEnvelope,hj']
  · have hneg : ¬(3*n ≤ 4*j ∧ 64*j ≤ 79*n) := by omega
    simp only [smallGroupEnvelope,ite_eq_left hp,ite_eq_right hneg]

theorem partition_lower_of_smallGroupCheck {n : ℕ} (h33 : 33 ≤ n) (h37 : n ≤ 37)
    (p : Nat.Partition n) (h4 : 4 ≤ (diagonalRows (partitionRows p)).card)
    (hc : smallGroupCheck n) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  have hn : 0 < n := by omega
  have hd := diagonal_card_sq_le p
  have h7 : (diagonalRows (partitionRows p)).card ≤ 7 := by
    by_contra! h
    have hmul := Nat.mul_le_mul (show 8 ≤ (diagonalRows (partitionRows p)).card by omega)
      (show 8 ≤ (diagonalRows (partitionRows p)).card by omega)
    nlinarith only [hmul,hd,h37]
  let w (j : ℕ) : ℝ := poissonWeight n j * (smallGroupEnvelope n j:ℝ)
  let D := Finset.range (2*n+1)
  have hw : HasSum w (∑ j ∈ D,w j) :=
    hasSum_sum_of_ne_finset_zero (s := D) (fun j hj => by
      unfold w
      rw [groupEnvelope_support n j hj,Rat.cast_zero,mul_zero])
  have hbound := Summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left
      (forwardGap_ge_smallGroupEnvelope h33 h37 p h4 h7 j)
      (show 0 ≤ poissonWeight n j by unfold poissonWeight; positivity))
    hw.summable (poisson_forwardGap_summable hn p)
  rw [hw.tsum_eq] at hbound
  have hfinite :
      (∑ j ∈ D, w j) = Real.exp (-(n:ℝ))*
        (∑ j ∈ D, (groupPoissonFactor n j:ℝ)*(smallGroupEnvelope n j:ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp [w,poissonWeight,groupPoissonFactor,mul_assoc]
  rw [hfinite] at hbound
  have hc' : 2*(smallGroupDim n:ℝ)*(n:ℝ)^(smallGroupDim n)+2*n <
      ∑ j ∈ D, (groupPoissonFactor n j:ℝ)*(smallGroupEnvelope n j:ℝ) := by
    unfold smallGroupCheck at hc
    exact_mod_cast hc
  have he := mul_lt_mul_of_pos_left hc' (Real.exp_pos (-(n:ℝ)))
  have hcorr := groupCorrection_lower_dim hn (d := smallGroupDim n) (by unfold smallGroupDim; split_ifs <;> decide) p
    (smallGroup_dimCap h37 p)
  have heq := partition_gap_eq_poisson hn p
  have hpos : 0 < (frobeniusScalar (partitionRows p):ℝ)-(photonPolynomial n n:ℝ) := by
    rw [heq]
    linarith only [he,hbound,hcorr]
  exact_mod_cast sub_pos.mp hpos

end A1C9.VirtualCharacter
