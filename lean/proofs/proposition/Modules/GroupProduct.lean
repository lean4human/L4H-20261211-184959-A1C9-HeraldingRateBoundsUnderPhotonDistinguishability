import PrefixAudit

open scoped BigOperators

namespace A1C9.VirtualCharacter


private theorem smallDim_pow_bound (n d : ℕ) (hn : n ≤ 63) (hd : d ≤ 7)
    (hd0 : 0 < d) : ((n:ℝ)/(d:ℝ))^d / (d.factorial:ℝ) ≤ 3000 := by
  have hn' : (n:ℝ) ≤ 63 := by exact_mod_cast hn
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd0
  refine (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hn' hd'.le) d)
    (by positivity)).trans ?_
  interval_cases d <;> norm_num [Nat.factorial]

theorem partitionFrobeniusAt_abs_le_small {n : ℕ} (hn : 0 < n) (hn63 : n ≤ 63)
    (p : Nat.Partition n) (hd7 : (diagonalRows (partitionRows p)).card ≤ 7) {y : ℝ} (hy : 0 ≤ y) :
    |partitionFrobeniusAt p y| ≤ 3000 := by
  classical
  let s := diagonalRows (partitionRows p)
  let t := s.filter fun i => (rowArm (partitionRows p) i : ℝ) < rowLeg (partitionRows p) i
  let d := t.card
  have ht : t ⊆ s := Finset.filter_subset _ _
  let A (i : RowIndex n) := (rowArm (partitionRows p) i:ℝ)
  let B (i : RowIndex n) := (rowLeg (partitionRows p) i:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf (i : RowIndex n) (hi : i ∈ s) :
    |(y-B i/n)/(y+A i/n)| ≤ if i ∈ t then B i/A i else 1 := by
    have hA : 0 < A i := by dsimp [A]; exact_mod_cast partition_arm_pos p hi
    have hB : 0 ≤ B i := by dsimp [B]; positivity
    have hd : 0 < y+A i/n := add_pos_of_nonneg_of_pos hy (div_pos hA hn')
    have hBn := div_nonneg hB hn'.le
    have hAn := div_pos hA hn'
    rw [abs_div, abs_of_pos hd]
    by_cases hit : i ∈ t
    · rw [ite_eq_left hit]
      have hBA : A i ≤ B i := (Finset.mem_filter.mp hit).2.le
      apply (div_le_iff₀ hd).mpr
      apply abs_le.mpr
      have h1 : 1 ≤ B i/A i := (one_le_div₀ hA).mpr hBA
      have h2 := mul_le_mul_of_nonneg_right h1 hy
      have he : B i/A i*(y+A i/n) = B i/A i*y+B i/n := by field_simp
      rw [he]
      constructor <;> linarith
    · rw [ite_eq_right hit, div_le_one hd]
      apply abs_le.mpr
      have hBA : B i ≤ A i := le_of_not_gt (fun h => hit (Finset.mem_filter.mpr ⟨hi,h⟩))
      constructor <;> linarith [div_le_div_of_nonneg_right hBA hn'.le]
  rw [partitionFrobeniusAt_eq_prod hn p, Finset.abs_prod]
  have hprod := Finset.prod_le_prod₀ (fun i hi => abs_nonneg ((y-B i/n)/(y+A i/n))) hf
  rw [← Finset.prod_filter] at hprod
  have hfilt : (s.filter fun i => i ∈ t) = t := by
    ext i
    exact ⟨fun hi => (Finset.mem_filter.mp hi).2, fun hi => Finset.mem_filter.mpr ⟨ht hi,hi⟩⟩
  rw [hfilt] at hprod
  refine hprod.trans ?_
  by_cases ht0 : t.Nonempty
  · have hpos : 0 < (d:ℝ) := by exact_mod_cast ht0.card_pos
    have hsum : (∑ i ∈ t, B i) ≤ n := by
      have h := (Finset.sum_le_sum_of_subset_of_nonneg ht (f := fun i => rowLeg (partitionRows p) i)
        (fun _ _ _ => Nat.zero_le _))
      have htotal := partition_diagonal_hook_sum p
      rw [Finset.sum_add_distrib] at htotal
      change (∑ i ∈ t, (rowLeg (partitionRows p) i:ℝ)) ≤ (n:ℝ)
      change (∑ i ∈ t, rowLeg (partitionRows p) i) ≤ ∑ i ∈ diagonalRows (partitionRows p), rowLeg (partitionRows p) i at h
      exact_mod_cast (show (∑ i ∈ t, rowLeg (partitionRows p) i) ≤ n by omega)
    have hnume : (∏ i ∈ t, B i) ≤ ((n:ℝ)/(d:ℝ))^d :=
      (prod_le_average_pow t B ht0 (fun _ _ => by dsimp [B]; positivity)).trans
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hsum hpos.le) d)
    have hden : ((d.factorial:ℕ):ℝ) ≤ ∏ i ∈ t, A i := by
      exact strictly_distinct_positive_product_ge_factorial t (rowArm (partitionRows p))
        (fun i hi => partition_arm_pos p (ht hi))
        (fun i hi j hj hij => (partition_arm_strictAntiOn p).injOn (ht hi) (ht hj) hij)
    have hF : 0 < (d.factorial:ℝ) := by positivity
    rw [Finset.prod_div_distrib]
    refine (div_le_div₀ (by positivity) hnume hF hden).trans ?_
    exact smallDim_pow_bound n d hn63 ((Finset.card_le_card ht).trans hd7) ht0.card_pos
  · have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht0
    rw [he, Finset.prod_empty]
    norm_num


theorem forwardGap_ge_smallBound {n : ℕ} (hn : 0 < n) (hn63 : n ≤ 63)
    (p : Nat.Partition n) (hd7 : (diagonalRows (partitionRows p)).card ≤ 7)
    {y : ℝ} (hy : 0 ≤ y) : -(6001*(n:ℝ)) ≤ forwardGap p y := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := partitionFrobeniusAt_abs_le_small hn hn63 p hd7 hy
  have h1 := partitionFrobeniusAt_abs_le_small hn hn63 p hd7
    (show 0 ≤ y+1/(n:ℝ) by positivity)
  have hf : -(6000*(n:ℝ)) ≤ partitionForwardDifference p y := by
    unfold partitionForwardDifference
    have h := mul_le_mul_of_nonneg_left
      (show (-6000:ℝ) ≤ partitionFrobeniusAt p (y+1/(n:ℝ)) - partitionFrobeniusAt p y by
        linarith only [le_of_abs_le h0, neg_le_of_abs_le h1]) hn'.le
    linarith only [h]
  have hrow : rowForwardDifference n y ≤ 1 := by
    unfold rowForwardDifference
    exact div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le
      (by linarith) (by linarith [show 0 ≤ 1/(n:ℝ) by positivity]))
  unfold forwardGap
  linarith only [hf,hrow,hn1]

end A1C9.VirtualCharacter
