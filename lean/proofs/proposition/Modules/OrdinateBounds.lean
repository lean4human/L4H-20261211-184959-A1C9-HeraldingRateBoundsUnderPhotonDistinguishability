import FrobeniusDerivative

open scoped BigOperators

namespace A1C9.VirtualCharacter

private theorem sample_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (y : ℝ)
    (ht : (∑ i ∈ s, a i) = 1) :
    (∑ i ∈ s, a i/y) = 1/y := by rw [← Finset.sum_div, ht]

theorem actual_leg_dominates {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) {i : ι} (hi : i ∈ s) (hib : i ∈ B)
    (ha : ∀ j ∈ s, 0 ≤ a j) (ht : (∑ j ∈ s, a j) = 1)
    {y : ℝ} (hy : 1/2 ≤ y) (hq : y < a i) :
    1-2*a i*(1-a i)/y ≤
      (∏ j ∈ s, countFactor B (fun j => a j / y) j).one * y := by
  have hy0 : 0 < y := by linarith
  have hT : (∑ j ∈ s.erase i, a j) = 1-a i := by
    linarith only [Finset.sum_erase_add s a hi, ht]
  have hsum : (∑ j ∈ s.erase i, a j/y) = (1-a i)/y := by rw [← Finset.sum_div, hT]
  have hR0 : 0 ≤ (1-a i)/y := by rw [← hsum]; exact Finset.sum_nonneg (fun j hj =>
    div_nonneg (ha j (Finset.mem_of_mem_erase hj)) hy0.le)
  have hle (j : ι) (hj : j ∈ s.erase i) : a j/y ≤ 1 := by
    have hL := Finset.single_le_sum (f := fun j => a j/y)
      (fun k hk => div_nonneg (ha k (Finset.mem_of_mem_erase hk)) hy0.le) hj
    rw [hsum] at hL
    exact hL.trans ((div_le_one hy0).mpr (by linarith))
  let F := ∏ j ∈ s.erase i, countFactor B (fun j => a j/y) j
  have h := mixed_count_bounds (s.erase i) B (fun j => a j/y)
    (fun j hj => div_nonneg (ha j (Finset.mem_of_mem_erase hj)) hy0.le) (fun j hj _ => hle j hj)
  rw [hsum] at h
  have hZ : 1-(1-a i)/y ≤ F.zero := h.2.2.1
  have hO : F.one ≤ (1-a i)/y := h.2.2.2.2
  rw [← Finset.mul_prod_erase s (countFactor B (fun j => a j/y)) hi]
  simp only [countFactor, ite_eq_left hib, bernOneCount, oneCount_one_mul]
  change 1-2*a i*(1-a i)/y ≤ (a i/y*F.zero+(1-a i/y)*F.one)*y
  have hI : 0 ≤ a i/y := div_nonneg (ha i hi) hy0.le
  have hJ : 1-a i/y ≤ 0 := sub_nonpos.mpr ((one_le_div₀ hy0).mpr hq.le)
  have h1 := mul_le_mul_of_nonneg_left hZ hI
  have h2 := mul_le_mul_of_nonpos_left hO hJ
  have hh := mul_le_mul_of_nonneg_right (add_le_add h1 h2) hy0.le
  convert hh using 1
  field_simp [hy0.ne']
  ring

private theorem count_overweight_nonneg {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) {i : ι} (hi : i ∈ s) (hib : i ∈ B)
    (ha : ∀ j ∈ s, 0 ≤ a j) (ht : (∑ j ∈ s, a j) = 1)
    {y : ℝ} (hy : 1/2 ≤ y) (hq : y < a i) :
    0 ≤ (1/y)*(∏ j ∈ s, countFactor B (fun j => a j/y) j).one := by
  have hy0 : 0 < y := by linarith
  have hp := actual_leg_dominates s B a hi hib ha ht hy hq
  have hk : 0 ≤ 1-2*a i*(1-a i)/y := by
    apply sub_nonneg.mpr
    exact (div_le_iff₀ hy0).mpr (by nlinarith [sq_nonneg (a i-1/2)])
  have hF := nonneg_of_mul_nonneg_left (hk.trans hp) hy0
  exact mul_nonneg (by positivity) hF

theorem ordinate_derivative_nonneg {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) (hBs : B ⊆ s)
    (ha : ∀ j ∈ s, 0 ≤ a j) (ht : (∑ j ∈ s, a j) = 1)
    {y : ℝ} (hy : 1/2 ≤ y) :
    0 ≤ (1/y)*(∏ j ∈ s, countFactor B (fun j => a j/y) j).one := by
  have hy0 : 0 < y := by linarith
  by_cases h : ∃ i ∈ B, y < a i
  · obtain ⟨i,hi,hi'⟩ := h
    exact count_overweight_nonneg s B a (hBs hi) hi ha ht hy hi'
  · have hh (i : ι) (hi : i ∈ B) : a i/y ≤ 1 := (div_le_one hy0).mpr
      (le_of_not_gt (fun h' => h ⟨i,hi,h'⟩))
    exact mul_nonneg (by positivity)
      (mixed_count_bounds s B (fun i => a i/y)
        (fun i hi => div_nonneg (ha i hi) hy0.le) (fun i _ => hh i)).2.2.2.1

theorem ordinate_derivative_ge_row {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) (hBs : B ⊆ s)
    (ha : ∀ j ∈ s, 0 ≤ a j) (ht : (∑ j ∈ s, a j) = 1)
    {y : ℝ} (hy : 2/3 ≤ y) :
    ((1+y)^2)⁻¹ ≤ (1/y)*(∏ j ∈ s, countFactor B (fun j => a j/y) j).one := by
  have hy0 : 0 < y := by linarith
  by_cases h : ∃ i ∈ B, y < a i
  · obtain ⟨i,hi,hi'⟩ := h
    have hp := actual_leg_dominates s B a (hBs hi) hi ha ht (by linarith) hi'
    have hy1 : y ≤ 1 := by
      have hle := Finset.single_le_sum (f:=a) ha (hBs hi)
      linarith
    have hc : (1/4 : ℝ) ≤ 1-2*a i*(1-a i)/y := by
      have hk : 2*a i*(1-a i)/y ≤ 3/4 :=
        (div_le_iff₀ hy0).mpr (by nlinarith [sq_nonneg (a i-1/2)])
      linarith
    have hq : 0 ≤ (∏ j ∈ s, countFactor B (fun j => a j/y) j).one :=
      nonneg_of_mul_nonneg_left ((by norm_num : (0:ℝ) ≤ 1/4).trans (hc.trans hp)) hy0
    have hrow : ((1+y)^2)⁻¹*y ≤ (1/4 : ℝ) := by
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (1-y)])
    have h := hrow.trans (hc.trans hp)
    calc
      _ ≤ (∏ j ∈ s, countFactor B (fun j => a j/y) j).one := le_of_mul_le_mul_right h hy0
      _ ≤ _ := by
        have hw : 1 ≤ 1/y := (one_le_div₀ hy0).mpr hy1
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hw hq
  · have hb (i : ι) (hi : i ∈ B) : a i/y ≤ 1 :=
      (div_le_one hy0).mpr (le_of_not_gt (fun h' => h ⟨i,hi,h'⟩))
    have hna (i : ι) (hi : i ∈ s) : 0 ≤ a i/y := div_nonneg (ha i hi) hy0.le
    have hs := sample_sum s a y ht
    have hr : 1/y ≤ (3/2 : ℝ) := (div_le_iff₀ hy0).mpr (by linarith)
    have hr0 : 0 ≤ 1/y := by positivity
    have cg := mixed_or_all_geom s B (fun j => a j/y) hBs hna hb (by rw [hs]; exact hr)
    have hg := geom_count_ge_row s (fun j => a j/y) hna (by rw [hs]; exact hr)
    rw [hs] at hg
    have hfin : (geomOneCount (1/y)).one ≤
        (∏ j ∈ s, countFactor B (fun j => a j/y) j).one := by
      rcases cg with h1|h2
      · exact (geomOneCount_one_le_quarter hr0).trans ((by norm_num : (1/4:ℝ) ≤ 27/100).trans h1)
      · exact hg.trans h2
    have he : (1/y)*(geomOneCount (1/y)).one = ((1+y)^2)⁻¹ := by
      simp only [geomOneCount]
      have hh : 0 < 1+y := by linarith
      field_simp [hy0.ne', hh.ne']
      ring
    rw [← he]
    exact mul_le_mul_of_nonneg_left hfin hr0

end A1C9.VirtualCharacter
