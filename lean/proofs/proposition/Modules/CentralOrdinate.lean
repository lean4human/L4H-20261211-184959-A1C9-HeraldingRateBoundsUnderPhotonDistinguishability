import OrdinateBounds

open scoped BigOperators

namespace A1C9.VirtualCharacter
theorem geom_group_merge_background {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b : ℝ) (C : OneCount) (c : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hC0 : 0 ≤ C.zero) (hC : C.one ≤ c*C.zero)
    (hr : b+c+(∑ i ∈ s, a i) ≤ 3/2) :
    (geomOneCount (b+∑ i ∈ s, a i)*C).one ≤
      ((geomOneCount b*(∏ i ∈ s, geomOneCount (a i)))*C).one := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | insert i s hi ih =>
    have hai := ha i (Finset.mem_insert_self _ _)
    have has (j : ι) (hj : j ∈ s) := ha j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi] at hr ⊢
    rw [Finset.prod_insert hi]
    have hs0 := Finset.sum_nonneg has
    let F := ∏ j ∈ s, geomOneCount (a j)
    let M := ∑ j ∈ s, a j
    have h0 := pure_count_odds s a has
    have hF : 0 ≤ F.zero := h0.1
    have hO : F.one ≤ M*F.zero := h0.2
    have hOC : (F*C).one ≤ (3/2-(b+a i))*(F*C).zero := by
      simp only [oneCount_one_mul, oneCount_zero_mul]
      have h1 := mul_le_mul_of_nonneg_right hO hC0
      have h2 := mul_le_mul_of_nonneg_left hC hF
      have h3 := mul_le_mul_of_nonneg_right (show M+c ≤ 3/2-(b+a i) by
        change b+c+(a i+M) ≤ 3/2 at hr
        linarith) (mul_nonneg hF hC0)
      nlinarith only [h1,h2,h3]
    have hbc : b+a i+c+M ≤ 3/2 := by change b+c+(a i+M) ≤ 3/2 at hr; linarith
    have hmerge := geomOneCount_merge hb hai (by linarith) (F*C)
      (mul_nonneg hF hC0) hOC
    have htail := ih (b+a i) has (add_nonneg hb hai) hbc
    rw [← add_assoc]
    exact htail.trans (by simpa only [mul_assoc] using hmerge)


/-- Collapse each of two disjoint groups of geometric variables to its sum. -/
theorem geom_count_ge_two_groups {ι : Type*} [DecidableEq ι]
    (s t : Finset ι) (a : ι → ℝ) (ht : t ⊆ s)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hr : (∑ i ∈ s, a i) ≤ 3/2) :
    (geomOneCount (∑ i ∈ t, a i)*geomOneCount (∑ i ∈ s \ t, a i)).one ≤
      (∏ i ∈ s, geomOneCount (a i)).one := by
  -- Use one extra zero factor in each group; it allows the same merge step
  -- to consume empty groups and makes the transposition of the groups explicit.
  classical
  let A := ∑ i ∈ t, a i
  let B := ∑ i ∈ s \ t, a i
  let P := ∏ i ∈ t, geomOneCount (a i)
  let Q := ∏ i ∈ s \ t, geomOneCount (a i)
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i hi => ha i (ht hi))
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i hi => ha i (Finset.mem_sdiff.mp hi).1)
  have hsum : B+A = ∑ i ∈ s, a i := Finset.sum_sdiff ht
  have hP := pure_count_odds t a (fun i hi => ha i (ht hi))
  -- The background lemma below generalizes geom_group_merge to a product
  -- whose total odds is at most its original mean.
  have hzero : geomOneCount 0 = 1 := by
    change OneCount.mk (1/(1+0)) (0/(1+0)^2) = OneCount.mk 1 0
    norm_num
  have hL := geom_group_merge t a 0 B (fun i hi => ha i (ht hi)) (by norm_num) hB
    (by dsimp [A] at hsum; linarith)
  have hR := geom_group_merge_background (s \ t) a 0 P A
    (fun i hi => ha i (Finset.mem_sdiff.mp hi).1) (by norm_num) hA hP.1 hP.2
    (by dsimp [B] at hsum; linarith)
  rw [← Finset.prod_sdiff ht]
  exact (by simpa [hzero, A] using hL : (geomOneCount A*geomOneCount B).one ≤
    (P*geomOneCount B).one).trans (by simpa [hzero, B, mul_comm] using hR)

theorem ordinate_derivative_central_of_split {ι : Type*} [DecidableEq ι]
    (s B t : Finset ι) (a : ι → ℝ) (hBs : B ⊆ s) (hts : t ⊆ s)
    (ha : ∀ j ∈ s, 0 ≤ a j) (ht : (∑ j ∈ s, a j) = 1)
    {y ε : ℝ} (hy : 3/4 ≤ y) (hy' : y ≤ 81/64)
    (hε : 0 ≤ ε) (hεmax : ε ≤ 3/16)
    (hA : ε ≤ ∑ j ∈ t, a j) (hB : (∑ j ∈ t, a j) ≤ 1-ε) :
    ((1+y)^2)⁻¹ + ε*(1-ε)/10 ≤
      (1/y)*(∏ j ∈ s, countFactor B (fun j => a j/y) j).one := by
  have hy0 : 0 < y := by linarith
  let r : ℝ := 1/y
  let v := ∑ j ∈ t, a j
  have hr0 : 64/81 ≤ r := (le_div_iff₀ hy0).mpr (by linarith)
  have hr1 : r ≤ 4/3 := (div_le_iff₀ hy0).mpr (by linarith)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hv : 0 ≤ v := hε.trans hA
  have hv1 : v ≤ 1 := by change v ≤ 1-ε at hB; linarith
  have hmargin : ε*(1-ε) ≤ v*(1-v) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr (show ε ≤ v from hA))
      (sub_nonneg.mpr (show v ≤ 1-ε from hB))]
  have hquarter : ε*(1-ε) ≤ 39/256 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hεmax) (show 0 ≤ 13/16-ε by linarith)]
  by_cases hover : ∃ i ∈ B, y < a i
  · obtain ⟨i,hi,hiy⟩ := hover
    have hp := actual_leg_dominates s B a (hBs hi) hi ha ht (by linarith) hiy
    have hy1 : y ≤ 1 := by
      have hle := Finset.single_le_sum (f:=a) ha (hBs hi)
      linarith
    have hk : 1/3 ≤ 1-2*a i*(1-a i)/y := by
      have hh : 2*a i*(1-a i)/y ≤ (2/3 : ℝ) :=
        (div_le_iff₀ hy0).mpr (by nlinarith [sq_nonneg (a i-1/2)])
      linarith
    have hrow : ((1+y)^2)⁻¹*y^2 ≤ (1/4 : ℝ) := by
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ (by positivity)).mpr (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hy1) (show 0 ≤ 1+3*y by positivity)])
    have hM : (1/y)*(∏ j ∈ s, countFactor B (fun j => a j/y) j).one * y^2 =
        (∏ j ∈ s, countFactor B (fun j => a j/y) j).one * y := by
      field_simp [hy0.ne']
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos hy0)
    rw [hM, add_mul]
    have hεy : ε*(1-ε)/10*y^2 ≤ (1/40 : ℝ) :=
      ((mul_le_of_le_one_right (div_nonneg (mul_nonneg hε (by linarith)) (by norm_num))
        (by simpa only [one_pow] using (sq_le_sq₀ hy0.le (by norm_num)).2 hy1)).trans (by linarith))
    linarith only [hrow, hεy, hk, hp]
  · have hb (i : ι) (hi : i ∈ B) : a i/y ≤ 1 :=
      (div_le_one hy0).mpr (le_of_not_gt (fun h' => hover ⟨i,hi,h'⟩))
    have hna (i : ι) (hi : i ∈ s) : 0 ≤ a i/y := div_nonneg (ha i hi) hy0.le
    have hs : (∑ i ∈ s, a i/y) = r := by rw [← Finset.sum_div, ht]
    have hsum : (∑ j ∈ s \ t, a j) = 1-v := by
      linarith only [Finset.sum_sdiff (f:=a) hts, ht]
    have hr' : (∑ i ∈ s, a i/y) ≤ 3/2 := by rw [hs]; linarith
    have he : r*(geomOneCount r).one = ((1+y)^2)⁻¹ := by
      have hh : 0 < 1+y := by linarith
      simp only [r, geomOneCount]
      field_simp [hy0.ne', hh.ne']
      ring
    rw [← he]
    rcases mixed_or_all_geom s B (fun j => a j/y) hBs hna hb hr' with h | h
    · have h0 := geomOneCount_one_le_quarter hr
      have h1 := mul_le_mul_of_nonneg_left h hr
      have h2 := mul_le_mul_of_nonneg_left h0 hr
      have h3 := mul_le_mul_of_nonneg_right hr0 (by norm_num : (0:ℝ) ≤ 1/50)
      change r*(geomOneCount r).one+ε*(1-ε)/10 ≤ _
      linarith only [h1,h2,h3,hquarter]
    · have hgrp := geom_count_ge_two_groups s t (fun j => a j/y) hts hna hr'
      have hleft : (∑ j ∈ t, a j/y) = r*v := by rw [← Finset.sum_div]; dsimp [r,v]; ring
      have hright : (∑ j ∈ s \ t, a j/y) = r*(1-v) := by
        rw [← Finset.sum_div, hsum]
        dsimp [r]
        ring
      rw [hleft,hright] at hgrp
      have hwin := geomOneCount_pair_central hr0 hr1 hv hv1
      have hM := mul_le_mul_of_nonneg_left (hgrp.trans h) hr
      change r*(geomOneCount r).one+ε*(1-ε)/10 ≤ _
      linarith only [hwin,hM,hmargin]

end A1C9.VirtualCharacter
