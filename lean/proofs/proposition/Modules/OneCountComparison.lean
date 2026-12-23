import OneCountZeroFloor

open scoped BigOperators

namespace A1C9.VirtualCharacter

theorem pure_count_odds {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    let F := ∏ i ∈ s, geomOneCount (a i)
    let T := ∑ i ∈ s, a i
    0 ≤ F.zero ∧ F.one ≤ T*F.zero := by
  classical
  have H (i : ι) (hi : i ∈ s) := factor_bounds (∅ : Finset ι) a i
    (ha i hi) (by simp)
  have ho (i : ι) (hi : i ∈ s) :
      (geomOneCount (a i)).one ≤ 1 * a i * (geomOneCount (a i)).zero := by
    have h : 0 < 1+a i := by linarith [ha i hi]
    simp only [geomOneCount, one_mul]
    have hh : (a i)/(1+a i)^2 = ((a i)/(1+a i))/(1+a i) := by
      field_simp [h.ne']
    rw [hh, mul_one_div]
    exact div_le_self (div_nonneg (ha i hi) h.le) (by linarith [ha i hi])
  have h := count_bounds s (fun i => geomOneCount (a i)) a (κ:=1) (by norm_num)
    ha (fun i hi => by simpa [countFactor] using (H i hi).1)
    (fun i hi => by simpa [countFactor] using (H i hi).2.1)
    (fun i hi => by simpa [countFactor] using (H i hi).2.2.1)
    (fun i hi => by simpa [countFactor] using (H i hi).2.2.2.1)
    (fun i hi => by simpa [countFactor] using (H i hi).2.2.2.2) ho
  exact ⟨h.1, by simpa only [one_mul] using h.2.2.2.2.2⟩

/-- Merge the factors in one group with a geometric background held fixed. -/
theorem geom_group_merge {ι : Type*} (s : Finset ι) (a : ι → ℝ) (b c : ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : b+c+(∑ i ∈ s, a i) ≤ 3/2) :
    (geomOneCount (b+∑ i ∈ s, a i)*geomOneCount c).one ≤
      ((geomOneCount b*(∏ i ∈ s, geomOneCount (a i)))*geomOneCount c).one := by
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
    have hC0 : 0 ≤ (geomOneCount c).zero := by unfold geomOneCount; positivity
    have hC : (geomOneCount c).one ≤ c*(geomOneCount c).zero := by
      have hh := (pure_count_odds ({()} : Finset Unit) (fun _ => c) (fun _ _ => hc)).2
      simpa using hh
    have hOC : (F*geomOneCount c).one ≤ (3/2-(b+a i))*(F*geomOneCount c).zero := by
      simp only [oneCount_one_mul, oneCount_zero_mul]
      have h1 := mul_le_mul_of_nonneg_right hO hC0
      have h2 := mul_le_mul_of_nonneg_left hC hF
      have h3 := mul_le_mul_of_nonneg_right (show M+c ≤ 3/2-(b+a i) by
        change b+c+(a i+M) ≤ 3/2 at hr
        linarith) (mul_nonneg hF hC0)
      nlinarith only [h1,h2,h3]
    have hbc : b+a i+c+M ≤ 3/2 := by change b+c+(a i+M) ≤ 3/2 at hr; linarith
    have hmerge := geomOneCount_merge hb hai (by linarith) (F*geomOneCount c)
      (mul_nonneg hF hC0) hOC
    have htail := ih (b+a i) has (add_nonneg hb hai) hbc
    rw [← add_assoc]
    exact htail.trans (by simpa only [mul_assoc] using hmerge)

/-- Either the current one coefficient is already large or replacing all
Bernoulli factors by geometrics only decreases it. The index weights are
unchanged, so the conclusion can be used with an arbitrary division into groups. -/
theorem mixed_or_all_geom {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) (hBs : B ⊆ s)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ B, a i ≤ 1)
    (hr : (∑ i ∈ s, a i) ≤ 3/2) :
    let M := (∏ i ∈ s, countFactor B a i).one
    (27/100 : ℝ) ≤ M ∨ (∏ i ∈ s, geomOneCount (a i)).one ≤ M := by
  classical
  induction B using Finset.strongInductionOn
  rename_i B ih
  by_cases he : B.Nonempty
  · let c := (B.image a).max' (he.image a)
    obtain ⟨k,hk,hkc⟩ := Finset.mem_image.mp (Finset.max'_mem (B.image a) (he.image a))
    let T := ∏ j ∈ s.erase k, countFactor B a j
    have hks := hBs hk
    have hka : 0 ≤ a k := ha k hks
    have hmax (j : ι) (hj : j ∈ B) : a j ≤ a k := by
      rw [hkc]
      exact Finset.le_max' (B.image a) _ (Finset.mem_image_of_mem a hj)
    have hop : (∑ j ∈ s.erase k, a j) = (∑ j ∈ s, a j)-a k := by
      linarith only [Finset.sum_erase_add s a hks]
    have hrem : (∑ j ∈ s.erase k, a j) ≤ 3/2-a k := by linarith
    have hdiag : (∏ j ∈ s, countFactor B a j) = bernOneCount (a k)*T := by
      rw [← Finset.mul_prod_erase s (countFactor B a) hks]
      simp only [countFactor, ite_eq_left hk, T]
    have hnew : (∏ j ∈ s, countFactor (B.erase k) a j) = geomOneCount (a k)*T := by
      rw [← Finset.mul_prod_erase s (countFactor (B.erase k) a) hks]
      rw [show countFactor (B.erase k) a k = geomOneCount (a k) by simp [countFactor]]
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      simp [countFactor, Finset.ne_of_mem_erase hj]
    by_cases h1 : a k = 1
    · left
      rw [hdiag, h1]
      have H := mixed_count_bounds (s.erase k) B a
        (fun j hj => ha j (Finset.mem_of_mem_erase hj)) (fun j _ hj => hb j hj)
      simp only [oneCount_one_mul, bernOneCount, one_mul, sub_self, zero_mul, add_zero]
      have hZ : 1 - (∑ j ∈ s.erase k, a j) ≤ T.zero := H.2.2.1
      change (27/100 : ℝ) ≤ T.zero
      linarith
    · have hlt : a k < 1 := lt_of_le_of_ne (hb k hk) h1
      by_cases hgood : (geomOneCount (a k)*T).one ≤ (bernOneCount (a k)*T).one
      · have hsub : B.erase k ⊆ s := fun j hj => hBs (Finset.mem_of_mem_erase hj)
        have hprev := ih (B.erase k) (Finset.erase_ssubset hk) hsub
          (fun j hj => hb j (Finset.mem_of_mem_erase hj))
        rw [hnew] at hprev
        rw [hdiag]
        exact hprev.imp (fun h => h.trans hgood) (fun h => h.trans hgood)
      · left
        have ha' (j : ι) (hj : j ∈ s.erase k) := ha j (Finset.mem_of_mem_erase hj)
        have hod := mixed_count_odds (s.erase k) B a hka hlt ha' (fun j _ => hmax j)
        have hz : 0 < T.zero := by
          rw [count_zero_prod]
          apply Finset.prod_pos
          intro j hj
          by_cases hb' : j ∈ B
          · simp only [countFactor, ite_eq_left hb', bernOneCount]
            linarith [hmax j hb']
          · simp only [countFactor, ite_eq_right hb', geomOneCount]
            have := ha' j hj
            positivity
        rw [hop] at hod
        have hfail := bernOneCount_failure T hka hlt hr hz hod (lt_of_not_ge hgood)
        have hfloor := mixed_zero_floor (s.erase k) B a hfail.1.le hlt ha'
          (fun j _ => hmax j) hrem
        rw [hdiag]
        change (27/200 : ℝ) ≤ T.zero/(1+a k) at hfloor
        linarith only [hfloor, hfail.2, show 2*T.zero/(1+a k) = 2*(T.zero/(1+a k)) by ring]
  · have h : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    right
    simp [h, countFactor]

theorem geom_count_ge_row {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hr : (∑ i ∈ s, a i) ≤ 3/2) :
    (geomOneCount (∑ i ∈ s, a i)).one ≤ (∏ i ∈ s, geomOneCount (a i)).one := by
  have h := geom_group_merge s a 0 0 ha (by norm_num) (by norm_num) (by simpa using hr)
  have h0 : geomOneCount 0 = 1 := by
    change OneCount.mk (1/(1+0)) (0/(1+0)^2) = OneCount.mk 1 0
    norm_num
  simpa [h0] using h

end A1C9.VirtualCharacter
