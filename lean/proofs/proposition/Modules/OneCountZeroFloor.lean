import OneCountAlgebra

open scoped BigOperators

namespace A1C9.VirtualCharacter

theorem factor_bounds {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (a : ι → ℝ) (i : ι)
    (ha : 0 ≤ a i) (hb : i ∈ B → a i ≤ 1) :
    let f := countFactor B a i
    0 ≤ f.zero ∧ f.zero ≤ 1 ∧ 1-a i ≤ f.zero ∧
      0 ≤ f.one ∧ f.one ≤ a i := by
  have hden : 0 < 1+a i := by linarith
  by_cases hi : i ∈ B
  · have h := hb hi
    simp only [countFactor, ite_eq_left hi, bernOneCount]
    exact ⟨by linarith, by linarith, le_rfl, ha, le_rfl⟩
  · simp only [countFactor, ite_eq_right hi, geomOneCount]
    refine ⟨by positivity, div_le_self (by norm_num) (by linarith), ?_,
      by positivity, div_le_self ha (by nlinarith [sq_nonneg (a i)])⟩
    exact (le_div_iff₀ hden).mpr (by nlinarith [sq_nonneg (a i)])

theorem mixed_count_bounds {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hb : ∀ i ∈ s, i ∈ B → a i ≤ 1) :
    let F := ∏ i ∈ s, countFactor B a i
    let T := ∑ i ∈ s, a i
    0 ≤ F.zero ∧ F.zero ≤ 1 ∧ 1-T ≤ F.zero ∧ 0 ≤ F.one ∧ F.one ≤ T := by
  -- With no finite odds cap at a certain Bernoulli, use the convolution
  -- estimate separately for the first five inequalities.
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have his (j : ι) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    obtain ⟨z0,z1,zu,o0,om⟩ := ih (fun j hj => ha j (his j hj))
      (fun j hj => hb j (his j hj))
    obtain ⟨Z0,Z1,ZU,O0,OM⟩ := factor_bounds B a i
      (ha i (Finset.mem_insert_self _ _)) (hb i (Finset.mem_insert_self _ _))
    dsimp only
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    simp only [oneCount_zero_mul, oneCount_one_mul]
    refine ⟨mul_nonneg Z0 z0, ((mul_le_of_le_one_left z0 Z1).trans z1), ?_,
      add_nonneg (mul_nonneg O0 z0) (mul_nonneg Z0 o0), ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.mpr Z1) (sub_nonneg.mpr z1)]
    · exact add_le_add ((mul_le_of_le_one_right O0 z1).trans OM)
        ((mul_le_of_le_one_left o0 Z1).trans om)

theorem mixed_count_odds {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, i ∈ B → a i ≤ b) :
    (1-b)*(∏ i ∈ s, countFactor B a i).one ≤
      (∑ i ∈ s, a i)*(∏ i ∈ s, countFactor B a i).zero := by
  have hb' : 0 < 1-b := sub_pos.mpr hb1
  have H (i : ι) (hi : i ∈ s) := factor_bounds B a i (ha i hi)
    (fun him => (hb i hi him).trans hb1.le)
  have ho (i : ι) (hi : i ∈ s) :
      (countFactor B a i).one ≤ (1/(1-b))*a i*(countFactor B a i).zero := by
    have hmean := ha i hi
    by_cases him : i ∈ B
    · simp only [countFactor, ite_eq_left him, bernOneCount]
      have hh := mul_le_mul_of_nonneg_left (hb i hi him) hmean
      have he : 1 / (1-b) * a i * (1-a i) = (a i*(1-a i))/(1-b) := by ring
      rw [he]
      exact (le_div_iff₀ hb').mpr (by nlinarith only [hh])
    · simp only [countFactor, ite_eq_right him, geomOneCount]
      have hden : 0 < 1+a i := by linarith
      have hh := mul_le_mul_of_nonneg_left (show 1-b ≤ 1+a i by linarith) hmean
      field_simp
      nlinarith
  have h := (count_bounds s (countFactor B a) a (κ := 1/(1-b)) (by positivity)
    ha (fun i hi => (H i hi).1) (fun i hi => (H i hi).2.1) (fun i hi => (H i hi).2.2.1)
    (fun i hi => (H i hi).2.2.2.1) (fun i hi => (H i hi).2.2.2.2) ho).2.2.2.2.2
  have h' := mul_le_mul_of_nonneg_left h hb'.le
  convert h' using 1
  field_simp

/-- A straight chord of log on [1-cap,1] bounds the zero coefficient.
The geometric case follows from log(1+x) ≤ x. -/
private theorem factor_log_lower {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (a : ι → ℝ) (i : ι) {cap : ℝ}
    (hcap0 : 0 < cap) (hcap1 : cap < 1)
    (ha : 0 ≤ a i) (hb : i ∈ B → a i ≤ cap) :
    0 < (countFactor B a i).zero ∧
      (a i/cap)*Real.log (1-cap) ≤ Real.log (countFactor B a i).zero := by
  have hc1 : 0 < 1-cap := sub_pos.mpr hcap1
  by_cases hi : i ∈ B
  · have h := hb hi
    simp only [countFactor, ite_eq_left hi, bernOneCount]
    refine ⟨by linarith, ?_⟩
    have ha0 : 0 ≤ a i/cap := div_nonneg ha hcap0.le
    have ha1 : a i/cap ≤ 1 := (div_le_one hcap0).mpr h
    have hc := strictConcaveOn_log_Ioi.concaveOn.2
      (show (1:ℝ)-cap ∈ Set.Ioi 0 from hc1) (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
      ha0 (sub_nonneg.mpr ha1) (show a i/cap+(1-a i/cap)=1 by ring)
    have he : (a i/cap)*(1-cap)+(1-a i/cap)*1 = 1-a i := by field_simp; ring
    simpa only [smul_eq_mul, Real.log_one, mul_zero, add_zero, he] using hc
  · simp only [countFactor, ite_eq_right hi, geomOneCount]
    have hden : 0 < 1+a i := by linarith
    refine ⟨by positivity, ?_⟩
    rw [Real.log_div one_ne_zero hden.ne', Real.log_one, zero_sub]
    have hL := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos hc1) (div_nonneg ha hcap0.le)
    have hR := Real.log_le_sub_one_of_pos hden
    have he : (a i/cap)*(1-cap-1) = -a i := by field_simp; ring
    rw [he] at hL
    linarith only [hL,hR]

/-- A checked rational inequality on the two endpoints of a cap interval
turns the logarithmic chord into a bound on the whole interval.
Here lo/60 ≤ b ≤ hi/60 and total mean ≤ 3/2−b. -/
theorem mixed_zero_floor_interval {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) {b : ℝ} (lo hi : ℕ)
    (hhi0 : 0 < hi) (hhi1 : hi < 60) (hlo : lo ≤ 90)
    (hb0 : 0 ≤ b) (hlo' : (lo : ℝ)/60 ≤ b) (hhi' : b ≤ (hi : ℝ)/60)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, i ∈ B → a i ≤ b)
    (ht : (∑ i ∈ s, a i) ≤ 3/2-b)
    (hguard : (((27/200 : ℝ)*(1+(hi : ℝ)/60))^hi) ≤
      (1-(hi : ℝ)/60)^(90-lo)) :
    (27/200 : ℝ) ≤ (∏ i ∈ s, countFactor B a i).zero/(1+b) := by
  let cap : ℝ := (hi : ℝ)/60
  let F := ∏ i ∈ s, countFactor B a i
  have hcap0 : 0 < cap := by dsimp [cap]; positivity
  have hhi'': (hi : ℝ) < 60 := by exact_mod_cast hhi1
  have hcap1 : cap < 1 := by dsimp [cap]; linarith
  have hc : 0 < 1-cap := sub_pos.mpr hcap1
  have H (i : ι) (hi : i ∈ s) := factor_log_lower B a i hcap0 hcap1 (ha i hi)
    (fun h => (hb i hi h).trans hhi')
  have hz : 0 < F.zero := by
    dsimp [F]
    rw [count_zero_prod]
    exact Finset.prod_pos (fun i hi => (H i hi).1)
  have hsum : ((∑ i ∈ s, a i)/cap)*Real.log (1-cap) ≤ Real.log F.zero := by
    dsimp [F]
    rw [count_zero_prod, Real.log_prod (fun i hi => (H i hi).1.ne'), Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_le_sum (fun i hi => (H i hi).2)
  have hT : (∑ i ∈ s, a i) ≤ (3/2 : ℝ) - (lo : ℝ)/60 := by linarith
  have hlogneg : Real.log (1-cap) ≤ 0 :=
    Real.log_nonpos hc.le (by linarith)
  have hL : ((3/2 - (lo : ℝ)/60)/cap)*Real.log (1-cap) ≤ Real.log F.zero :=
    (mul_le_mul_of_nonpos_right (div_le_div_of_nonneg_right hT hcap0.le) hlogneg).trans hsum
  have he : (hi : ℝ)*((3/2-(lo : ℝ)/60)/cap) = ((90-lo : ℕ) : ℝ) := by
    dsimp [cap]
    rw [Nat.cast_sub hlo]
    field_simp [show (hi : ℝ) ≠ 0 by positivity]
    ring
  have hp : (1-cap)^(90-lo) ≤ F.zero^hi := by
    apply (Real.log_le_log_iff (pow_pos hc _) (pow_pos hz _)).mp
    rw [Real.log_pow, Real.log_pow]
    have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ (hi : ℝ) by positivity)
    rwa [← mul_assoc, he] at h
  have hd : 0 < 1+b := by linarith
  apply (le_div_iff₀ hd).mpr
  have hh := le_of_pow_le_pow_left₀ hhi0.ne' hz.le (hguard.trans hp)
  exact (mul_le_mul_of_nonneg_left (show 1+b ≤ 1+cap by dsimp [cap]; linarith)
    (by norm_num : (0:ℝ) ≤ 27/200)).trans hh

/-- Zero mass in a failed largest-first replacement. Six rational chord
certificates and the union bound cover the entire possible range of b. -/
theorem mixed_zero_floor {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) {b : ℝ} (hb0 : 1/3 ≤ b) (hb1 : b < 1)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, i ∈ B → a i ≤ b)
    (ht : (∑ i ∈ s, a i) ≤ 3/2-b) :
    (27/200 : ℝ) ≤ (∏ i ∈ s, countFactor B a i).zero/(1+b) := by
  have hb' : 0 ≤ b := by linarith
  by_cases h29 : b ≤ 29/60
  · exact mixed_zero_floor_interval s B a 20 29 (by decide) (by decide) (by decide)
      hb' (by norm_num; linarith) (by norm_num; linarith) ha hb ht (by norm_num)
  by_cases h35 : b ≤ 35/60
  · exact mixed_zero_floor_interval s B a 29 35 (by decide) (by decide) (by decide)
      hb' (by norm_num; linarith) (by norm_num; linarith) ha hb ht (by norm_num)
  by_cases h39 : b ≤ 39/60
  · exact mixed_zero_floor_interval s B a 35 39 (by decide) (by decide) (by decide)
      hb' (by norm_num; linarith) (by norm_num; linarith) ha hb ht (by norm_num)
  by_cases h42 : b ≤ 42/60
  · exact mixed_zero_floor_interval s B a 39 42 (by decide) (by decide) (by decide)
      hb' (by norm_num; linarith) (by norm_num; linarith) ha hb ht (by norm_num)
  by_cases h44 : b ≤ 44/60
  · exact mixed_zero_floor_interval s B a 42 44 (by decide) (by decide) (by decide)
      hb' (by norm_num; linarith) (by norm_num; linarith) ha hb ht (by norm_num)
  by_cases h45 : b ≤ 45/60
  · exact mixed_zero_floor_interval s B a 44 45 (by decide) (by decide) (by decide)
      hb' (by norm_num; linarith) (by norm_num; linarith) ha hb ht (by norm_num)
  have h := (mixed_count_bounds s B a ha (fun i hi him => (hb i hi him).trans hb1.le)).2.2.1
  apply (le_div_iff₀ (by linarith : 0 < 1+b)).mpr
  linarith only [h,ht,lt_of_not_ge h45]

end A1C9.VirtualCharacter
