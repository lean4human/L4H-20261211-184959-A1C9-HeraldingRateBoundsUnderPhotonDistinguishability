import GroupRange

open scoped BigOperators

namespace A1C9.VirtualCharacter


/-- Sharper signed derivative bound on [1/3,∞). At most two zero
coefficients can be negative; the first coefficient has at most the
combined contributions of those one or two factors. -/
theorem ordinateDerivative_ge_thirdImproved {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) {z : ℝ} (hz : 1/3 ≤ z)
    (hB : (∑ i ∈ ordinateLegs p, ordinateMean p i) ≤ 3/4) :
    (-3:ℝ) ≤ partitionOrdinateDerivative p z := by
  classical
  let S := ordinateSet p
  let B := ordinateLegs p
  let a := ordinateMean p
  let v (j : RowIndex n ⊕ RowIndex n) := a j/z
  let f := countFactor B v
  have hz0 : 0 < z := by linarith
  have hv (i) (_hi : i ∈ S) : 0 ≤ v i := div_nonneg (ordinateMean_nonneg p i) hz0.le
  have hu (i) (hi : i ∈ S) : 0 ≤ (f i).one ∧ (f i).one ≤ v i := by
    by_cases hb : i ∈ B
    · simp only [f,countFactor,ite_eq_left hb,bernOneCount]
      exact ⟨hv i hi,le_rfl⟩
    · simp only [f,countFactor,ite_eq_right hb,geomOneCount]
      have hx := hv i hi
      exact ⟨by positivity,div_le_self hx (one_le_pow₀ (by linarith))⟩
  have hzup (i) (hi : i ∈ S) (hl : i ∉ B ∨ a i ≤ z) :
      0 ≤ (f i).zero ∧ (f i).zero ≤ 1 := by
    have hx := hv i hi
    by_cases hb : i ∈ B
    · have ha : a i ≤ z := hl.resolve_left (not_not_intro hb)
      have hv1 : v i ≤ 1 := (div_le_one hz0).mpr ha
      simp only [f,countFactor,ite_eq_left hb,bernOneCount]
      exact ⟨by linarith,by linarith⟩
    · simp only [f,countFactor,ite_eq_right hb,geomOneCount]
      exact ⟨by positivity,div_le_self (by norm_num) (by linarith)⟩
  have hs : (∑ i ∈ S, a i) = 1 := ordinateMean_sum hn p
  have hsV : (∑ i ∈ S, v i) = 1/z := by
    dsimp [v]
    rw [← Finset.sum_div, hs]
  let T := S.filter fun i => i ∈ B ∧ z < a i
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hneg (i) (hi : i ∈ T) : (f i).zero = 1-v i ∧ (f i).one = v i := by
    have he := (Finset.mem_filter.mp hi).2
    simp only [f,countFactor,ite_eq_left he.1,bernOneCount,and_self]
  have hvT (i) (hi : i ∈ T) : 1 < v i :=
    (one_lt_div₀ hz0).mpr (Finset.mem_filter.mp hi).2.2
  have hnormal (i) (hi : i ∈ S \ T) : 0 ≤ (f i).zero ∧ (f i).zero ≤ 1 := by
    obtain ⟨his,hit⟩ := Finset.mem_sdiff.mp hi
    exact hzup i his (by
      by_cases hb : i ∈ B
      · exact Or.inr (le_of_not_gt (fun hz => hit (Finset.mem_filter.mpr ⟨his,hb,hz⟩)))
      · exact Or.inl hb)
  let C := ∏ i ∈ S \ T, f i
  have hC0 : 0 ≤ C.zero := by rw [count_zero_prod]; exact Finset.prod_nonneg (fun i hi => (hnormal i hi).1)
  have hC1 : C.zero ≤ 1 := by
    rw [count_zero_prod]
    exact Finset.prod_le_one₀ (fun i hi => (hnormal i hi).1) (fun i hi => (hnormal i hi).2)
  have hC : 0 ≤ C.one ∧ C.one ≤ ∑ i ∈ S \ T, v i := by
    unfold C
    rw [count_one_prod]
    constructor
    · exact Finset.sum_nonneg (fun i hi => mul_nonneg (hu i (Finset.mem_sdiff.mp hi).1).1
        (Finset.prod_nonneg (fun j hj => (hnormal j (Finset.mem_of_mem_erase hj)).1)))
    · apply Finset.sum_le_sum
      intro i hi
      have hp := Finset.prod_le_one₀ (s := (S \ T).erase i)
        (f := fun j => (f j).zero)
        (fun j hj => (hnormal j (Finset.mem_of_mem_erase hj)).1)
        (fun j hj => (hnormal j (Finset.mem_of_mem_erase hj)).2)
      exact (mul_le_of_le_one_right (hu i (Finset.mem_sdiff.mp hi).1).1 hp).trans (hu i (Finset.mem_sdiff.mp hi).1).2
  have hR : (∑ i ∈ S \ T,v i) + ∑ i ∈ T,v i = 1/z := by rw [Finset.sum_sdiff hTS,hsV]
  have hR0 : 0 ≤ ∑ i ∈ S \ T,v i :=
    Finset.sum_nonneg (fun i hi => hv i (Finset.mem_sdiff.mp hi).1)
  have hr : 1/z ≤ (3:ℝ) := (div_le_iff₀ hz0).mpr (by linarith)
  have hcard : T.card ≤ 2 := by
    by_cases ht : T.Nonempty
    · have hh := Finset.sum_lt_sum_of_nonempty ht (fun i hi => hvT i hi)
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hh
      have ht' : (T.card:ℝ) < 3 := by linarith
      exact_mod_cast (show (T.card:ℝ) ≤ 2 by
        have hn' : T.card < 3 := by exact_mod_cast ht'
        exact_mod_cast (show T.card ≤ 2 by omega))
    · simp [Finset.not_nonempty_iff_eq_empty.mp ht]
  change (-3:ℝ) ≤ (1/z)*(∏ i ∈ S, f i).one
  rw [← Finset.prod_sdiff hTS]
  change (-3:ℝ) ≤ (1/z)*(C*∏ i ∈ T,f i).one
  have hprod : (-1:ℝ) ≤ (C*∏ i ∈ T,f i).one := by
    rcases Nat.le.dest hcard with ⟨k,hk⟩
    have hk2 : k ≤ 2 := by omega
    interval_cases k
    · have hc : T.card = 2 := by omega
      obtain ⟨i,j,hij,he⟩ := Finset.card_eq_two.mp hc
      have hi : i ∈ T := by rw [he]; simp
      have hj : j ∈ T := by rw [he]; simp
      have vi := hvT i hi
      have vj := hvT j hj
      have hmem : T ⊆ B := fun _ hk => (Finset.mem_filter.mp hk).2.1
      have hsB := Finset.sum_le_sum_of_subset_of_nonneg hmem
        (fun k _ _ => div_nonneg (ordinateMean_nonneg p k) hz0.le) (f := v)
      have hBv : (∑ k ∈ B,v k) ≤ 9/4 := by
        dsimp only [v]
        rw [← Finset.sum_div]
        exact (div_le_iff₀ hz0).mpr (by linarith)
      have hsum : v i+v j ≤ 9/4 := by
        rw [he,Finset.sum_pair hij] at hsB
        exact hsB.trans hBv
      rw [he,Finset.prod_pair hij,oneCount_one_mul,oneCount_one_mul,oneCount_zero_mul,
        (hneg i hi).1,(hneg i hi).2,(hneg j hj).1,(hneg j hj).2]
      have h0 : 0 ≤ (1-v i)*(1-v j) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      have hd : v i-1 ≤ 1/4 ∧ v j-1 ≤ 1/4 := ⟨by linarith,by linarith⟩
      have h1 : -1 ≤ v i*(1-v j)+(1-v i)*v j := by
        have hm := mul_le_mul hd.1 hd.2 (by linarith) (by norm_num : (0:ℝ) ≤ 1/4)
        nlinarith only [hsum,hm]
      have h2 := mul_le_mul_of_nonneg_right h1 hC0
      have h3 := mul_nonneg hC.1 h0
      nlinarith only [h2,h3,hC1]
    · have hc : T.card = 1 := by omega
      obtain ⟨i,he⟩ := Finset.card_eq_one.mp hc
      have hi : i ∈ T := by rw [he]; simp
      have vi := hvT i hi
      rw [he,Finset.prod_singleton,oneCount_one_mul,(hneg i hi).1,(hneg i hi).2]
      rw [he,Finset.sum_singleton] at hR
      have hb := mul_le_mul_of_nonpos_right hC.2 (show 1-v i ≤ 0 by linarith)
      have hg : (-1:ℝ) ≤ (∑ j ∈ S \ T,v j)*(1-v i) := by
        have h : (∑ j ∈ S \ T,v j) ≤ 3-v i := by rw [he]; linarith
        have h' := mul_le_mul_of_nonpos_right h (show 1-v i ≤ 0 by linarith)
        nlinarith [sq_nonneg (v i-2)]
      exact le_trans hg (by linarith [mul_nonneg hC0 (hv i (hTS hi))])
    · have he : T = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [he,Finset.prod_empty,mul_one]
      linarith [hC.1]
  have hm := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 1/z by positivity)
  linarith only [hm,hr]

end A1C9.VirtualCharacter
