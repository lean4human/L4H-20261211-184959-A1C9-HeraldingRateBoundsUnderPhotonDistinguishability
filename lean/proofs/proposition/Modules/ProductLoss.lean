import FrozenOrdinate
import Mathlib.Analysis.MeanInequalities

open scoped BigOperators

namespace A1C9.VirtualCharacter

theorem prod_le_average_pow {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (hs : s.Nonempty) (ha : ∀ i ∈ s, 0 ≤ a i) :
    (∏ i ∈ s, a i) ≤ ((∑ i ∈ s, a i)/(s.card:ℝ))^s.card := by
  have hc : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
  have h := Real.geom_mean_le_arith_mean s (fun _ => (1:ℝ)) a
    (fun _ _ => by norm_num) (by simpa using hc) ha
  simp only [Real.rpow_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg ha) _) h s.card
  rwa [← Real.rpow_natCast, ← Real.rpow_mul (Finset.prod_nonneg ha),
    inv_mul_cancel₀ hc.ne', Real.rpow_one] at hh

private theorem ordinateFactor_large {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (a : ι → ℝ) (i : ι) {y : ℝ} (hy : 0 < y) (ha : 0 ≤ a i)
    (h : 1 < |ordinateFactor B a i y|) :
    i ∈ B ∧ 2*y < a i ∧ |ordinateFactor B a i y| = a i/y-1 := by
  have hu := div_nonneg ha hy.le
  by_cases hb : i ∈ B
  · have hs : 1-a i/y < -1 := by
      rw [ordinateFactor, ite_eq_left hb] at h
      by_contra! h'
      exact (not_lt_of_ge (abs_le.mpr ⟨h',by linarith⟩)) h
    refine ⟨hb, ?_, ?_⟩
    · have hh : 2 < a i/y := by linarith
      simpa only [mul_comm] using (lt_div_iff₀ hy).mp hh
    · rw [ordinateFactor, ite_eq_left hb, abs_of_nonpos (by linarith)]
      ring
  · have hh : |ordinateFactor B a i y| ≤ 1 := by
      rw [ordinateFactor, ite_eq_right hb, abs_of_nonneg (by positivity)]
      exact div_le_self (by norm_num) (by linarith)
    exact False.elim ((not_lt_of_ge hh) h)

/-- Sharp enough product bounds for every erased subproduct of the rational
factors. The only powers checked at the endpoints are degrees at most three. -/
theorem ordinateProduct_abs_le {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i)
    (hs : (∑ i ∈ s, a i) ≤ 1) {y : ℝ} (hy : 0 < y)
    (U C : ℝ) (hU : 1/y ≤ U) (hC : 1 ≤ C)
    (hpow : ∀ k : ℕ, 0 < k → (k:ℝ) < U/2 → (U/(k:ℝ)-1)^k ≤ C) :
    |∏ i ∈ s, ordinateFactor B a i y| ≤ C := by
  classical
  let f (i : ι) := ordinateFactor B a i y
  let t := s.filter fun i => 1 < |f i|
  have hts : t ⊆ s := Finset.filter_subset _ _
  have H (i : ι) (hi : i ∈ t) := ordinateFactor_large B a i hy (ha i (hts hi))
    (Finset.mem_filter.mp hi).2
  have hsmall : (∏ i ∈ s \ t, |f i|) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i hi => by
      obtain ⟨his,hit⟩ := Finset.mem_sdiff.mp hi
      exact le_of_not_gt (fun h => hit (Finset.mem_filter.mpr ⟨his,h⟩)))
  have hlarge : (∏ i ∈ t, |f i|) ≤ C := by
    by_cases he : t.Nonempty
    · have htc : (∑ i ∈ t, a i) ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hts (fun i hi _ => ha i hi)).trans hs
      have hcard : (t.card:ℝ) < U/2 := by
        have h := Finset.sum_lt_sum_of_nonempty he (fun i hi => (H i hi).2.1)
        simp only [Finset.sum_const, nsmul_eq_mul] at h
        have hk : (t.card:ℝ)*2 < 1/y := (lt_div_iff₀ hy).mpr (by nlinarith only [h,htc])
        linarith
      have hmean : (∑ i ∈ t, |f i|)/(t.card:ℝ) ≤ U/(t.card:ℝ)-1 := by
        have h : (∑ i ∈ t, |f i|) = (∑ i ∈ t, a i)/y - (t.card:ℝ) := by
          rw [show (∑ i ∈ t, |f i|) = ∑ i ∈ t, (a i/y-1) from
            Finset.sum_congr rfl (fun i hi => (H i hi).2.2)]
          simp only [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hk : 0 < (t.card:ℝ) := by exact_mod_cast he.card_pos
        have hh := (div_le_div_of_nonneg_right htc hy.le).trans hU
        rw [h, sub_div, div_self hk.ne']
        exact sub_le_sub_right (div_le_div_of_nonneg_right hh hk.le) _
      exact (prod_le_average_pow t (fun i => |f i|) he (fun i _ => abs_nonneg _)).trans
        ((pow_le_pow_left₀ (by positivity) hmean _).trans (hpow _ he.card_pos hcard))
    · have hz : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
      simpa only [hz, Finset.prod_empty] using hC
  change |∏ i ∈ s, f i| ≤ C
  rw [Finset.abs_prod, ← Finset.prod_sdiff hts]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) hsmall).trans hlarge

private theorem power_guard_three (k : ℕ) (hk : 0 < k) (h : (k:ℝ) < (3:ℝ)/2) :
    ((3:ℝ)/(k:ℝ)-1)^k ≤ 2 := by
  have hk' : k < 2 := by exact_mod_cast (show (k:ℝ) < 2 by linarith)
  have he : k = 1 := by omega
  subst k
  norm_num

private theorem power_guard_eight (k : ℕ) (hk : 0 < k) (h : (k:ℝ) < (8:ℝ)/2) :
    ((8:ℝ)/(k:ℝ)-1)^k ≤ 9 := by
  have hk' : k < 4 := by exact_mod_cast (show (k:ℝ) < 4 by linarith)
  have he : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases he with h|h|h <;> subst k <;> norm_num

/-- The degree-one coefficient written using the same erased products as
Mathlib's finset product rule. -/
theorem count_one_prod {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → OneCount) :
    (∏ i ∈ s, f i).one =
      ∑ i ∈ s, (f i).one * ∏ j ∈ s.erase i, (f j).zero := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, oneCount_one_mul, count_zero_prod, ih, Finset.sum_insert hi,
      Finset.erase_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hji : j ≠ i := by exact fun he => hi (he ▸ hj)
    rw [Finset.erase_insert_of_ne hji.symm, Finset.prod_insert (fun h => hi (Finset.mem_of_mem_erase h))]
    ring

private theorem ordinateDerivative_abs_le {n : ℕ} (p : Nat.Partition n) {y : ℝ}
    (hy : 0 < y) (hn : 0 < n)
    (U C : ℝ) (hU : 1/y ≤ U) (hC : 1 ≤ C)
    (hpow : ∀ k : ℕ, 0 < k → (k:ℝ) < U/2 → (U/(k:ℝ)-1)^k ≤ C) :
    |partitionOrdinateDerivative p y| ≤ C*(1/y)^2 := by
  classical
  let s := ordinateSet p
  let B := ordinateLegs p
  let a := ordinateMean p
  let f := countFactor B (fun i => a i/y)
  have ha (i : _) (_hi : i ∈ s) : 0 ≤ a i := ordinateMean_nonneg p i
  have hs (i : _) (hi : i ∈ s) : (∑ j ∈ s.erase i, a j) ≤ 1 := by
    have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i s)
      (f:=a) (fun j hj _ => ha j hj)
    simpa only [s,a,ordinateMean_sum hn p] using h
  have hZ (i : _) (hi : i ∈ s) : |∏ j ∈ s.erase i, (f j).zero| ≤ C := by
    convert ordinateProduct_abs_le (s.erase i) B a (fun j hj => ha j (Finset.mem_of_mem_erase hj))
      (hs i hi) hy U C hU hC hpow using 2
    apply Finset.prod_congr rfl
    intro j _
    by_cases h : j ∈ B <;> simp [f, countFactor, ordinateFactor, h, bernOneCount, geomOneCount]
  have ho (i : _) (hi : i ∈ s) : 0 ≤ (f i).one ∧ (f i).one ≤ a i/y := by
    have h : 0 ≤ a i/y := div_nonneg (ha i hi) hy.le
    by_cases hb : i ∈ B
    · simpa [f, countFactor, hb, bernOneCount] using h
    · simp only [f, countFactor, ite_eq_right hb, geomOneCount]
      exact ⟨by positivity, div_le_self h (by nlinarith [sq_nonneg (a i/y)])⟩
  have hsum : ∑ i ∈ s, a i/y = 1/y := by rw [← Finset.sum_div, show (∑ i ∈ s, a i) = 1 from ordinateMean_sum hn p]
  change |(1/y)*(∏ i ∈ s, f i).one| ≤ C*(1/y)^2
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1/y), count_one_prod]
  have hh : |∑ i ∈ s, (f i).one * ∏ j ∈ s.erase i, (f j).zero| ≤ (1/y)*C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ s, (a i/y)*C := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul, abs_of_nonneg (ho i hi).1]
        exact mul_le_mul (ho i hi).2 (hZ i hi) (abs_nonneg _) (div_nonneg (ha i hi) hy.le)
      _ = _ := by rw [← Finset.sum_mul, hsum]
  calc
    _ ≤ (1/y)*((1/y)*C) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

private theorem row_derivative_le_one {y : ℝ} (hy : 0 ≤ y) : ((1+y)^2)⁻¹ ≤ 1 := by
  rw [← one_div]
  exact div_le_self (by norm_num) (by nlinarith [sq_nonneg y])

theorem forwardGap_ge_on_third {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    {y : ℝ} (hy : 1/3 ≤ y) :
    (-19:ℝ) ≤ forwardGap p y := by
  apply forwardGap_of_derivative hn p (by linarith)
  intro z hz
  have hz' : 1/3 ≤ z := hy.trans hz.1
  have hz0 : 0 < z := by linarith
  have hU : 1/z ≤ (3:ℝ) := (div_le_iff₀ hz0).mpr (by linarith)
  have H := ordinateDerivative_abs_le p hz0 hn 3 2 hU (by norm_num) power_guard_three
  have hpow : (1/z)^2 ≤ (3:ℝ)^2 := pow_le_pow_left₀ (by positivity) hU 2
  have hh := (neg_le_of_abs_le H).trans' (show (-18:ℝ) ≤ -(2*(1/z)^2) by linarith)
  exact ⟨partitionOrdinateDerivative p z, partitionFrobeniusAt_hasDerivAt hn p hz0,
    by linarith only [hh,row_derivative_le_one hz0.le]⟩

theorem forwardGap_ge_on_eighth {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    {y : ℝ} (hy : 1/8 ≤ y) :
    (-577:ℝ) ≤ forwardGap p y := by
  apply forwardGap_of_derivative hn p (by linarith)
  intro z hz
  have hz' : 1/8 ≤ z := hy.trans hz.1
  have hz0 : 0 < z := by linarith
  have hU : 1/z ≤ (8:ℝ) := (div_le_iff₀ hz0).mpr (by linarith)
  have H := ordinateDerivative_abs_le p hz0 hn 8 9 hU (by norm_num) power_guard_eight
  have hpow : (1/z)^2 ≤ (8:ℝ)^2 := pow_le_pow_left₀ (by positivity) hU 2
  have hh := (neg_le_of_abs_le H).trans' (show (-576:ℝ) ≤ -(9*(1/z)^2) by linarith)
  exact ⟨partitionOrdinateDerivative p z, partitionFrobeniusAt_hasDerivAt hn p hz0,
    by linarith only [hh,row_derivative_le_one hz0.le]⟩

end A1C9.VirtualCharacter
