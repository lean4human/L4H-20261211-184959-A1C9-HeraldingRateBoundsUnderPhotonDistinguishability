import OrdinateBounds
import Mathlib.Data.Fintype.Sum

open scoped BigOperators

namespace A1C9.VirtualCharacter

 noncomputable def legMean {n : ℕ} (p : Nat.Partition n) (i : RowIndex n) : ℝ :=
  (rowLeg (partitionRows p) i : ℝ)/n

 noncomputable def armMean {n : ℕ} (p : Nat.Partition n) (i : RowIndex n) : ℝ :=
  (rowArm (partitionRows p) i : ℝ)/n

 noncomputable def ordinateMean {n : ℕ} (p : Nat.Partition n) :
    RowIndex n ⊕ RowIndex n → ℝ := Sum.elim (legMean p) (armMean p)

 noncomputable def ordinateSet {n : ℕ} (p : Nat.Partition n) :
    Finset (RowIndex n ⊕ RowIndex n) :=
  (diagonalRows (partitionRows p)).disjSum (diagonalRows (partitionRows p))

 noncomputable def ordinateLegs {n : ℕ} (p : Nat.Partition n) :
    Finset (RowIndex n ⊕ RowIndex n) :=
  (diagonalRows (partitionRows p)).map Function.Embedding.inl

 theorem ordinateLegs_subset {n : ℕ} (p : Nat.Partition n) :
    ordinateLegs p ⊆ ordinateSet p := by
  intro i hi
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
  exact Finset.inl_mem_disjSum.mpr hj

 theorem ordinateMean_nonneg {n : ℕ} (p : Nat.Partition n)
    (i : RowIndex n ⊕ RowIndex n) : 0 ≤ ordinateMean p i := by
  cases i <;> simp only [ordinateMean, Sum.elim_inl, Sum.elim_inr, legMean, armMean] <;> positivity

 theorem ordinateMean_sum {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    (∑ i ∈ ordinateSet p, ordinateMean p i) = 1 := by
  have h := congrArg (fun k : ℕ => (k : ℝ)) (partition_diagonal_hook_sum p)
  push_cast at h
  unfold ordinateSet
  rw [Finset.sum_disjSum]
  simp only [ordinateMean, Sum.elim_inl, Sum.elim_inr, legMean, armMean,
    ← Finset.sum_div, ← add_div]
  rw [add_comm, ← Finset.sum_add_distrib, h, div_self (by exact_mod_cast hn.ne')]

 theorem partitionFrobeniusAt_ordinate {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) {y : ℝ} (hy : 0 < y) :
    partitionFrobeniusAt p y =
      ∏ i ∈ ordinateSet p, ordinateFactor (ordinateLegs p) (ordinateMean p) i y := by
  classical
  rw [partitionFrobeniusAt_eq_prod hn p]
  unfold ordinateSet
  rw [Finset.prod_disjSum]
  let s := diagonalRows (partitionRows p)
  have hL : (∏ i ∈ s, ordinateFactor (ordinateLegs p) (ordinateMean p) (Sum.inl i) y) =
      ∏ i ∈ s, (1 - legMean p i/y) := by
    apply Finset.prod_congr rfl
    intro i hi
    have h : Sum.inl i ∈ ordinateLegs p := Finset.mem_map.mpr ⟨i,hi,rfl⟩
    simp only [ordinateFactor, ite_eq_left h, ordinateMean, Sum.elim_inl]
  have hR : (∏ i ∈ s, ordinateFactor (ordinateLegs p) (ordinateMean p) (Sum.inr i) y) =
      ∏ i ∈ s, 1/(1 + armMean p i/y) := by
    apply Finset.prod_congr rfl
    intro i _
    have h : Sum.inr i ∉ ordinateLegs p := by
      intro h'
      obtain ⟨j,_,hj⟩ := Finset.mem_map.mp h'
      cases hj
    simp only [ordinateFactor, ite_eq_right h, ordinateMean, Sum.elim_inr]
  change _ = (∏ i ∈ s, ordinateFactor (ordinateLegs p) (ordinateMean p) (Sum.inl i) y) *
    (∏ i ∈ s, ordinateFactor (ordinateLegs p) (ordinateMean p) (Sum.inr i) y)
  rw [hL,hR, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have h0 : 0 ≤ armMean p i := by unfold armMean; positivity
  have hd : 0 < y+armMean p i := by linarith
  have hden : 0 < 1+armMean p i/y := by positivity
  change (y-legMean p i)/(y+armMean p i) = (1-legMean p i/y)*(1/(1+armMean p i/y))
  field_simp [hy.ne',hd.ne',hden.ne']

 noncomputable def partitionOrdinateDerivative {n : ℕ} (p : Nat.Partition n) (y : ℝ) : ℝ :=
  (1/y)*(∏ i ∈ ordinateSet p,
    countFactor (ordinateLegs p) (fun j => ordinateMean p j/y) i).one

 theorem partitionFrobeniusAt_hasDerivAt {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (partitionFrobeniusAt p) (partitionOrdinateDerivative p y) y := by
  classical
  have h := ordinateProduct_derivative (ordinateSet p) (ordinateLegs p) (ordinateMean p)
    hy (fun i _ => ordinateMean_nonneg p i)
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy] with z hz
  exact partitionFrobeniusAt_ordinate hn p hz

theorem forwardGap_nonneg_two_thirds {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) {y : ℝ} (hy : 2/3 ≤ y) :
    0 ≤ forwardGap p y := by
  apply forwardGap_of_derivative hn p (by linarith)
  intro z hz
  have hz' : (2/3 : ℝ) ≤ z := hy.trans hz.1
  refine ⟨partitionOrdinateDerivative p z, partitionFrobeniusAt_hasDerivAt hn p (by linarith), ?_⟩
  simpa only [add_zero, partitionOrdinateDerivative] using ordinate_derivative_ge_row
    (ordinateSet p) (ordinateLegs p) (ordinateMean p) (ordinateLegs_subset p)
    (fun i _ => ordinateMean_nonneg p i) (ordinateMean_sum hn p) hz'

theorem forwardGap_ge_on_half {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) {y : ℝ} (hy : 1/2 ≤ y) :
    -(4/9 : ℝ) ≤ forwardGap p y := by
  apply forwardGap_of_derivative hn p (by linarith)
  intro z hz
  have hz' : (1/2 : ℝ) ≤ z := hy.trans hz.1
  refine ⟨partitionOrdinateDerivative p z, partitionFrobeniusAt_hasDerivAt hn p (by linarith), ?_⟩
  have H := ordinate_derivative_nonneg (ordinateSet p) (ordinateLegs p)
    (ordinateMean p) (ordinateLegs_subset p) (fun i _ => ordinateMean_nonneg p i)
    (ordinateMean_sum hn p) hz'
  have hrow : ((1+z)^2)⁻¹ ≤ (4/9 : ℝ) := by
    rw [← one_div]
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (z-1/2)])
  change _ ≤ partitionOrdinateDerivative p z at H
  linarith only [hrow,H]

end A1C9.VirtualCharacter
