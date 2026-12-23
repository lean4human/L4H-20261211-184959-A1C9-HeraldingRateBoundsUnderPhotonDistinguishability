import OneCountComparison
import Mathlib.Analysis.Calculus.Deriv.Inv

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- A leg uses the linear factor, and an arm uses its reciprocal counterpart.
The parameter a is in normalized, unscaled-by-y units. -/

noncomputable def ordinateFactor {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (a : ι → ℝ) (i : ι) (z : ℝ) : ℝ :=
  if i ∈ B then 1-a i/z else 1/(1+a i/z)

private theorem factor_derivative {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (a : ι → ℝ) (i : ι) {y : ℝ} (hy : 0 < y) (ha : 0 ≤ a i) :
    HasDerivAt (ordinateFactor B a i) ((1/y)*(countFactor B (fun j => a j/y) i).one) y := by
  have hz : 0 < 1+a i/y := by positivity
  have hi : HasDerivAt (fun z : ℝ => z⁻¹) (-(y^2)⁻¹) y := hasDerivAt_inv hy.ne'
  have hd := hi.const_mul (a i)
  by_cases hb : i ∈ B
  · rw [show ordinateFactor B a i = (fun z => 1-a i/z) by funext z; simp [ordinateFactor, hb]]
    have h := hd.const_sub 1
    have he : -(a i * (-(y^2)⁻¹)) = (1/y)*(a i/y) := by
      field_simp [hy.ne']
    simpa only [he, countFactor, ite_eq_left hb, bernOneCount, div_eq_mul_inv]
      using h
  · rw [show ordinateFactor B a i = (fun z => (1+a i/z)⁻¹) by funext z; simp [ordinateFactor, hb]]
    have h := (hasDerivAt_inv hz.ne').comp y (hd.const_add 1)
    have he : -((1+a i/y)^2)⁻¹ * (a i * (-(y^2)⁻¹)) =
        (1/y)*((a i/y)/(1+a i/y)^2) := by
      field_simp [hy.ne', hz.ne']
    have h' : HasDerivAt (fun z : ℝ => (1+a i/z)⁻¹)
        (-((1+a i/y)^2)⁻¹ * (a i * (-(y^2)⁻¹))) y := by
      simpa only [Function.comp_def, div_eq_mul_inv] using h
    rw [he] at h'
    simpa only [countFactor, ite_eq_right hb, geomOneCount, one_div] using h'

private theorem ordinateFactor_eq_zero {ι : Type*} [DecidableEq ι]
    (B : Finset ι) (a : ι → ℝ) (i : ι) (y : ℝ) :
    ordinateFactor B a i y = (countFactor B (fun j => a j/y) i).zero := by
  by_cases h : i ∈ B <;> simp [ordinateFactor, countFactor, h, bernOneCount, geomOneCount]

theorem ordinateProduct_derivative {ι : Type*} [DecidableEq ι]
    (s B : Finset ι) (a : ι → ℝ) {y : ℝ} (hy : 0 < y) (ha : ∀ i ∈ s, 0 ≤ a i) :
    HasDerivAt (fun z => ∏ i ∈ s, ordinateFactor B a i z)
      ((1/y)*(∏ i ∈ s, countFactor B (fun j => a j/y) i).one) y := by
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const y (1 : ℝ))
  | insert i s hi ih =>
    have h1 := factor_derivative B a i hy (ha i (Finset.mem_insert_self _ _))
    have h2 := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    have h := h1.mul h2
    simp only [Finset.prod_insert hi, oneCount_one_mul]
    convert h using 1
    simp_rw [ordinateFactor_eq_zero, ← count_zero_prod]
    ring

/-- The row product is y/(1+y). Its forward comparison is the exact
reference in the previously audited Poisson consumer. -/
theorem rowForwardDifference_eq_sub {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 ≤ y) :
    rowForwardDifference n y =
      (n : ℝ)*((y+1/(n:ℝ))/(1+y+1/(n:ℝ))-y/(1+y)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h0 : 0 < 1+y := by linarith
  have h1 : 0 < 1+y+1/(n:ℝ) := by positivity
  unfold rowForwardDifference
  field_simp [hn'.ne', h0.ne', h1.ne']
  ring

/-- Each lower derivative bound on the whole forward interval transfers
with exactly its original coefficient. -/
theorem forwardGap_of_derivative {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) {y C : ℝ} (hy : 0 < y)
    (h : ∀ z ∈ Set.Icc y (y+1/(n:ℝ)), ∃ D : ℝ,
      HasDerivAt (partitionFrobeniusAt p) D z ∧ ((1+z)^2)⁻¹ + C ≤ D) :
    C ≤ forwardGap p y := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let g (z : ℝ) := partitionFrobeniusAt p z - z/(1+z) - C*z
  let I := Set.Icc y (y+1/(n:ℝ))
  have hg (z : ℝ) (hz : z ∈ I) : ∃ D : ℝ, HasDerivAt g D z ∧ 0 ≤ D := by
    obtain ⟨d,hd,hle⟩ := h z hz
    have hz0 : 0 < z := hy.trans_le hz.1
    have hd0 : 0 < 1+z := by linarith
    have hrow : HasDerivAt (fun x : ℝ => x/(1+x)) (((1+z)^2)⁻¹) z := by
      have h' := (hasDerivAt_id z).div ((hasDerivAt_id z).const_add 1) hd0.ne'
      have he : (1 * (1+z)-z*1)/(1+z)^2 = ((1+z)^2)⁻¹ := by
        rw [show 1*(1+z)-z*1 = 1 by ring, one_div]
      simpa [id, Pi.div_def, he] using h'
    refine ⟨d-((1+z)^2)⁻¹-C, ?_, by linarith⟩
    simpa only [g, id, mul_one, Pi.sub_def] using (hd.sub hrow).sub ((hasDerivAt_id z).const_mul C)
  have hc : ContinuousOn g I := fun z hz => (hg z hz).choose_spec.1.continuousAt.continuousWithinAt
  have hmono : MonotoneOn g I := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · intro z hz
      exact (hg z (interior_subset hz)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro z hz
      have hh := (hg z (interior_subset hz)).choose_spec
      rw [hh.1.deriv]
      exact hh.2
  have hstep : y ≤ y+1/(n:ℝ) := le_add_of_nonneg_right (by positivity)
  have hm := hmono (show y ∈ I from ⟨le_rfl,hstep⟩)
    (show y+1/(n:ℝ) ∈ I from ⟨hstep,le_rfl⟩) hstep
  dsimp only [g] at hm
  have hmul := mul_le_mul_of_nonneg_left hm hn'.le
  unfold forwardGap partitionForwardDifference
  rw [rowForwardDifference_eq_sub hn hy.le]
  have he : 1 + (y+1/(n:ℝ)) = 1+y+1/(n:ℝ) := by ring
  rw [he] at hmul
  have hcn : (n:ℝ)*(C*(y+1/(n:ℝ))) = (n:ℝ)*(C*y)+C := by
    field_simp [hn'.ne']
  nlinarith only [hmul,hcn]

end A1C9.VirtualCharacter
