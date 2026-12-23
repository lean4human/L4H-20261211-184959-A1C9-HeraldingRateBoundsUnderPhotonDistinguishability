import PoissonEndpoint
import Mathlib.LinearAlgebra.Lagrange

open scoped BigOperators

namespace A1C9.VirtualCharacter

noncomputable def frobeniusProduct {ι : Type*}
    (s : Finset ι) (a b : ι → ℝ) (z : ℝ) : ℝ :=
  (∏ i ∈ s, (z + b i)) / ∏ i ∈ s, (z - a i)

private noncomputable def unscaledResidue {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℝ) (i : ι) : ℝ :=
  (∏ j ∈ s, (a i + b j)) / ∏ j ∈ s.erase i, (a i - a j)

/-- Equal degrees and monic leading terms leave a proper rational function.
The barycentric evaluation of that difference gives the residues. -/
theorem frobeniusProduct_partialFraction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℝ) (ha : Set.InjOn a s) {z : ℝ}
    (hz : ∀ i ∈ s, z ≠ a i) :
    frobeniusProduct s a b z = 1 + ∑ i ∈ s, unscaledResidue s a b i / (z - a i) := by
  classical
  let P := Lagrange.nodal s (-b)
  let Q := Lagrange.nodal s a
  have hP (x : ℝ) : P.eval x = ∏ i ∈ s, (x + b i) := by
    simp [P, Lagrange.eval_nodal, Pi.neg_apply, sub_neg_eq_add]
  have hQ (x : ℝ) : Q.eval x = ∏ i ∈ s, (x - a i) := Lagrange.eval_nodal
  have hdeg : (P - Q).degree < (s.card : WithBot ℕ) := by
    have hd : P.degree = Q.degree := by simp [P, Q]
    have hp : P ≠ 0 := Lagrange.nodal_ne_zero
    have hlc : P.leadingCoeff = Q.leadingCoeff :=
      (Lagrange.nodal_monic (s := s) (v := -b)).leadingCoeff.trans
        (Lagrange.nodal_monic (s := s) (v := a)).leadingCoeff.symm
    simpa only [P, Lagrange.degree_nodal] using Polynomial.degree_sub_lt_left hd hp hlc
  have hinterp : P - Q = Lagrange.interpolate s a (fun i => P.eval (a i)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ ha hdeg (fun i hi => ?_)
    rw [Polynomial.eval_sub, show Q.eval (a i) = 0 from Lagrange.eval_nodal_at_node hi, sub_zero]
  have hbar := Lagrange.eval_interpolate_not_at_node (fun i => P.eval (a i)) hz
  rw [← hinterp, Polynomial.eval_sub] at hbar
  have hterms :
      (∑ i ∈ s, Lagrange.nodalWeight s a i * (z - a i)⁻¹ * P.eval (a i)) =
        ∑ i ∈ s, unscaledResidue s a b i / (z - a i) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [hP, Lagrange.nodalWeight, Finset.prod_inv_distrib, unscaledResidue]
    simp only [div_eq_mul_inv]
    ring
  rw [hterms] at hbar
  have hne : Q.eval z ≠ 0 := Lagrange.eval_nodal_not_at_node hz
  rw [frobeniusProduct, ← hP, ← hQ]
  apply (div_eq_iff hne).mpr
  change P.eval z - Q.eval z =
    Q.eval z * (∑ i ∈ s, unscaledResidue s a b i / (z - a i)) at hbar
  linarith only [hbar, show (1 + ∑ i ∈ s, unscaledResidue s a b i / (z - a i)) * Q.eval z =
    Q.eval z + Q.eval z * (∑ i ∈ s, unscaledResidue s a b i / (z - a i)) by ring]

noncomputable def partitionFrobeniusAt {n : ℕ} (p : Nat.Partition n) (y : ℝ) : ℝ :=
  frobeniusProduct (diagonalRows (partitionRows p))
    (fun i => (rowArm (partitionRows p) i : ℝ))
    (fun i => (rowLeg (partitionRows p) i : ℝ)) (-((n : ℝ) * y))

/-- Product at the signed evaluation point in normalized arm/leg coordinates. -/
theorem partitionFrobeniusAt_eq_prod {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) (y : ℝ) :
    partitionFrobeniusAt p y = ∏ i ∈ diagonalRows (partitionRows p),
      (y - (rowLeg (partitionRows p) i : ℝ) / n) /
      (y + (rowArm (partitionRows p) i : ℝ) / n) := by
  unfold partitionFrobeniusAt frobeniusProduct
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : -((n : ℝ) * y) + (rowLeg (partitionRows p) i : ℝ) =
      -(n : ℝ) * (y - (rowLeg (partitionRows p) i : ℝ) / n) := by
    field_simp
    ring
  have h2 : -((n : ℝ) * y) - (rowArm (partitionRows p) i : ℝ) =
      -(n : ℝ) * (y + (rowArm (partitionRows p) i : ℝ) / n) := by
    field_simp
    ring
  rw [h1, h2, mul_div_mul_left _ _ (neg_ne_zero.mpr hn')]

noncomputable def partitionForwardDifference {n : ℕ} (p : Nat.Partition n) (y : ℝ) : ℝ :=
  (n : ℝ) * (partitionFrobeniusAt p (y + 1 / (n : ℝ)) - partitionFrobeniusAt p y)

/-- The actual Frobenius residues give the signed forward difference
at every nonnegative ordinate, including zero. -/
theorem partitionForwardDifference_eq_residue_sum {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) {y : ℝ} (hy : 0 ≤ y) :
    partitionForwardDifference p y =
      ∑ i ∈ diagonalRows (partitionRows p),
        normalizedFrobeniusResidue p i *
          ((n : ℝ)^2 / (((n : ℝ)*y + rowArm (partitionRows p) i) *
            ((n : ℝ)*y + rowArm (partitionRows p) i + 1))) := by
  classical
  let s := diagonalRows (partitionRows p)
  let a : RowIndex n → ℝ := fun i => rowArm (partitionRows p) i
  let b : RowIndex n → ℝ := fun i => rowLeg (partitionRows p) i
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have ha (i : RowIndex n) (hi : i ∈ s) : 0 < a i := by
    change 0 < (rowArm (partitionRows p) i : ℝ)
    exact_mod_cast partition_arm_pos p hi
  have hainj : Set.InjOn a s := by
    intro i hi j hj hij
    apply (partition_arm_strictAntiOn p).injOn hi hj
    exact_mod_cast (show (rowArm (partitionRows p) i : ℝ) = (rowArm (partitionRows p) j : ℝ) from hij)
  have hfrac (x : ℝ) (hx : 0 ≤ x) :
      partitionFrobeniusAt p x =
        1 + ∑ i ∈ s, unscaledResidue s a b i / (-((n : ℝ)*x) - a i) := by
    apply frobeniusProduct_partialFraction s a b hainj
    intro i hi
    have := ha i hi
    have := mul_nonneg hn'.le hx
    linarith
  have hshift : (n : ℝ) * (y + 1 / (n : ℝ)) = (n : ℝ)*y + 1 := by
    field_simp

  rw [partitionForwardDifference, hfrac _ (by positivity), hfrac _ hy, hshift,
    add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  change (n : ℝ) * (unscaledResidue s a b i / (-((n : ℝ)*y + 1) - a i) -
      unscaledResidue s a b i / (-((n : ℝ)*y) - a i)) =
    (unscaledResidue s a b i / (n : ℝ)) *
      ((n : ℝ)^2 / (((n : ℝ)*y + a i) * ((n : ℝ)*y + a i + 1)))
  have h1 : 0 < (n : ℝ)*y + a i := add_pos_of_nonneg_of_pos (mul_nonneg hn'.le hy) (ha i hi)
  have h2 : 0 < (n : ℝ)*y + a i + 1 := by linarith
  rw [show -((n : ℝ)*y + 1) - a i = -((n : ℝ)*y + a i + 1) by ring,
    show -((n : ℝ)*y) - a i = -((n : ℝ)*y + a i) by ring]
  field_simp [hn'.ne', h1.ne', h2.ne']
  ring

end A1C9.VirtualCharacter
