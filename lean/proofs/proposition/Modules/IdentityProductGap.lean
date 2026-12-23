import IdentityFactorCurvature

open scoped BigOperators Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

noncomputable def realIdentityFactor (m : ℕ) : ℝ[X] :=
  (identityFactor m).map (algebraMap ℚ ℝ)

theorem identityFactor_curvature_real (m n : ℕ) (hn : 9 ≤ n) (hm : m ≤ n)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (curvatureLimit n)) :
    ((m.choose 2 : ℕ) : ℝ)/2 ≤ (realIdentityFactor m).derivative.derivative.eval x := by
  have h := curvature_rat_to_real ((identityFactor m).derivative.derivative -
    C (((m.choose 2 : ℕ) : ℚ)/2)) n hn (fun z hz hc => by
      rw [eval_sub, eval_C]
      exact sub_nonneg.mpr (identityFactor_curvature_rat m n hn hm z hz hc)) x hx
  simpa only [Polynomial.map_sub, Polynomial.map_C, ← derivative_map,
    eval_sub, eval_C, map_div₀, map_natCast, map_ofNat, sub_nonneg, realIdentityFactor] using h

private theorem realIdentityFactor_at_zero (m : ℕ) :
    (realIdentityFactor m).eval 0 = 1 := by
  unfold realIdentityFactor
  simpa only [map_zero, map_one, identityFactor_eval_zero] using
    (Polynomial.eval_map_apply (algebraMap ℚ ℝ) 0 (p := identityFactor m))

private theorem realIdentityFactor_derivative_at_zero (m : ℕ) :
    (realIdentityFactor m).derivative.eval 0 = 0 := by
  unfold realIdentityFactor
  rw [derivative_map]
  simpa only [map_zero, identityFactor_derivative_eval_zero] using
    (Polynomial.eval_map_apply (algebraMap ℚ ℝ) 0 (p := (identityFactor m).derivative))

private theorem poly_monotone (p : ℝ[X]) (b : ℝ)
    (h : ∀ x ∈ Set.Icc 0 b, 0 ≤ p.derivative.eval x) :
    MonotoneOn p.eval (Set.Icc 0 b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    p.continuous.continuousOn p.differentiable.differentiableOn
  intro x hx
  rw [(p.hasDerivAt x).deriv]
  exact h x (interior_subset hx)

theorem realIdentityFactor_bounds (m n : ℕ) (hn : 9 ≤ n) (hm : m ≤ n)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (curvatureLimit n)) :
    1 ≤ (realIdentityFactor m).eval x ∧ 0 ≤ (realIdentityFactor m).derivative.eval x := by
  let p := realIdentityFactor m
  have h0 : 0 ∈ Set.Icc 0 (curvatureLimit n) := ⟨le_rfl, hx.1.trans hx.2⟩
  have hcurv (y : ℝ) (hy : y ∈ Set.Icc 0 (curvatureLimit n)) :
      0 ≤ p.derivative.derivative.eval y :=
    le_trans (by positivity) (identityFactor_curvature_real m n hn hm y hy)
  have hder (y : ℝ) (hy : y ∈ Set.Icc 0 (curvatureLimit n)) :
      0 ≤ p.derivative.eval y := by
    have H := poly_monotone p.derivative _ hcurv h0 hy hy.1
    change (realIdentityFactor m).derivative.eval 0 ≤ p.derivative.eval y at H
    rw [realIdentityFactor_derivative_at_zero m] at H
    exact H
  have hv := poly_monotone p _ hder h0 hx hx.1
  change (realIdentityFactor m).eval 0 ≤ p.eval x at hv
  rw [realIdentityFactor_at_zero m] at hv
  exact ⟨hv, hder x hx⟩

private theorem polynomialProd_bounds {L : Type} (m : L → ℕ) (s : Finset L)
    (n : ℕ) (hn : 9 ≤ n) (hcap : ∀ l ∈ s, m l ≤ n)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (curvatureLimit n)) :
    let P := ∏ l ∈ s, realIdentityFactor (m l)
    1 ≤ P.eval x ∧ 0 ≤ P.derivative.eval x ∧
      (∑ l ∈ s, ((m l).choose 2 : ℝ))/2 ≤ P.derivative.derivative.eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    dsimp only
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    let p := realIdentityFactor (m a)
    let P := ∏ l ∈ s, realIdentityFactor (m l)
    have hma := hcap a (Finset.mem_insert_self _ _)
    obtain ⟨hV, hD, hC⟩ := ih (fun l hl => hcap l (Finset.mem_insert_of_mem hl))
    obtain ⟨hp, hp'⟩ := realIdentityFactor_bounds (m a) n hn hma x hx
    have hc := identityFactor_curvature_real (m a) n hn hma x hx
    have hC0 : 0 ≤ P.derivative.derivative.eval x := le_trans (by positivity) hC
    have hc0 : 0 ≤ p.derivative.derivative.eval x := le_trans (by positivity) hc
    change 1 ≤ (p*P).eval x ∧ 0 ≤ (p*P).derivative.eval x ∧
      _ ≤ (p*P).derivative.derivative.eval x
    rw [eval_mul, derivative_mul, eval_add, eval_mul, eval_mul]
    refine ⟨one_le_mul_of_one_le_of_one_le hp hV,
      add_nonneg (mul_nonneg hp' (by linarith)) (mul_nonneg (by linarith) hD), ?_⟩
    simp only [derivative_add, derivative_mul, eval_add, eval_mul]
    have h1 := le_mul_of_one_le_right hc0 hV
    have h2 := le_mul_of_one_le_left hC0 hp
    linarith [mul_nonneg hp' hD]

theorem identityProduct_euler_gap {L : Type} [Fintype L] (m : L → ℕ)
    (n : ℕ) (hn : 9 ≤ n) (hcap : ∀ l, m l ≤ n)
    (x : ℝ) (hx : x ∈ Set.Icc 0 (curvatureLimit n)) :
    let P := ∏ l, realIdentityFactor (m l)
    P.eval x - x * P.derivative.eval x ≤ 1 - (∑ l, ((m l).choose 2 : ℝ))*x^2/4 := by
  let P := ∏ l, realIdentityFactor (m l)
  let B := ∑ l, ((m l).choose 2 : ℝ)
  let Q := P-X*P.derivative + C (B/4)*X^2
  have hder (y : ℝ) : Q.derivative.eval y =
      y*(B/2-P.derivative.derivative.eval y) := by
    unfold Q
    simp only [derivative_add, derivative_sub, derivative_mul, derivative_C, derivative_X,
      derivative_X_pow, eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, eval_zero]
    norm_num
    ring
  have hanti : AntitoneOn Q.eval (Set.Icc 0 (curvatureLimit n)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      Q.continuous.continuousOn Q.differentiable.differentiableOn
    intro y hy
    rw [(Q.hasDerivAt y).deriv, hder]
    have hy' : y ∈ Set.Icc 0 (curvatureLimit n) := interior_subset hy
    have hP : B/2 ≤ P.derivative.derivative.eval y :=
      (polynomialProd_bounds m Finset.univ n hn (fun l _ => hcap l) y hy').2.2
    exact mul_nonpos_of_nonneg_of_nonpos hy'.1 (sub_nonpos.mpr hP)
  have h0 : 0 ∈ Set.Icc 0 (curvatureLimit n) := ⟨le_rfl, hx.1.trans hx.2⟩
  have h := hanti h0 hx hx.1
  have hP0 : P.eval 0 = 1 := by simp only [P, eval_prod, realIdentityFactor_at_zero, Finset.prod_const_one]
  change P.eval x - x * P.derivative.eval x ≤ 1 - B*x^2/4
  simp only [Q, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, hP0] at h
  norm_num at h
  linarith

end A1C9.VirtualCharacter
