import CurvatureExpansion
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open scoped BigOperators Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

noncomputable def curvatureLimit (n : ℕ) : ℝ := 1 / ((n-1 : ℕ) : ℝ)

/-- Transfer a closed-interval rational polynomial inequality to its real extension. -/
theorem curvature_rat_to_real (p : ℚ[X]) (n : ℕ) (hn : 9 ≤ n)
    (h : ∀ z : ℚ, 0 ≤ z → ((n-1 : ℕ) : ℚ)*z ≤ 1 → 0 ≤ p.eval z) :
    ∀ x ∈ Set.Icc 0 (curvatureLimit n), 0 ≤ (p.map (algebraMap ℚ ℝ)).eval x := by
  let P := p.map (algebraMap ℚ ℝ)
  let b := curvatureLimit n
  have hb : 0 < b := by
    have hn1 : 0 < n-1 := by omega
    unfold b curvatureLimit
    positivity
  intro x hx
  by_contra! hneg
  have hopen : IsOpen {x : ℝ | P.eval x < 0} :=
    isOpen_lt P.continuous (continuous_const)
  have hpos (q : ℚ) (hq0 : (0 : ℝ) ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ b) :
      0 ≤ P.eval (q : ℝ) := by
    have hq' : ((n-1 : ℕ) : ℚ)*q ≤ 1 := by
      have hn1 : (0 : ℝ) < ((n-1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < n-1 by omega)
      have hmul := mul_le_mul_of_nonneg_left hq1 hn1.le
      have he : ((n-1 : ℕ) : ℝ) * b = 1 := by
        unfold b curvatureLimit
        rw [mul_one_div, div_self hn1.ne']
      rw [he] at hmul
      exact_mod_cast hmul
    have hval := h q (by exact_mod_cast hq0) hq'
    have he : P.eval (q : ℝ) = ((p.eval q : ℚ) : ℝ) := by
      unfold P
      exact Polynomial.eval_map_apply (algebraMap ℚ ℝ) q
    rw [he]
    exact_mod_cast hval
  by_cases h0 : x = 0
  · subst x
    have H0 := hpos 0 (by norm_num) (by simpa using hb.le)
    rw [Rat.cast_zero] at H0
    exact (not_lt_of_ge H0) hneg
  by_cases h1 : x = b
  · have hc : (b : ℝ) = ((1/((n-1 : ℕ) : ℚ) : ℚ) : ℝ) := by simp [b, curvatureLimit]
    rw [h1, hc] at hneg
    exact (not_lt_of_ge (hpos _ (hc ▸ hb.le) hc.symm.le)) hneg
  have hmem : x ∈ Set.Ioo 0 b := ⟨lt_of_le_of_ne hx.1 (Ne.symm h0), lt_of_le_of_ne hx.2 h1⟩
  have H : IsOpen ({x : ℝ | P.eval x < 0} ∩ Set.Ioo 0 b) :=
    hopen.inter isOpen_Ioo
  have hx' : x ∈ {x : ℝ | P.eval x < 0} ∩ Set.Ioo 0 b := ⟨hneg, hmem⟩
  obtain ⟨ε, he, hs⟩ := Metric.isOpen_iff.mp H x hx'
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show x-ε < x+ε by linarith)
  have hq'' : (q : ℝ) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hz := hs hq''
  exact (not_lt_of_ge (hpos q hz.2.1.le hz.2.2.le)) hz.1

end A1C9.VirtualCharacter
