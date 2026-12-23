import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

open scoped BigOperators

namespace A1C9.VirtualCharacter

private theorem exp_lower_sum (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    (∑ j ∈ Finset.range m, x ^ j / (j.factorial : ℝ)) ≤ Real.exp x := by
  rw [Real.exp_eq_exp_ℝ]
  exact sum_le_hasSum _ (fun _ _ => by positivity) (NormedSpace.expSeries_div_hasSum_exp x)

theorem exp_lower_three (x : ℝ) (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 ≤ Real.exp x := by
  have h := exp_lower_sum x hx 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  exact h

private theorem exp_one_ge : (27 : ℝ) / 10 ≤ Real.exp 1 := by
  have h := exp_lower_sum (1 : ℝ) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- Real bound proved by a short positive Taylor truncation on the
fractional part, retaining the same rational guard as the original proof. -/
theorem exp_lower_split (j : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (27 / 10 : ℝ)^j * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) ≤ Real.exp ((j : ℝ) + x) := by
  rw [Real.exp_add, show (j : ℝ) = (j : ℝ) * 1 by ring, Real.exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_ge _)
    (exp_lower_three x hx) (by positivity) (by positivity)

/-- Each fixed-rate exponential loss is monotone starting at 64 when
the derivative test applies. The proof covers both polynomial prefactors. -/
private theorem antitone_linear_exp {a : ℝ} (ha : 0 ≤ a) (h64 : 1 ≤ 64 * a) :
    AntitoneOn (fun x : ℝ => x * Real.exp (-(a*x))) (Set.Ici 64) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t * Real.exp (-(a*t)))
      (Real.exp (-(a*x)) + x * (Real.exp (-(a*x)) * -a)) x := by
    simpa [id, Pi.mul_def, Pi.neg_def] using (hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul a).neg.exp)
  refine antitoneOn_of_deriv_nonpos (convex_Ici (64 : ℝ)) (by fun_prop)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx64 : 64 ≤ x := Set.mem_Ici.mp (interior_subset hx)
  rw [(hd x).deriv]
  have hb : 1 ≤ a*x := h64.trans (by simpa only [mul_comm 64 a] using mul_le_mul_of_nonneg_left hx64 ha)
  calc
    _ = Real.exp (-(a*x)) * (1 - a*x) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)

private theorem antitone_square_exp {a : ℝ} (ha : 0 ≤ a) (h64 : 2 ≤ 64 * a) :
    AntitoneOn (fun x : ℝ => x^2 * Real.exp (-(a*x))) (Set.Ici 64) := by
  have hd (x : ℝ) : HasDerivAt (fun t : ℝ => t^2 * Real.exp (-(a*t)))
      ((2 * x ^ (2-1) * 1) * Real.exp (-(a*x)) +
        x^2 * (Real.exp (-(a*x)) * -a)) x := by
    simpa [id, Pi.mul_def, Pi.neg_def] using ((hasDerivAt_id x).pow 2).mul
      (((hasDerivAt_id x).const_mul a).neg.exp)
  refine antitoneOn_of_deriv_nonpos (convex_Ici (64 : ℝ)) (by fun_prop)
    (fun x _ => (hd x).differentiableAt.differentiableWithinAt) ?_
  intro x hx
  have hx64 : 64 ≤ x := Set.mem_Ici.mp (interior_subset hx)
  rw [(hd x).deriv]
  have hb : 2 ≤ a*x := h64.trans (by simpa only [mul_comm 64 a] using mul_le_mul_of_nonneg_left hx64 ha)
  calc
    _ = (x * Real.exp (-(a*x))) * (2 - a*x) := by ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

private theorem exp_loss_constant (c a b : ℝ) (j : ℕ) (x : ℝ)
    (hb : 0 < b) (hx : 0 ≤ x) (ha : a = j + x)
    (h : c < b * ((27 / 10 : ℝ)^j * (1 + x + x ^ 2 / 2 + x ^ 3 / 6))) :
    c * Real.exp (-a) < b := by
  have hl := exp_lower_split j hx
  rw [← ha] at hl
  have hc : c < b * Real.exp a := h.trans_le (mul_le_mul_of_nonneg_left hl hb.le)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr hc

private theorem scaled_losses_64 :
    (4/9 : ℝ)*64*Real.exp (-(64/16)) < 11/20 ∧
    19*64*Real.exp (-(3*64/20)) < 1/10 ∧
    577*64*Real.exp (-(7*64/24)) < 1/1000 ∧
    3*64^2*Real.exp (-(7*64/20)) < 1/1000 ∧
    4*64*Real.exp (-(2*64/5)) < 1/1000 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact exp_loss_constant _ _ _ 4 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_loss_constant _ _ _ 9 (3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_loss_constant _ _ _ 18 (2/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_loss_constant _ _ _ 22 (2/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact exp_loss_constant _ _ _ 25 (3/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

noncomputable def uniformScaledGain (x : ℝ) : ℝ := (6/5)*(1-12/x)*(1-16/x)

noncomputable def uniformScaledLoss (x : ℝ) : ℝ :=
  (4/9)*x*Real.exp (-((1/16)*x)) +
  19*x*Real.exp (-((3/20)*x)) +
  577*x*Real.exp (-((7/24)*x)) +
  3*x^2*Real.exp (-((7/20)*x)) +
  4*x*Real.exp (-((2/5)*x))

/-- The complete arithmetic margin of the audited n≥64 argument. -/
theorem uniform_scaled_margin {x : ℝ} (hx : 64 ≤ x) :
    uniformScaledLoss x < uniformScaledGain x := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := scaled_losses_64
  have hm1 := antitone_linear_exp (a := 1/16) (by norm_num) (by norm_num)
    (show (64 : ℝ) ∈ Set.Ici 64 by simp) (show x ∈ Set.Ici 64 from Set.mem_Ici.mpr hx) hx
  have hm2 := antitone_linear_exp (a := 3/20) (by norm_num) (by norm_num)
    (show (64 : ℝ) ∈ Set.Ici 64 by simp) (show x ∈ Set.Ici 64 from Set.mem_Ici.mpr hx) hx
  have hm3 := antitone_linear_exp (a := 7/24) (by norm_num) (by norm_num)
    (show (64 : ℝ) ∈ Set.Ici 64 by simp) (show x ∈ Set.Ici 64 from Set.mem_Ici.mpr hx) hx
  have hm4 := antitone_square_exp (a := 7/20) (by norm_num) (by norm_num)
    (show (64 : ℝ) ∈ Set.Ici 64 by simp) (show x ∈ Set.Ici 64 from Set.mem_Ici.mpr hx) hx
  have hm5 := antitone_linear_exp (a := 2/5) (by norm_num) (by norm_num)
    (show (64 : ℝ) ∈ Set.Ici 64 by simp) (show x ∈ Set.Ici 64 from Set.mem_Ici.mpr hx) hx
  dsimp only at hm1 hm2 hm3 hm4 hm5
  norm_num at h1 h2 h3 h4 h5 hm1 hm2 hm3 hm4 hm5
  have hneg : uniformScaledLoss x < 653/1000 := by
    unfold uniformScaledLoss
    linarith only [h1,h2,h3,h4,h5,hm1,hm2,hm3,hm4,hm5]
  have h12 : (12 : ℝ)/x ≤ 12/64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
  have h16 : (16 : ℝ)/x ≤ 16/64 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hx
  have hprod : (1 - 12/64 : ℝ)*(1-16/64) ≤ (1-12/x)*(1-16/x) :=
    mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hpos : (117/160 : ℝ) ≤ uniformScaledGain x := by
    unfold uniformScaledGain
    nlinarith only [hprod]
  linarith

end A1C9.VirtualCharacter
