import LowDiagonalCentral

namespace A1C9.VirtualCharacter

theorem antitone_linear_exp {a : ℝ} (ha : 0 ≤ a) (h64 : 1 ≤ 64 * a) :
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

theorem antitone_square_exp {a : ℝ} (ha : 0 ≤ a) (h64 : 2 ≤ 64 * a) :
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

theorem exp_loss_constant (c a b : ℝ) (j : ℕ) (x : ℝ)
    (hb : 0 < b) (hx : 0 ≤ x) (ha : a = j + x)
    (h : c < b * ((27 / 10 : ℝ)^j * (1 + x + x ^ 2 / 2 + x ^ 3 / 6))) :
    c * Real.exp (-a) < b := by
  have hl := exp_lower_split j hx
  rw [← ha] at hl
  have hc : c < b * Real.exp a := h.trans_le (mul_le_mul_of_nonneg_left hl hb.le)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  exact (div_lt_iff₀ (Real.exp_pos _)).mpr hc

/-- A margin at 80 using just five elementary exponential bounds. -/
theorem uniformScaledLoss_lt_three_tail {x : ℝ} (hx : 80 ≤ x) :
    uniformScaledLoss x < 1/3 := by
  have hx64 : 64 ≤ x := by linarith
  have hm1 := antitone_linear_exp (a := 1/16) (by norm_num) (by norm_num)
    (show (80 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm2 := antitone_linear_exp (a := 3/20) (by norm_num) (by norm_num)
    (show (80 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm3 := antitone_linear_exp (a := 7/24) (by norm_num) (by norm_num)
    (show (80 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm4 := antitone_square_exp (a := 7/20) (by norm_num) (by norm_num)
    (show (80 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm5 := antitone_linear_exp (a := 2/5) (by norm_num) (by norm_num)
    (show (80 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have h1 : (4/9 : ℝ)*80*Real.exp (-(80/16)) < 1/4 :=
    exp_loss_constant _ _ _ 5 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 19*80*Real.exp (-(3*80/20)) < 1/50 :=
    exp_loss_constant _ _ _ 12 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 577*80*Real.exp (-(7*80/24)) < 1/100 :=
    exp_loss_constant _ _ _ 23 (1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 3*80^2*Real.exp (-(7*80/20)) < 1/100 :=
    exp_loss_constant _ _ _ 28 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : 4*80*Real.exp (-(2*80/5)) < 1/100 :=
    exp_loss_constant _ _ _ 32 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hm1 hm2 hm3 hm4 hm5
  norm_num at h1 h2 h3 h4 h5 hm1 hm2 hm3 hm4 hm5
  unfold uniformScaledLoss
  linarith only [h1,h2,h3,h4,h5,hm1,hm2,hm3,hm4,hm5]

/-- New all-size tail for exactly three diagonal cells; uses the checked
pointwise machinery with weaker gain and a correspondingly larger cutoff. -/
theorem partition_lower_three_diagonal_ge80 {n : ℕ} (hn : 80 ≤ n)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card = 3) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  have hn0 : 0 < n := by omega
  have hn64 : 64 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hn80 : (80:ℝ) ≤ n := by exact_mod_cast hn
  let ε : ℝ := 6/(n:ℝ)
  let G : ℝ := ε*(1-ε)/10
  have hε0 : 0 ≤ ε := by positivity
  have hεmax : ε ≤ 3/40 := (div_le_iff₀ hn').mpr (by linarith)
  have hstep : 16/(n:ℝ) ≤ 1/5 := (div_le_iff₀ hn').mpr (by linarith)
  have hg0 : 0 ≤ G := by
    dsimp [G]
    exact div_nonneg (mul_nonneg hε0 (by linarith)) (by norm_num)
  have hG : (n:ℝ)*G = 3/5*(1-ε) := by
    dsimp [G,ε]
    field_simp
    ring
  have hmargin : uniformScaledLoss (n:ℝ) < (n:ℝ)*G*(1-16/(n:ℝ)) := by
    rw [hG]
    have hm := mul_le_mul (show 37/40 ≤ 1-ε by linarith)
      (show 4/5 ≤ 1-16/(n:ℝ) by linarith) (by norm_num) (by linarith)
    have h := uniformScaledLoss_lt_three_tail hn80
    nlinarith only [hm,h]
  exact partition_lower_of_forward_bounds_flexible hn64 p hg0 hmargin
    (fun _ hy => forwardGap_nonneg_two_thirds hn0 p hy)
    (fun _ hy hz => forwardGap_central_of_ordinate_cap hn64 p hε0
      (by linarith) (ordinateMean_cap_three hn0 p hd) hy hz)
    (fun _ hy _ => forwardGap_ge_on_half hn0 p hy)
    (fun _ hy _ => forwardGap_ge_on_third hn0 p hy)
    (fun _ hy _ => forwardGap_ge_on_eighth hn0 p hy)
    (fun _ hy _ => forwardGap_ge_on_nonneg hn64 p hy)
    (partitionCorrectionGap_lower hn64 p)

end A1C9.VirtualCharacter
