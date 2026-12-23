import TwoDiagonalCap
import ThreeDiagonalTail

namespace A1C9.VirtualCharacter


/-- Here the existing Poisson comparison has enough margin with ε=2/n. -/
theorem uniformScaledLoss_lt_one_eighth {x : ℝ} (hx : 100 ≤ x) :
    uniformScaledLoss x < 1/8 := by
  have hx64 : 64 ≤ x := by linarith
  have hm1 := antitone_linear_exp (a := 1/16) (by norm_num) (by norm_num)
    (show (100 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm2 := antitone_linear_exp (a := 3/20) (by norm_num) (by norm_num)
    (show (100 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm3 := antitone_linear_exp (a := 7/24) (by norm_num) (by norm_num)
    (show (100 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm4 := antitone_square_exp (a := 7/20) (by norm_num) (by norm_num)
    (show (100 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm5 := antitone_linear_exp (a := 2/5) (by norm_num) (by norm_num)
    (show (100 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have h1 : (4/9 : ℝ)*100*Real.exp (-(100/16)) < 1/10 :=
    exp_loss_constant _ _ _ 6 (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 19*100*Real.exp (-(3*100/20)) < 1/200 :=
    exp_loss_constant _ _ _ 15 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 577*100*Real.exp (-(7*100/24)) < 1/200 :=
    exp_loss_constant _ _ _ 29 (1/6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 3*100^2*Real.exp (-(7*100/20)) < 1/200 :=
    exp_loss_constant _ _ _ 35 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : 4*100*Real.exp (-(2*100/5)) < 1/200 :=
    exp_loss_constant _ _ _ 40 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hm1 hm2 hm3 hm4 hm5
  norm_num at h1 h2 h3 h4 h5 hm1 hm2 hm3 hm4 hm5
  unfold uniformScaledLoss
  linarith only [h1,h2,h3,h4,h5,hm1,hm2,hm3,hm4,hm5]

/-- The hook tail uses the one-unit budget and a gain with half the leading coefficient. -/
theorem uniformScaledLoss_lt_one_sixteenth {x : ℝ} (hx : 110 ≤ x) :
    uniformScaledLoss x < 1/16 := by
  have hx64 : 64 ≤ x := by linarith
  have hm1 := antitone_linear_exp (a := 1/16) (by norm_num) (by norm_num)
    (show (110 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm2 := antitone_linear_exp (a := 3/20) (by norm_num) (by norm_num)
    (show (110 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm3 := antitone_linear_exp (a := 7/24) (by norm_num) (by norm_num)
    (show (110 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm4 := antitone_square_exp (a := 7/20) (by norm_num) (by norm_num)
    (show (110 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have hm5 := antitone_linear_exp (a := 2/5) (by norm_num) (by norm_num)
    (show (110 : ℝ) ∈ Set.Ici 64 by norm_num) (show x ∈ Set.Ici 64 from hx64) hx
  have h1 : (4/9 : ℝ)*110*Real.exp (-(110/16)) < 3/50 :=
    exp_loss_constant _ _ _ 6 (7/8) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h2 : 19*110*Real.exp (-(3*110/20)) < 1/2000 :=
    exp_loss_constant _ _ _ 16 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h3 : 577*110*Real.exp (-(7*110/24)) < 1/2000 :=
    exp_loss_constant _ _ _ 32 (1/12) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h4 : 3*110^2*Real.exp (-(7*110/20)) < 1/2000 :=
    exp_loss_constant _ _ _ 38 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : 4*110*Real.exp (-(2*110/5)) < 1/2000 :=
    exp_loss_constant _ _ _ 44 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hm1 hm2 hm3 hm4 hm5
  norm_num at h1 h2 h3 h4 h5 hm1 hm2 hm3 hm4 hm5
  unfold uniformScaledLoss
  linarith only [h1,h2,h3,h4,h5,hm1,hm2,hm3,hm4,hm5]

theorem partition_lower_of_cap_and_loss {n : ℕ} (hn : 100 ≤ n)
    (p : Nat.Partition n) {m : ℕ} (hm : m ≤ 2)
    (hcap : ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-(m:ℝ)/(n:ℝ))
    (hloss : uniformScaledLoss (n:ℝ) < (m:ℝ)/16) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  have hn0 : 0 < n := by omega
  have hn64 : 64 ≤ n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hn100 : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (m:ℝ) ≤ 2 := by exact_mod_cast hm
  let ε : ℝ := (m:ℝ)/(n:ℝ)
  let G : ℝ := ε*(1-ε)/10
  have hε0 : 0 ≤ ε := by positivity
  have hεmax : ε ≤ 1/50 := (div_le_iff₀ hn').mpr (by linarith)
  have hstep : 16/(n:ℝ) ≤ 4/25 := (div_le_iff₀ hn').mpr (by linarith)
  have hg0 : 0 ≤ G := by
    dsimp [G]
    exact div_nonneg (mul_nonneg hε0 (by linarith)) (by norm_num)
  have hG : (n:ℝ)*G = (m:ℝ)/10*(1-ε) := by
    dsimp [G,ε]
    field_simp
  have hmargin : uniformScaledLoss (n:ℝ) < (n:ℝ)*G*(1-16/(n:ℝ)) := by
    rw [hG, mul_assoc]
    have hprod := mul_le_mul (show 49/50 ≤ 1-ε by linarith)
      (show 21/25 ≤ 1-16/(n:ℝ) by linarith) (by norm_num) (by linarith)
    have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ (m:ℝ)/10 by positivity)
    have hm0 : 0 ≤ (m:ℝ) := by positivity
    linarith only [hloss, hmul, hm0]
  exact partition_lower_of_forward_bounds_flexible hn64 p hg0 hmargin
    (fun _ hy => forwardGap_nonneg_two_thirds hn0 p hy)
    (fun _ hy hz => forwardGap_central_of_ordinate_cap hn64 p hε0
      (by linarith) hcap hy hz)
    (fun _ hy _ => forwardGap_ge_on_half hn0 p hy)
    (fun _ hy _ => forwardGap_ge_on_third hn0 p hy)
    (fun _ hy _ => forwardGap_ge_on_eighth hn0 p hy)
    (fun _ hy _ => forwardGap_ge_on_nonneg hn64 p hy)
    (partitionCorrectionGap_lower hn64 p)

theorem partition_lower_two_diagonal_ge100 {n : ℕ} (hn : 100 ≤ n)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card = 2) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  apply partition_lower_of_cap_and_loss hn p (m := 2) le_rfl
    (ordinateMean_cap_two (by omega) p hd)
  have hn' : (100:ℝ) ≤ n := by exact_mod_cast hn
  convert uniformScaledLoss_lt_one_eighth hn' using 1
  norm_num

theorem partition_lower_one_diagonal_ge110 {n : ℕ} (hn : 110 ≤ n)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card = 1) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  rcases partition_one_eq_or_ordinate_cap (by omega) p hd with he | hcap
  · rw [he]
  · apply LT.lt.le
    apply partition_lower_of_cap_and_loss (by omega) p (m := 1) (by decide) (by simpa only [Nat.cast_one] using hcap)
    have hn' : (110:ℝ) ≤ n := by exact_mod_cast hn
    convert uniformScaledLoss_lt_one_sixteenth hn' using 1
    norm_num

end A1C9.VirtualCharacter
