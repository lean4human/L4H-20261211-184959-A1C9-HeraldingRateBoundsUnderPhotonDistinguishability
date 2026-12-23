import PoissonWindow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators

namespace A1C9.VirtualCharacter

theorem diagonal_card_sq_le {n : ℕ} (p : Nat.Partition n) :
    (diagonalRows (partitionRows p)).card ^ 2 ≤ n := by
  let s := diagonalRows (partitionRows p)
  let μ := YoungDiagram.ofPartition p
  let e : RowIndex n × RowIndex n ↪ ℕ × ℕ :=
    ⟨fun c => (c.1.val,c.2.val), fun a b h =>
      Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))⟩
  have hsub : (s ×ˢ s).map e ⊆ μ.cells := by
    intro c hc
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_map.mp hc
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hij
    have hci : (i.val,i.val) ∈ μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp hi).2
    have hcj : (j.val,j.val) ∈ μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp hj).2
    by_cases h : i.val ≤ j.val
    · exact μ.up_left_mem h le_rfl hcj
    · exact μ.up_left_mem le_rfl (le_of_not_ge h) hci
  have h := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_product] at h
  simpa only [s, μ, ← pow_two, ← YoungDiagram.card_ofPartition p] using h

theorem hookPair_le_size {n : ℕ} (p : Nat.Partition n)
    {i j : RowIndex n} (hi : i ∈ diagonalRows (partitionRows p))
    (hj : j ∈ diagonalRows (partitionRows p)) :
    rowArm (partitionRows p) i + rowLeg (partitionRows p) j ≤ n := by
  have hsum := partition_diagonal_hook_sum p
  rw [Finset.sum_add_distrib] at hsum
  have ha := Finset.single_le_sum
    (f := rowArm (partitionRows p)) (fun _ _ => Nat.zero_le _) hi
  have hb := Finset.single_le_sum
    (f := rowLeg (partitionRows p)) (fun _ _ => Nat.zero_le _) hj
  omega

theorem residue_abs_le {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    {i : RowIndex n} (hi : i ∈ diagonalRows (partitionRows p)) :
    |normalizedFrobeniusResidue p i| ≤
      (n : ℝ)^((diagonalRows (partitionRows p)).card-1) := by
  let s := diagonalRows (partitionRows p)
  let a : RowIndex n → ℕ := rowArm (partitionRows p)
  let b : RowIndex n → ℕ := rowLeg (partitionRows p)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hnum : (∏ j ∈ s, |(a i : ℝ) + b j|) ≤ (n : ℝ)^s.card := by
    calc
      _ ≤ ∏ _ ∈ s, (n : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j hj => ?_)
        rw [abs_of_nonneg (by positivity)]
        have h := hookPair_le_size p hi hj
        exact_mod_cast (show a i + b j ≤ n from h)
      _ = _ := Finset.prod_const _
  have hden : (1 : ℝ) ≤ ∏ j ∈ s.erase i, |(a i : ℝ) - a j| := by
    apply Finset.one_le_prod₀
    intro j hj
    have he := Finset.mem_erase.mp hj
    have hne : a i ≠ a j := fun h =>
      he.1 (((partition_arm_strictAntiOn p).injOn hi he.2 h).symm)
    have hz : (a i : ℤ) - (a j : ℤ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    exact_mod_cast Int.one_le_abs hz
  unfold normalizedFrobeniusResidue
  change |((∏ j ∈ s, ((a i : ℝ) + b j)) /
    (∏ j ∈ s.erase i, ((a i : ℝ) - a j))) / n| ≤ (n : ℝ)^(s.card-1)
  simp only [abs_div, Finset.abs_prod, abs_of_pos hn']
  apply (div_le_iff₀ hn').mpr
  have hc : s.card-1+1 = s.card := by
    have hpos : 0 < s.card := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  rw [← pow_succ, hc]
  exact (div_le_self (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) hden).trans hnum

theorem correction_abs_le {n r : ℕ} (hn : 0 < n) (hr : r < n) :
    |photonSignedCorrection n r| ≤ 2*(n : ℝ)*Real.exp (-(n : ℝ)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hr
  have hfac : (r.factorial : ℝ) ≤ (n : ℝ)^r :=
    (by exact_mod_cast Nat.factorial_le_pow r : (r.factorial : ℝ) ≤ (r : ℝ)^r).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _)
  unfold photonSignedCorrection
  rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.exp_pos _), abs_of_nonneg (show 0 ≤ (n : ℝ)+r+1 by positivity),
    abs_of_nonneg (show 0 ≤ (r.factorial : ℝ) by positivity),
    abs_of_nonneg (show 0 ≤ (n : ℝ)^r by positivity)]
  have hb : ((n : ℝ)+r+1)*(r.factorial : ℝ) ≤ (2*(n : ℝ))*((n : ℝ)^r) :=
    mul_le_mul (by linarith) hfac (by positivity) (by positivity)
  have hd := (div_le_iff₀ (show 0 < (n : ℝ)^r by positivity)).mpr hb
  simpa only [mul_comm (Real.exp (-(n : ℝ)))] using
    mul_le_mul_of_nonneg_left hd (Real.exp_pos (-(n : ℝ))).le

/-- A logarithmic tangent at eight bounds every allowed exponent uniformly.
Writing x = sqrt(n)/8 gives log(n) ≤ 11/5 + 2x. -/
private theorem correction_power_le {n d : ℕ} (hn : 64 ≤ n) (hd : d^2 ≤ n) :
    (n : ℝ)^(d+1) ≤ Real.exp ((3/5 : ℝ)*n) := by
  have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n : ℝ) := by linarith
  let x := Real.sqrt (n : ℝ) / 8
  have hx0 : 0 ≤ x := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
  have hx2 : (n : ℝ) = 64*x^2 := by
    dsimp [x]
    rw [div_pow, Real.sq_sqrt hn'.le]
    ring
  have hx : 1 ≤ x := by nlinarith [sq_nonneg (x-1), mul_nonneg hx0 (show 0 ≤ 1 by norm_num)]
  have hdx : (d : ℝ) ≤ 8*x := by
    apply le_of_sq_le_sq
    · have hd' : (d : ℝ)^2 ≤ n := by exact_mod_cast hd
      nlinarith
    · positivity
  have he : (64 : ℝ) ≤ Real.exp (21/5) := by
    have h := exp_lower_split 4 (x := 1/5) (by norm_num)
    have heq : ((4 : ℕ) : ℝ) + 1/5 = 21/5 := by norm_num
    rw [heq] at h
    exact (by norm_num : (64 : ℝ) ≤ (27/10)^4 *
      (1+1/5+(1/5)^2/2+(1/5)^3/6)).trans h
  have hlog64 : Real.log 64 ≤ 21/5 := by
    apply Real.exp_le_exp.mp
    simpa [Real.exp_log (by norm_num : 0 < (64 : ℝ))] using he
  have hl : Real.log (n : ℝ) ≤ 11/5 + 2*x := by
    rw [hx2, Real.log_mul (by norm_num) (pow_ne_zero _ (by linarith : x ≠ 0)), Real.log_pow]
    linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]
  have hd1 : ((d+1 : ℕ) : ℝ) ≤ 9*x := by push_cast; linarith
  have hlog : ((d+1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤ (3/5 : ℝ)*n := by
    calc
      _ ≤ (9*x)*(11/5+2*x) :=
        mul_le_mul hd1 hl (Real.log_nonneg (by linarith)) (by positivity)
      _ ≤ _ := by
        nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hx)]
  calc
    _ = Real.exp (((d+1 : ℕ) : ℝ) * Real.log (n : ℝ)) := by
      rw [Real.exp_nat_mul, Real.exp_log hn']
    _ ≤ _ := Real.exp_le_exp.mpr hlog

theorem partitionCorrectionGap_lower {n : ℕ} (hn : 64 ≤ n) (p : Nat.Partition n) :
    -(4*Real.exp (-((2/5 : ℝ)*n))) ≤ partitionCorrectionGap p := by
  let s := diagonalRows (partitionRows p)
  let d := s.card
  have hn0 : 0 < n := by omega
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn0
  have hd : d^2 ≤ n := diagonal_card_sq_le p
  have hdle : d ≤ n := by nlinarith
  have hshape :
      |∑ i ∈ s, normalizedFrobeniusResidue p i *
        photonSignedCorrection n (rowArm (partitionRows p) i - 1)| ≤
        2 * (n : ℝ)^(d+1) * Real.exp (-(n : ℝ)) := by
    by_cases he : d = 0
    · have hs : s = ∅ := Finset.card_eq_zero.mp he
      rw [hs, Finset.sum_empty, abs_zero]
      positivity
    have hds : d-1+1 = d := by omega
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ s, (n : ℝ)^(d-1)*(2*(n : ℝ)*Real.exp (-(n : ℝ))) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [abs_mul]
        have ha := partition_arm_pos p hi
        have hb := hookPair_le_size p hi hi
        exact mul_le_mul (residue_abs_le hn0 p hi) (correction_abs_le hn0 (by omega))
          (abs_nonneg _) (by positivity)
      _ = (d : ℝ)*((n : ℝ)^(d-1)*(2*(n : ℝ)*Real.exp (-(n : ℝ)))) := by
        simp only [Finset.sum_const, nsmul_eq_mul, d]
      _ ≤ (n : ℝ)*((n : ℝ)^(d-1)*(2*(n : ℝ)*Real.exp (-(n : ℝ)))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hdle) (by positivity)
      _ = _ := by
        have hh : (n : ℝ)^d = (n : ℝ)^(d-1)*(n : ℝ) := by
          rw [← pow_succ, hds]
        rw [pow_succ (n : ℝ) d, hh]
        ring
  have hrow := correction_abs_le (n := n) (r := n-1) hn0 (by omega)
  have hsize : (n : ℝ) ≤ (n : ℝ)^(d+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ hn' (show 1 ≤ d+1 by omega)
  have hc : |partitionCorrectionGap p| ≤ 4*(n : ℝ)^(d+1)*Real.exp (-(n : ℝ)) := by
    unfold partitionCorrectionGap
    apply (abs_sub _ _).trans
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsize (by norm_num : (0 : ℝ) ≤ 2))
      (Real.exp_pos (-(n : ℝ))).le
    linarith only [hshape, hrow, hm]
  have hc' := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (correction_power_le hn hd) (by norm_num : (0 : ℝ) ≤ 4))
    (Real.exp_pos (-(n : ℝ))).le)
  rw [mul_assoc (4 : ℝ) (Real.exp _), ← Real.exp_add,
    show (3/5 : ℝ)*(n : ℝ) + -(n : ℝ) = -((2/5 : ℝ)*n) by ring] at hc'
  exact neg_le_of_abs_le (hc.trans (by simpa only [mul_assoc] using hc'))

end A1C9.VirtualCharacter
