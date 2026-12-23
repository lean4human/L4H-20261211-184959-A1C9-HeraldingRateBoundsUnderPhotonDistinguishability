import PointwiseEndpoint

namespace A1C9.VirtualCharacter

private theorem poisson_cut_sums (n k : ℕ) :
    HasSum (fun j : ℕ => if j ≤ k then poissonWeight n j else 0)
      (∑ j ∈ Finset.range (k+1), poissonWeight n j) := by
  have hs : HasSum (fun j : ℕ => if j ≤ k then poissonWeight n j else 0)
      (∑ j ∈ Finset.range (k+1), (if j ≤ k then poissonWeight n j else 0)) :=
    hasSum_sum_of_ne_finset_zero (s := Finset.range (k+1)) (fun j hj => by
      have h : ¬j ≤ k := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
      simp [h])
  convert hs using 1
  apply Finset.sum_congr rfl
  intro j hj
  simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)]


/-- The same Poisson/tail comparison with an arbitrary central gain. -/
theorem partition_lower_of_forward_bounds_flexible {n : ℕ} (hn : 64 ≤ n) (p : Nat.Partition n)
    {gain : ℝ} (hg0 : 0 ≤ gain)
    (hmargin : uniformScaledLoss (n : ℝ) < (n : ℝ)*gain*(1-16/(n : ℝ)))
    (hpos : ∀ y : ℝ, 2/3 ≤ y → 0 ≤ forwardGap p y)
    (hwin : ∀ y : ℝ, 3/4 ≤ y → y ≤ 5/4 →
      gain ≤ forwardGap p y)
    (hhalf : ∀ y : ℝ, 1/2 ≤ y → y < 2/3 → -(4/9) ≤ forwardGap p y)
    (hthird : ∀ y : ℝ, 1/3 ≤ y → y < 1/2 → -19 ≤ forwardGap p y)
    (heighth : ∀ y : ℝ, 1/8 ≤ y → y < 1/3 → -577 ≤ forwardGap p y)
    (hsmall : ∀ y : ℝ, 0 ≤ y → y < 1/8 →
      -((3 : ℝ)*n*Real.exp ((n : ℝ)/4)) ≤ forwardGap p y)
    (hcorr : -(4*Real.exp (-((2/5 : ℝ)*n))) ≤ partitionCorrectionGap p) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  let G : ℝ := gain
  have hG : 0 ≤ G := hg0
  let A : ℝ := 3*n*Real.exp ((n : ℝ)/4)
  let cut (k j : ℕ) : ℝ := if j ≤ k then poissonWeight n j else 0
  let mass (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k+1), poissonWeight n j
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hcut (j k : ℕ) : 0 ≤ cut k j := by
    unfold cut
    split_ifs
    · unfold poissonWeight
      positivity
    · exact le_rfl
  have hwithin (j c d : ℕ) (hd : 0 < d) (hj : (j : ℝ)/n ≤ (c : ℝ)/d) :
      j ≤ c*n/d := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    have h := (div_le_iff₀ hn').mp hj
    have hm := mul_le_mul_of_nonneg_right h hd'.le
    rw [mul_right_comm ((c : ℝ)/d), div_mul_cancel₀ _ hd'.ne'] at hm
    exact_mod_cast hm
  have hpoint (j : ℕ) :
      G * (poissonWeight n j - 16 * (poissonWeight n j * (((j : ℝ)/n)-1)^2)) -
        (4/9)*cut (2*n/3) j - 19*cut (1*n/2) j -
        577*cut (1*n/3) j - A*cut (1*n/8) j ≤
          poissonWeight n j * forwardGap p ((j : ℝ)/n) := by
    let y : ℝ := (j : ℝ)/n
    have hy : 0 ≤ y := by dsimp [y]; positivity
    have hw : 0 ≤ poissonWeight n j := by unfold poissonWeight; positivity
    have hg (hy' : 3/4 ≤ y ∧ y ≤ 5/4) : G * (1 - 16*(y-1)^2) ≤ forwardGap p y := by
      exact (mul_le_of_le_one_right hG (by nlinarith [sq_nonneg (y-1)])).trans
        (hwin y hy'.1 hy'.2)
    have hneg (h : ¬(3/4 ≤ y ∧ y ≤ 5/4)) : G * (1 - 16*(y-1)^2) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hG
      have h' : y < 3/4 ∨ 5/4 < y := by
        by_cases hy : y < 3/4
        · exact Or.inl hy
        · exact Or.inr (lt_of_not_ge (fun hz => h ⟨le_of_not_gt hy, hz⟩))
      rcases h' with h | h
      · have hh : (1/4 : ℝ) ≤ 1-y := by linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hh)
          (show 0 ≤ 1-y+1/4 by linarith)]
      · have hh : (1/4 : ℝ) ≤ y-1 := by linarith
        nlinarith [mul_nonneg (sub_nonneg.mpr hh)
          (show 0 ≤ y-1+1/4 by linarith)]
    have l1 : 0 ≤ (4/9 : ℝ)*cut (2*n/3) j :=
      mul_nonneg (by norm_num) (hcut _ _)
    have l2 : 0 ≤ (19 : ℝ)*cut (1*n/2) j :=
      mul_nonneg (by norm_num) (hcut _ _)
    have l3 : 0 ≤ (577 : ℝ)*cut (1*n/3) j :=
      mul_nonneg (by norm_num) (hcut _ _)
    have l4 : 0 ≤ A*cut (1*n/8) j := mul_nonneg hA (hcut _ _)
    change G * (poissonWeight n j - 16 * (poissonWeight n j * (y-1)^2)) -
      (4/9)*cut (2*n/3) j - 19*cut (1*n/2) j - 577*cut (1*n/3) j -
      A*cut (1*n/8) j ≤ poissonWeight n j * forwardGap p y
    rw [show G * (poissonWeight n j - 16 * (poissonWeight n j * (y-1)^2)) =
      poissonWeight n j * (G * (1 - 16*(y-1)^2)) by ring]
    by_cases hwnd : 3/4 ≤ y ∧ y ≤ 5/4
    · have h := mul_le_mul_of_nonneg_left (hg hwnd) hw
      linarith
    have h := mul_nonpos_of_nonneg_of_nonpos hw (hneg hwnd)
    by_cases ht : 2/3 ≤ y
    · have h0 := mul_nonneg hw (hpos y ht)
      linarith
    · have ht' : y < 2/3 := lt_of_not_ge ht
      by_cases hh : 1/2 ≤ y
      · have hj := hwithin j 2 3 (by decide) ht'.le
        have h1 := mul_le_mul_of_nonneg_left (hhalf y hh ht') hw
        rw [show cut (2*n/3) j = poissonWeight n j by unfold cut; rw [ite_eq_left hj]]
        linarith
      · have hh' : y < 1/2 := lt_of_not_ge hh
        by_cases hthird' : 1/3 ≤ y
        · have hj := hwithin j 1 2 (by decide) (by simpa [y] using hh'.le)
          have h1 := mul_le_mul_of_nonneg_left (hthird y hthird' hh') hw
          rw [show cut (1*n/2) j = poissonWeight n j by unfold cut; rw [ite_eq_left hj]]
          linarith
        · have ht'' : y < 1/3 := lt_of_not_ge hthird'
          by_cases he : 1/8 ≤ y
          · have hj := hwithin j 1 3 (by decide) (by simpa [y] using ht''.le)
            have h1 := mul_le_mul_of_nonneg_left (heighth y he ht'') hw
            rw [show cut (1*n/3) j = poissonWeight n j by unfold cut; rw [ite_eq_left hj]]
            linarith
          · have he' : y < 1/8 := lt_of_not_ge he
            have hj := hwithin j 1 8 (by decide) (by simpa [y] using he'.le)
            have h1 := mul_le_mul_of_nonneg_left (hsmall y hy he') hw
            rw [show cut (1*n/8) j = poissonWeight n j by unfold cut; rw [ite_eq_left hj]]
            change poissonWeight n j * (-A) ≤ _ at h1
            linarith
  have hsum := ((((((hasSum_poissonWeight n).sub
      ((poisson_centered_second hn0).mul_left 16)).mul_left G).sub
      ((poisson_cut_sums n (2*n/3)).mul_left (4/9))).sub
      ((poisson_cut_sums n (1*n/2)).mul_left 19)).sub
      ((poisson_cut_sums n (1*n/3)).mul_left 577)).sub
      ((poisson_cut_sums n (1*n/8)).mul_left A)
  have hmain := Summable.tsum_le_tsum hpoint hsum.summable
    (poisson_forwardGap_summable hn0 p)
  rw [hsum.tsum_eq] at hmain
  have ht1 : mass (2*n/3) ≤ Real.exp (-((1/16 : ℝ)*n)) := poissonTail_two_thirds n
  have ht2 : mass (1*n/2) ≤ Real.exp (-((3/20 : ℝ)*n)) := poissonTail_half n
  have ht3 : mass (1*n/3) ≤ Real.exp (-((7/24 : ℝ)*n)) := poissonTail_third n
  have ht4 : mass (1*n/8) ≤ Real.exp (-((3/5 : ℝ)*n)) := poissonTail_eighth n
  have h4 := mul_le_mul_of_nonneg_left ht4 hA
  have hAeq : A*Real.exp (-((3/5 : ℝ)*n)) =
      3*n*Real.exp (-((7/20 : ℝ)*n)) := by
    dsimp [A]
    rw [mul_assoc, ← Real.exp_add]
    congr 1
    ring
  rw [hAeq] at h4
  have hweighted : G*(1 - 16*(1/(n : ℝ))) -
      ((4/9)*Real.exp (-((1/16 : ℝ)*n)) + 19*Real.exp (-((3/20 : ℝ)*n)) +
        577*Real.exp (-((7/24 : ℝ)*n)) + 3*n*Real.exp (-((7/20 : ℝ)*n))) ≤
      ∑' j : ℕ, poissonWeight n j * forwardGap p ((j : ℝ)/n) := by
    change G*(1 - 16*(1/(n : ℝ))) -
      (4/9)*mass (2*n/3) - 19*mass (1*n/2) - 577*mass (1*n/3) -
        A*mass (1*n/8) ≤ _ at hmain
    linarith only [ht1, ht2, ht3, h4, hmain]
  have hscaled := mul_le_mul_of_nonneg_left (add_le_add hweighted hcorr) hn'.le
  have he : (n : ℝ)*gain*(1-16/(n:ℝ)) - uniformScaledLoss (n:ℝ) ≤
      (n : ℝ)*((frobeniusScalar (partitionRows p) : ℝ)-(photonPolynomial n n : ℝ)) := by
    rw [partition_gap_eq_poisson hn0 p]
    convert hscaled using 1
    unfold uniformScaledLoss G
    field_simp [hn'.ne']
    ring
  have hmul : 0 < (n : ℝ)*((frobeniusScalar (partitionRows p):ℝ)-(photonPolynomial n n:ℝ)) :=
    (sub_pos.mpr hmargin).trans_le he
  exact_mod_cast sub_pos.mp (pos_of_mul_pos_right hmul hn'.le)

end A1C9.VirtualCharacter
