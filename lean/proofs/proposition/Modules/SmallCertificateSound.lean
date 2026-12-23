import SmallCertificateCore

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- Positive common denominator. Squaring makes sign bookkeeping independent
of the order of the arm index. -/
def armDen {h : ℕ} (a : Fin h → ℕ) (i : Fin h) : ℤ :=
  ∏ j ∈ Finset.univ.erase i, ((a i:ℤ)-(a j:ℤ))

def armScale {h : ℕ} (a : Fin h → ℕ) : ℤ := ∏ i, (armDen a i)^2

def armWeight {h : ℕ} (a : Fin h → ℕ) (i : Fin h) : ℤ :=
  armDen a i * ∏ j ∈ Finset.univ.erase i, (armDen a j)^2

theorem armScale_pos {h : ℕ} {a : Fin h → ℕ} (ha : Function.Injective a) :
    0 < armScale a := by
  unfold armScale armDen
  apply Finset.prod_pos
  intro i _
  apply sq_pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  exact sub_ne_zero.mpr (by exact_mod_cast (fun e => hne ((ha e).symm) : a i ≠ a j))

theorem armWeight_mul_den {h : ℕ} (a : Fin h → ℕ) (i : Fin h) :
    armWeight a i * armDen a i = armScale a := by
  unfold armWeight armScale
  rw [mul_right_comm, ← pow_two]
  exact Finset.mul_prod_erase _ (fun j => (armDen a j)^2) (Finset.mem_univ i)

def armCoeff {h : ℕ} (a : Fin h → ℕ) (g : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i, armWeight a i * g (a i) * (a i:ℤ)^(h-j)

theorem armCoeff_sum_eq {h : ℕ} (a : Fin h → ℕ) (g : ℕ → ℤ)
    (legs : List ℕ) (hl : legs.length = h) :
    (∑ j ∈ Finset.range (h+1), armCoeff a g j * (legElementary legs j:ℤ)) =
      ∑ i, armWeight a i * g (a i)*(List.map (fun b : ℕ => (a i:ℤ)+b) legs).prod := by
  simp only [armCoeff, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [legProduct_eq, Finset.mul_sum, hl]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Drop positive higher coefficients and pay the upper endpoint for each
negative coefficient. The degree-zero and linear terms are retained exactly. -/
def lowerArmEnvelope {h : ℕ} (a : Fin h → ℕ) (g : ℕ → ℤ)
    (U : ℕ → ℕ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (h+1),
    let w := armCoeff a g j
    w * (if j = 0 then 1 else if j = 1 then (m:ℤ)
      else if w < 0 then (U j:ℤ) else 0)

theorem lowerArmEnvelope_le {h : ℕ} (a : Fin h → ℕ) (g : ℕ → ℤ)
    (legs : List ℕ) (hl : legs.length = h) (U : ℕ → ℕ)
    (hU : ∀ j ≤ h, legElementary legs j ≤ U j) :
    lowerArmEnvelope a g U legs.sum ≤
      ∑ i, armWeight a i * g (a i)*(List.map (fun b : ℕ => (a i:ℤ)+b) legs).prod := by
  rw [← armCoeff_sum_eq a g legs hl]
  unfold lowerArmEnvelope
  apply Finset.sum_le_sum
  intro j hj
  dsimp only
  by_cases h0 : j = 0
  · subst j
    simp [legElementary_zero]
  by_cases h1 : j = 1
  · subst j
    simp [legElementary_one]
  have h := hU j (by have := Finset.mem_range.mp hj; omega)
  by_cases hw : armCoeff a g j < 0
  · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_left hw]
    exact mul_le_mul_of_nonpos_left (by exact_mod_cast h) hw.le
  · simp only [ite_eq_right h0, ite_eq_right h1, ite_eq_right hw, mul_zero]
    exact mul_nonneg (le_of_not_gt hw) (by positivity)

theorem coordinateScalar_lower_of_armEnvelope {n h : ℕ}
    (hn : 0 < n) (a : Fin h → ℕ) (legs : List ℕ) (hl : legs.length = h)
    (ha : Function.Injective a) (ha1 : ∀ i, 1 ≤ a i) (han : ∀ i, a i ≤ n)
    (U : ℕ → ℕ) (hU : ∀ j ≤ h, legElementary legs j ≤ U j)
    (hc : (n:ℤ)*armScale a * lowDiagonalWide n n ≤
      lowerArmEnvelope a (lowDiagonalWide n) U legs.sum) :
    photonPolynomial n n ≤ coordinateScalar n a (fun i => legs[i.val]?.getD 0) := by
  have hn' : (n:ℚ) ≠ 0 := by positivity
  have hs : 0 < (armScale a : ℚ) := by exact_mod_cast armScale_pos ha
  have hp : 0 < (n:ℚ)^n * (armScale a : ℚ) := mul_pos (by positivity) hs
  have hit := hc.trans (lowerArmEnvelope_le a _ legs hl U hU)
  have eqLeg (i : Fin h) :
      (List.map (fun b : ℕ => (a i:ℤ)+b) legs).prod =
        ∏ j : Fin h, ((a i:ℤ)+(legs[j.val]?.getD 0:ℕ)) := by
    subst h
    have he : List.ofFn (fun j : Fin legs.length => legs[j.val]?.getD 0) = legs := by
      apply List.ext_getElem
      · simp
      · intro k hk hk'
        simp only [List.getElem_ofFn, List.getElem?_eq_getElem hk', Option.getD_some]
    nth_rw 1 [← he]
    simp only [List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  have hcast :
      (n:ℚ)*(armScale a:ℚ)*(lowDiagonalWide n n:ℚ) ≤
        ∑ i, (armWeight a i:ℚ)*(lowDiagonalWide n (a i):ℚ)*
          ∏ j : Fin h, ((a i:ℚ)+(legs[j.val]?.getD 0:ℕ)) := by
    simp only [eqLeg] at hit
    exact_mod_cast hit
  rw [lowDiagonalWide_eq (by omega : 1 ≤ n) le_rfl] at hcast
  simp_rw [lowDiagonalWide_eq (ha1 _) (han _)] at hcast
  apply le_of_mul_le_mul_left _ hp
  rw [lowDiagonalG_at_size hn]
  unfold coordinateScalar
  have hright :
      ((n:ℚ)^n*(armScale a:ℚ)) *
          ((∑ i, ((∏ j : Fin h, ((a i:ℚ)+(legs[j.val]?.getD 0:ℕ))) /
            ∏ j ∈ Finset.univ.erase i, ((a i:ℚ)-(a j:ℚ))) *
            photonMoment n (a i-1)) / (n:ℚ)) =
        ∑ i, (armWeight a i:ℚ)*((n:ℚ)^n*lowDiagonalG n (a i))*
          ∏ j : Fin h, ((a i:ℚ)+(legs[j.val]?.getD 0:ℕ)) := by
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    have he : (armDen a i:ℚ) = ∏ j ∈ Finset.univ.erase i, ((a i:ℚ)-(a j:ℚ)) := by
      simp [armDen]
    rw [← he]
    have hden : (armDen a i:ℚ) ≠ 0 := by
      suffices hz : armDen a i ≠ 0 by exact_mod_cast hz
      unfold armDen
      exact Finset.prod_ne_zero_iff.mpr (fun j hj =>
        sub_ne_zero.mpr (by exact_mod_cast (fun e =>
          (Finset.mem_erase.mp hj).1 ((ha e).symm) : a i ≠ a j)))
    have hw : (armWeight a i:ℚ)*(armDen a i:ℚ) = (armScale a:ℚ) := by
      exact_mod_cast armWeight_mul_den a i
    rw [← hw]
    unfold lowDiagonalG
    field_simp
  rw [hright]
  linarith only [hcast]

end A1C9.VirtualCharacter
