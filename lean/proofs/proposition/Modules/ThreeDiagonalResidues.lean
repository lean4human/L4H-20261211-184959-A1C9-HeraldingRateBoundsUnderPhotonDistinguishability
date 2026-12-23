import LowDiagonalSecants

open scoped BigOperators

namespace A1C9.VirtualCharacter

def threePoleP (q r s x : ℚ) : ℚ := (x+q)*(x+r)*(x+s)

def threePoleC (b c q r s : ℚ) : ℚ :=
  b^2+b*c+c^2+(b+c)*(q+r+s)+(q*r+q*s+r*s)

def threePoleB (h b c : ℚ) : ℚ := h^2+h*(b+c)+b^2-b*c+c^2

theorem threePoleC_cap (a b c q r s n : ℚ)
    (hsum : a+b+c+q+r+s = n) :
    3*threePoleC b c q r s ≤ threePoleB (n-a) b c := by
  rw [← hsum]
  unfold threePoleC threePoleB
  nlinarith only [sq_nonneg (q-r), sq_nonneg (q-s), sq_nonneg (r-s)]

theorem threePole_residues {a b c q r s n Ga Gb Gc : ℚ}
    (hab : b < a) (hbc : c < b) (hsum : a+b+c+q+r+s = n) :
    threePoleP q r s a*Ga/((a-b)*(a-c)) +
    threePoleP q r s b*Gb/((b-a)*(b-c)) +
    threePoleP q r s c*Gc/((c-a)*(c-b)) =
      n*Ga - threePoleC b c q r s*((Gb-Ga)/(a-b)) +
        threePoleP q r s c*(((Gc-Gb)/(b-c)-(Gb-Ga)/(a-b))/(a-c)) := by
  have hac := hbc.trans hab
  have h₁ : a-b ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h₂ : a-c ≠ 0 := sub_ne_zero.mpr hac.ne'
  have h₃ : b-c ≠ 0 := sub_ne_zero.mpr hbc.ne'
  have h₄ : b-a ≠ 0 := sub_ne_zero.mpr hab.ne
  have h₅ : c-a ≠ 0 := sub_ne_zero.mpr hac.ne
  have h₆ : c-b ≠ 0 := sub_ne_zero.mpr hbc.ne
  rw [← hsum]
  unfold threePoleP threePoleC
  field_simp
  ring

theorem twoPole_residues {a b q r n Ga Gb : ℚ}
    (hab : b < a) (hsum : a+b+q+r = n) :
    (a+q)*(a+r)*Ga/(a-b) + (b+q)*(b+r)*Gb/(b-a) =
      n*Ga - (b+q)*(b+r)*((Gb-Ga)/(a-b)) := by
  have h₁ : a-b ≠ 0 := sub_ne_zero.mpr hab.ne'
  have h₂ : b-a ≠ 0 := sub_ne_zero.mpr hab.ne
  rw [← hsum]
  field_simp
  ring

private theorem eraseZeroThree : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by
  decide

private theorem eraseOneThree : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by
  decide

private theorem eraseTwoThree : (Finset.univ : Finset (Fin 3)).erase 2 = {0,1} := by
  decide

theorem coordinateScalar_three_explicit (n : ℕ) (arm leg : Fin 3 → ℕ) :
    coordinateScalar n arm leg =
      threePoleP (leg 0) (leg 1) (leg 2) (arm 0)*lowDiagonalG n (arm 0) /
        (((arm 0 : ℚ)-arm 1)*((arm 0 : ℚ)-arm 2)) +
      threePoleP (leg 0) (leg 1) (leg 2) (arm 1)*lowDiagonalG n (arm 1) /
        (((arm 1 : ℚ)-arm 0)*((arm 1 : ℚ)-arm 2)) +
      threePoleP (leg 0) (leg 1) (leg 2) (arm 2)*lowDiagonalG n (arm 2) /
        (((arm 2 : ℚ)-arm 0)*((arm 2 : ℚ)-arm 1)) := by
  have h12 : (1 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  have h01 : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  simp only [coordinateScalar, Fin.sum_univ_three, Fin.prod_univ_three,
    eraseZeroThree, eraseOneThree, eraseTwoThree, Finset.prod_insert h12,
    Finset.prod_insert h02, Finset.prod_insert h01, Finset.prod_singleton,
    lowDiagonalG, threePoleP]
  ring

theorem coordinateScalar_three_lower {n : ℕ} (hn : 0 < n)
    (arm leg : Fin 3 → ℕ) (hab : arm 1 < arm 0) (hbc : arm 2 < arm 1)
    (hsum : arm 0+arm 1+arm 2+leg 0+leg 1+leg 2 = n)
    (hG : lowDiagonalG n (arm 0) ≤ lowDiagonalG n (arm 1))
    (hconv : ∀ k, arm 2 ≤ k → k+1 < arm 0 →
      lowDiagonalG n (k+1)-lowDiagonalG n (k+2) ≤ lowDiagonalG n k-lowDiagonalG n (k+1))
    (hbudget : threePoleB ((n : ℚ)-arm 0) (arm 1) (arm 2) *
        (lowDiagonalG n (arm 1)-lowDiagonalG n (arm 0)) <
      3*(n : ℚ)*((arm 0 : ℚ)-arm 1)*
        (lowDiagonalG n (arm 0)-lowDiagonalG n n)) :
    photonPolynomial n n < coordinateScalar n arm leg := by
  have hab' : (arm 1 : ℚ) < arm 0 := by exact_mod_cast hab
  have hbc' : (arm 2 : ℚ) < arm 1 := by exact_mod_cast hbc
  have hn' : (arm 0 : ℚ)+arm 1+arm 2+leg 0+leg 1+leg 2 = n := by exact_mod_cast hsum
  have hs := ordered_secants_of_adjacent hbc hab hconv
  have hs0 : 0 ≤ (lowDiagonalG n (arm 1)-lowDiagonalG n (arm 0)) /
      ((arm 0 : ℚ)-arm 1) := div_nonneg (sub_nonneg.mpr hG) (sub_pos.mpr hab').le
  have hrem : 0 ≤ threePoleP (leg 0) (leg 1) (leg 2) (arm 2) *
        (((lowDiagonalG n (arm 2)-lowDiagonalG n (arm 1))/((arm 1 : ℚ)-arm 2)-
          (lowDiagonalG n (arm 1)-lowDiagonalG n (arm 0))/((arm 0 : ℚ)-arm 1))/
          ((arm 0 : ℚ)-arm 2)) := by
    apply mul_nonneg
    · unfold threePoleP
      positivity
    · exact div_nonneg (sub_nonneg.mpr hs) (sub_pos.mpr (hbc'.trans hab')).le
  have hc := mul_le_mul_of_nonneg_right (threePoleC_cap _ _ _ _ _ _ _ hn') hs0
  have hbudget' :
      threePoleB ((n : ℚ)-arm 0) (arm 1) (arm 2) *
        ((lowDiagonalG n (arm 1)-lowDiagonalG n (arm 0))/((arm 0 : ℚ)-arm 1)) <
      3*(n : ℚ)*(lowDiagonalG n (arm 0)-lowDiagonalG n n) := by
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ (sub_pos.mpr hab')).mpr
    linarith only [hbudget]
  rw [lowDiagonalG_at_size hn, coordinateScalar_three_explicit,
    threePole_residues hab' hbc' hn']
  linarith only [hc, hbudget', hrem]

end A1C9.VirtualCharacter
