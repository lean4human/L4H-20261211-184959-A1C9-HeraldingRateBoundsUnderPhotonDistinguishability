import FrozenCentral
import ZeroOrdinateLoss

namespace A1C9.VirtualCharacter

theorem forwardGap_ge_on_nonneg {n : ℕ} (hn : 64 ≤ n)
    (p : Nat.Partition n) {y : ℝ} (hy : 0 ≤ y) :
    -(3*(n:ℝ)*Real.exp ((n:ℝ)/4)) ≤ forwardGap p y := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hn64 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
  have hsq := Real.sq_sqrt hn'.le
  have hs8 : 8 ≤ Real.sqrt (n:ℝ) := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.le)
      (show 0 ≤ 8+Real.sqrt (n:ℝ) by positivity)]
  have he : Real.exp (2*Real.sqrt (n:ℝ)) ≤ Real.exp ((n:ℝ)/4) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hs8) hs]
  have h0 := (partitionFrobeniusAt_abs_le_exp hn0 p hy).trans he
  have h1 := (partitionFrobeniusAt_abs_le_exp hn0 p
    (show 0 ≤ y+1/(n:ℝ) by positivity)).trans he
  have ha : partitionFrobeniusAt p y ≤ Real.exp ((n:ℝ)/4) := le_of_abs_le h0
  have hb : -Real.exp ((n:ℝ)/4) ≤ partitionFrobeniusAt p (y+1/(n:ℝ)) :=
    neg_le_of_abs_le h1
  have hD : -(2*(n:ℝ)*Real.exp ((n:ℝ)/4)) ≤ partitionForwardDifference p y := by
    unfold partitionForwardDifference
    have h := mul_le_mul_of_nonneg_left
      (show -(2*Real.exp ((n:ℝ)/4)) ≤
        partitionFrobeniusAt p (y+1/(n:ℝ)) - partitionFrobeniusAt p y by linarith)
      hn'.le
    linarith only [h]
  have hrow : rowForwardDifference n y ≤ 1 := by
    unfold rowForwardDifference
    exact div_le_self (by norm_num) (one_le_mul_of_one_le_of_one_le
      (by linarith) (by linarith [show 0 ≤ 1/(n:ℝ) by positivity]))
  have hne : 1 ≤ (n:ℝ)*Real.exp ((n:ℝ)/4) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_exp (by positivity))
  unfold forwardGap
  linarith only [hD,hrow,hne]

/-- All six pointwise premises for the exact checked Poisson consumer. -/
theorem partition_lower_four_diagonal_ge64 {n : ℕ} (hn : 64 ≤ n) (p : Nat.Partition n)
    (hd : 4 ≤ (diagonalRows (partitionRows p)).card) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  have hn0 : 0 < n := by omega
  exact partition_lower_of_pointwise_forwardGap hn p
    (fun _ hy => forwardGap_nonneg_two_thirds hn0 p hy)
    (fun _ hy hz => forwardGap_central_four_diagonal hn p hd hy hz)
    (fun _ hy _ => forwardGap_ge_on_half hn0 p hy)
    (fun _ hy _ => forwardGap_ge_on_third hn0 p hy)
    (fun _ hy _ => forwardGap_ge_on_eighth hn0 p hy)
    (fun _ hy _ => forwardGap_ge_on_nonneg hn p hy)

/-- Exact lower premise of the frozen spectral consumer, with only the
earlier finite and at-most-three-diagonal branches remaining as inputs. -/
theorem partition_lower_of_small_and_few
    (hSmall : ∀ n : ℕ, 2 < n → n < 64 → ∀ p : Nat.Partition n,
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p))
    (hFew : ∀ n : ℕ, 64 ≤ n → ∀ p : Nat.Partition n,
      (diagonalRows (partitionRows p)).card ≤ 3 →
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p)) :
    ∀ n : ℕ, 2 < n → ∀ p : Nat.Partition n,
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_ranges hSmall hFew
    (fun _ hn p hd => (partition_lower_four_diagonal_ge64 hn p hd).le)

end A1C9.VirtualCharacter
