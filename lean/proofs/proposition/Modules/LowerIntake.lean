import PartitionCoordinates
import UniformLoss

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- The finite and large-size branches discharged by the analytic and
arithmetic evidence feed the exact lower hypothesis of FrozenSpectralConsumer. -/
theorem partition_lower_of_ranges
    (hSmall : ∀ n : ℕ, 2 < n → n < 64 → ∀ p : Nat.Partition n,
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p))
    (hFew : ∀ n : ℕ, 64 ≤ n → ∀ p : Nat.Partition n,
      (diagonalRows (partitionRows p)).card ≤ 3 →
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p))
    (hMany : ∀ n : ℕ, 64 ≤ n → ∀ p : Nat.Partition n,
      4 ≤ (diagonalRows (partitionRows p)).card →
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p)) :
    ∀ n : ℕ, 2 < n → ∀ p : Nat.Partition n,
      photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  intro n hn p
  by_cases h64 : 64 ≤ n
  · by_cases h3 : (diagonalRows (partitionRows p)).card ≤ 3
    · exact hFew n h64 p h3
    · exact hMany n h64 p (by omega)
  · exact hSmall n hn (by omega) p

/-- The real-valued normalized gain and losses refer directly to the
frozen partition scalar, with its original rational normalization. -/
theorem partition_lower_of_scaled_gap {n : ℕ} (hn : 64 ≤ n) (p : Nat.Partition n)
    (hgap : uniformScaledGain (n : ℝ) - uniformScaledLoss (n : ℝ) ≤
      (n : ℝ) * ((frobeniusScalar (partitionRows p) : ℝ) -
        (photonPolynomial n n : ℝ))) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  have hn' : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hmargin := uniform_scaled_margin hn'
  have hmul : 0 < (n : ℝ) * ((frobeniusScalar (partitionRows p) : ℝ) -
      (photonPolynomial n n : ℝ)) := (sub_pos.mpr hmargin).trans_le hgap
  have hd := pos_of_mul_pos_right hmul (show 0 ≤ (n : ℝ) by positivity)
  exact_mod_cast sub_pos.mp hd

end A1C9.VirtualCharacter
