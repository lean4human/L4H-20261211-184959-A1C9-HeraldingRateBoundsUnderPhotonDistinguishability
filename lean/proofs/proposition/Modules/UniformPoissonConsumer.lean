import CorrectionBound

namespace A1C9.VirtualCharacter

/-- Supply the six real pointwise bounds for the exact rational product.
The Poisson average, tail loss and signed moment correction are proved here. -/
theorem partition_lower_of_pointwise_forwardGap {n : ℕ} (hn : 64 ≤ n) (p : Nat.Partition n)
    (hpos : ∀ y : ℝ, 2/3 ≤ y → 0 ≤ forwardGap p y)
    (hwin : ∀ y : ℝ, 3/4 ≤ y → y ≤ 5/4 →
      (6/(5*(n : ℝ)))*(1-12/(n : ℝ)) ≤ forwardGap p y)
    (hhalf : ∀ y : ℝ, 1/2 ≤ y → y < 2/3 → -(4/9) ≤ forwardGap p y)
    (hthird : ∀ y : ℝ, 1/3 ≤ y → y < 1/2 → -19 ≤ forwardGap p y)
    (heighth : ∀ y : ℝ, 1/8 ≤ y → y < 1/3 → -577 ≤ forwardGap p y)
    (hsmall : ∀ y : ℝ, 0 ≤ y → y < 1/8 →
      -((3 : ℝ)*n*Real.exp ((n : ℝ)/4)) ≤ forwardGap p y) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) :=
  partition_lower_of_forward_bounds hn p hpos hwin hhalf hthird heighth hsmall
    (partitionCorrectionGap_lower hn p)

end A1C9.VirtualCharacter
