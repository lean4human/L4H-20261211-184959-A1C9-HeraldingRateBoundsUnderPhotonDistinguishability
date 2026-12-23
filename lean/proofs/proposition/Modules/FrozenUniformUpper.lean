import UpperShiftBudget
import IdentityEndpointBudget

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

open A1C9

variable {I : Type} [Fintype I] [AddCommGroup I]

/-- The all-word upper comparison at order at least nine from the identity deficit. -/
theorem frozen_pure_upper_ge_nine_of_identity_gap (a ds : I → ℕ)
    (hds : Function.Injective ds) (hn : 9 ≤ Fintype.card I)
    (hgap : kernel a a ≤ upperIdentityValue (Fintype.card I) -
      upperGapCoeff (Fintype.card I) * (collisionCount a : ℚ)) :
    symmetrizedRate addTranslate a ≤ symmetrizedRate addTranslate ds := by
  let n := Fintype.card I
  by_cases ha : Function.Injective a
  · rw [frozen_distinct_rate a ha, frozen_distinct_rate ds hds]
  have hB : (1 : ℚ) ≤ collisionCount a := by
    exact_mod_cast (collisionCount_pos_of_not_injective a ha)
  apply frozen_pure_upper_of_kernel_budget a ds hds (by omega)
    (upperBeta n) (upperTau n) (upperBeta_nonneg n hn) (upperTau_nonneg n)
    (fun g hg => frozen_odd_deficit_budget a g hn hg)
  change kernel a a + upperBeta n * ((2 * collisionCount a : ℕ) : ℚ) +
      (n : ℚ) * upperTau n ≤ upperIdentityValue n + upperDistinctCorrection n
  have h := upper_gap_pays_budgets n (collisionCount a : ℚ) hn hB
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith

end A1C9.VirtualCharacter
