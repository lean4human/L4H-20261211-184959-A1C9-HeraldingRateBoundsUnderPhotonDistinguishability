import IdentityKernelGlue

open scoped BigOperators Polynomial Classical
open Polynomial

namespace A1C9.VirtualCharacter

open A1C9

variable {I : Type} [Fintype I] [AddCommGroup I]

theorem frozen_identity_gap (a : I → ℕ) (hn : 9 ≤ Fintype.card I) :
    kernel a a ≤ upperIdentityValue (Fintype.card I) -
      upperGapCoeff (Fintype.card I) * (collisionCount a : ℚ) := by
  classical
  let n := Fintype.card I
  let z : ℚ := 1 / ((n : ℚ)-1)
  let P := ∏ l, identityFactor (labelMultiplicity a l)
  have hn1 : 1 ≤ n := by omega
  have hz : (z : ℝ) = curvatureLimit n := by
    simp [z, curvatureLimit, Nat.cast_sub hn1]
  have hz0 : (0 : ℝ) ≤ (z : ℝ) := by
    have hnq : (9 : ℚ) ≤ n := by exact_mod_cast hn
    have : 0 ≤ z := div_nonneg (by norm_num) (by linarith)
    exact_mod_cast this
  have hcap (l : ↥(usedLabels a)) : labelMultiplicity a l ≤ n :=
    Finset.card_le_univ _
  have he : (P.map (algebraMap ℚ ℝ)) = ∏ l, realIdentityFactor (labelMultiplicity a l) := by
    unfold P realIdentityFactor
    rw [Polynomial.map_prod]
  have hf := identityProduct_euler_gap (labelMultiplicity a) n hn hcap (z : ℝ)
    (show (z : ℝ) ∈ Set.Icc 0 (curvatureLimit n) from ⟨hz0, hz.le⟩)
  dsimp only at hf
  rw [← he, derivative_map] at hf
  have hev (p : ℚ[X]) : (p.map (algebraMap ℚ ℝ)).eval (z : ℝ) = (p.eval z : ℚ) :=
    eval_map_apply (algebraMap ℚ ℝ) z
  rw [hev, hev] at hf
  have hB : (∑ l, ((labelMultiplicity a l).choose 2 : ℝ)) = ((collisionCount a : ℚ) : ℝ) := by
    unfold collisionCount
    push_cast
    rfl
  rw [hB] at hf
  have hgap : P.eval z - z*P.derivative.eval z ≤ 1 - (collisionCount a : ℚ)*z^2/4 := by
    exact_mod_cast hf
  have hD : 0 ≤ upperIdentityValue n := by
    have hnq : (9 : ℚ) ≤ n := by exact_mod_cast hn
    unfold upperIdentityValue
    apply pow_nonneg
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (n : ℚ))).mpr (by linarith))
  rw [frozen_identity_kernel_eq_normalized a hn]
  change upperIdentityValue n * (P.eval z - z*P.derivative.eval z) ≤ _
  refine (mul_le_mul_of_nonneg_left hgap hD).trans_eq ?_
  change upperIdentityValue n * (1 - (collisionCount a : ℚ)*z^2/4) =
    upperIdentityValue n - upperGapCoeff n * (collisionCount a : ℚ)
  unfold upperGapCoeff z
  have hnq : (9 : ℚ) ≤ n := by exact_mod_cast hn
  have hne : (n : ℚ)-1 ≠ 0 := by linarith
  field_simp

theorem frozen_pure_upper_ge_nine (a ds : I → ℕ)
    (hds : Function.Injective ds) (hn : 9 ≤ Fintype.card I) :
    symmetrizedRate addTranslate a ≤ symmetrizedRate addTranslate ds :=
  frozen_pure_upper_ge_nine_of_identity_gap a ds hds hn (frozen_identity_gap a hn)

end A1C9.VirtualCharacter
