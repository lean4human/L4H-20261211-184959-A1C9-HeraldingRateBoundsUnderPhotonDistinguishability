import MomentPolynomials
import UpperMomentBounds

open scoped BigOperators Classical Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [AddCommGroup I]

noncomputable def labelDeficit (a : I → ℕ) (g : I) (l : ↥(usedLabels a)) : ℕ :=
  labelMultiplicity a l - labelAgreement a g l

noncomputable def deficitCount (a : I → ℕ) (g : I) : ℕ :=
  ∑ l : ↥(usedLabels a), labelDeficit a g l

theorem labelAgreement_le_multiplicity (a : I → ℕ) (g : I) (l : ↥(usedLabels a)) :
    labelAgreement a g l ≤ labelMultiplicity a l := by
  classical
  exact (Finset.card_filter_le _ _).trans_eq (by simp [labelMultiplicity])

theorem derivative_momentProduct {L : Type} [Fintype L] [DecidableEq L] (j c : L → ℕ) (q : ℚ) :
    (∏ l, momentPoly (j l) (c l)).derivative.eval q =
      -(∑ l, (c l : ℚ) * factorialMoment q (j l+1) (c l-1) *
        ∏ w ∈ (Finset.univ : Finset L).erase l, factorialMoment q (j w) (c w)) := by
  classical
  rw [derivative_prod_finset, eval_finsetSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro l _
  rw [eval_mul, momentPoly_derivative, eval_neg, mul_neg, eval_prod]
  rw [show (c l • momentPoly (j l+1) (c l-1)).eval q =
      c l • (momentPoly (j l+1) (c l-1)).eval q from
    map_nsmul (evalRingHom q).toAddMonoidHom _ _]
  simp only [nsmul_eq_mul, momentPoly_eval]
  ring

theorem frozen_translated_kernel_eq_moments (a : I → ℕ) (g : I)
    (hd : 0 < deficitCount a g) :
    let q := A1C9.inverseSize I
    let j := labelDeficit a g
    let c := labelAgreement a g
    let d := deficitCount a g
    A1C9.kernel a (A1C9.translated A1C9.addTranslate g a) =
      (-q)^d * (-(d : ℚ) * (∏ l, factorialMoment q (j l) (c l)) +
        ∑ l : ↥(usedLabels a), q * (c l : ℚ) * factorialMoment q (j l+1) (c l-1) *
          ∏ w ∈ (Finset.univ : Finset ↥(usedLabels a)).erase l,
            factorialMoment q (j w) (c w)) := by
  classical
  dsimp only
  rw [frozen_translated_kernel_eq_agreement]
  have he (l : ↥(usedLabels a)) :=
    agreementPolynomial_eq_momentPoly _ _ (labelAgreement_le_multiplicity a g l)
  simp_rw [he]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  change -(A1C9.inverseSize I) *
    (((-X) ^ deficitCount a g) * ∏ l, momentPoly (labelDeficit a g l)
      (labelAgreement a g l)).derivative.eval (A1C9.inverseSize I) = _
  rw [derivative_mul, eval_add, eval_mul, eval_mul, derivative_pow,
    eval_mul, eval_mul, eval_C, eval_pow, eval_pow, derivative_neg, derivative_X]
  simp only [eval_neg, eval_X, eval_one, eval_prod, momentPoly_eval,
    derivative_momentProduct]
  let q := A1C9.inverseSize I
  have hp : (-q) ^ deficitCount a g = (-q) ^ (deficitCount a g-1) * (-q) := by
    rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt hd)]
  have hs : (∑ l : ↥(usedLabels a), q * (labelAgreement a g l : ℚ) *
      factorialMoment q (labelDeficit a g l+1) (labelAgreement a g l-1) *
        ∏ w ∈ (Finset.univ : Finset ↥(usedLabels a)).erase l,
          factorialMoment q (labelDeficit a g w) (labelAgreement a g w)) =
      q * ∑ l : ↥(usedLabels a), (labelAgreement a g l : ℚ) *
        factorialMoment q (labelDeficit a g l+1) (labelAgreement a g l-1) *
          ∏ w ∈ (Finset.univ : Finset ↥(usedLabels a)).erase l,
            factorialMoment q (labelDeficit a g w) (labelAgreement a g w) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    ring
  rw [hs, hp]
  refine (show ∀ q v d P S : ℚ,
      (-q) * (d * v * (-1) * P + (v * (-q)) * (-S)) =
        (v * (-q)) * (-d * P + q * S) from by intros; ring) _ _ _ _ _

end A1C9.VirtualCharacter
