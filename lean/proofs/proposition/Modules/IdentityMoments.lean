import TranslationMoment

open scoped BigOperators Classical Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [AddCommGroup I]

theorem labelAgreement_zero (a : I → ℕ) (l : ↥(usedLabels a)) :
    labelAgreement a 0 l = labelMultiplicity a l := by
  classical
  unfold labelAgreement labelMultiplicity
  have he : (fun i => usedWord a (i + (0 : I))) = usedWord a := by
    funext i
    rw [add_zero]
  rw [he]
  simp [commonSites]

theorem frozen_identity_kernel_eq_moments (a : I → ℕ) :
    let q := A1C9.inverseSize I
    let m := labelMultiplicity a
    A1C9.kernel a a =
      ∑ l : ↥(usedLabels a), q * (m l : ℚ) * factorialMoment q 1 (m l-1) *
        ∏ w ∈ (Finset.univ : Finset ↥(usedLabels a)).erase l,
          factorialMoment q 0 (m w) := by
  classical
  dsimp only
  have hz : A1C9.translated A1C9.addTranslate (0 : I) a = a := by
    funext i
    exact congrArg a (add_zero i)
  nth_rw 2 [← hz]
  rw [frozen_translated_kernel_eq_agreement]
  simp only [labelAgreement_zero]
  have h (l : ↥(usedLabels a)) :
      agreementPolynomial (labelMultiplicity a l) (labelMultiplicity a l) =
        momentPoly 0 (labelMultiplicity a l) := by
    rw [agreementPolynomial_eq_momentPoly _ _ le_rfl, Nat.sub_self, pow_zero, one_mul]
  simp_rw [h]
  rw [derivative_momentProduct (fun _ => 0)]
  simp only [zero_add, neg_mul, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib, neg_neg, mul_assoc]

end A1C9.VirtualCharacter
