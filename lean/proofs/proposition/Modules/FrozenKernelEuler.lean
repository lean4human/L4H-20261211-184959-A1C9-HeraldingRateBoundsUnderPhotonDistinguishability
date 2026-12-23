import FrozenDistinct

open scoped BigOperators Polynomial Classical
open Polynomial

namespace A1C9.VirtualCharacter

noncomputable def fixedIndicator {I : Type} (s : Equiv.Perm I) (i : I) : ℚ :=
  if i = s i then 1 else 0

/-- The full polynomial whose erased products occur in the literal kernel. -/
noncomputable def matchingPolynomial {I : Type} [Fintype I] {L : Type}
    (a b : I → L) : ℚ[X] :=
  ∑ s : Equiv.Perm I, if ∀ i, a i = b (s i) then
    ∏ i : I, (C (fixedIndicator s i) - X)
  else 0

private theorem weight_eq_eval_euler {I : Type} [Fintype I] (s : Equiv.Perm I) :
    A1C9.permutationWeight s =
      -(A1C9.inverseSize I) *
        (∏ i : I, (C (fixedIndicator s i) - X)).derivative.eval (A1C9.inverseSize I) := by
  classical
  unfold A1C9.permutationWeight
  rw [derivative_prod_finset, eval_finsetSum]
  simp only [derivative_sub, derivative_C, derivative_X, zero_sub,
    eval_neg, eval_prod, eval_sub, eval_C, eval_X,
    fixedIndicator, mul_neg, mul_one, Finset.sum_neg_distrib, neg_mul, neg_neg]

theorem frozen_kernel_eq_euler {I : Type} [Fintype I] (a b : I → ℕ) :
    A1C9.kernel a b =
      -(A1C9.inverseSize I) * (matchingPolynomial a b).derivative.eval (A1C9.inverseSize I) := by
  classical
  unfold A1C9.kernel matchingPolynomial
  rw [derivative_sum, eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : ∀ i, a i = b (s i)
  · rw [ite_eq_left h, ite_eq_left h, weight_eq_eval_euler]
  · rw [ite_eq_right h, ite_eq_right h, derivative_zero, eval_zero, mul_zero]

theorem frozen_translated_kernel_eq_euler {I : Type} [Fintype I] [AddCommGroup I]
    (a : I → ℕ) (g : I) :
    A1C9.kernel a (A1C9.translated A1C9.addTranslate g a) =
      -(A1C9.inverseSize I) *
        (matchingPolynomial a (fun i => a (i+g))).derivative.eval (A1C9.inverseSize I) :=
  frozen_kernel_eq_euler _ _

end A1C9.VirtualCharacter
