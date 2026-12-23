import FrozenKernelEuler

open scoped BigOperators Classical Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

section Fibers

variable {I L : Type} [Fintype I] [Fintype L]

/-- A permutation compatible with two words is precisely independent
bijections between corresponding label fibers. -/
noncomputable def matchingFiberEquiv (a b : I → L) :
    {s : Equiv.Perm I // ∀ i, a i = b (s i)} ≃
      (∀ l : L, {i // a i = l} ≃ {i // b i = l}) where
  toFun s l := s.val.subtypeEquiv (fun i => by rw [← s.property i])
  invFun e := ⟨Equiv.ofFiberEquiv e, fun i => (Equiv.ofFiberEquiv_map e i).symm⟩
  left_inv s := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    rfl
  right_inv e := by
    funext l
    apply Equiv.ext
    rintro ⟨i, hi⟩
    subst l
    rfl

/-- The local factor for a bijection on the sites of one label. -/
noncomputable def fiberPolynomial (a b : I → L) (l : L) : ℚ[X] :=
  ∑ e : ({i // a i = l} ≃ {i // b i = l}),
    ∏ i : {i // a i = l}, (C (if i.val = (e i).val then (1 : ℚ) else 0) - X)

theorem matchingPolynomial_eq_fiberProduct (a b : I → L) :
    matchingPolynomial a b = ∏ l, fiberPolynomial a b l := by
  classical
  unfold matchingPolynomial fiberPolynomial
  rw [← Finset.sum_filter, Fintype.prod_sum]
  rw [Finset.sum_subtype _ (fun s : Equiv.Perm I => Finset.mem_filter_univ s)]
  apply Fintype.sum_equiv (matchingFiberEquiv a b)
  intro s
  rw [← Fintype.prod_sigma']
  refine Fintype.prod_equiv (Equiv.sigmaFiberEquiv a).symm _ _ ?_
  intro i
  rfl

end Fibers
end A1C9.VirtualCharacter
