import CentralComparison
import FrobeniusScalar
import FrozenLowerEndpoint

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

open A1C9

theorem wordSpectralIdentification (I : Type) [Fintype I] :
    WordSpectralIdentification I := by
  classical
  intro q x hx
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let rho := (wordRep (I := I) q).comp e.permCongrHom.toMonoidHom
  have he : frozenCentral rho = frozenCentral (wordRep (I := I) q) := by
    unfold frozenCentral
    apply Fintype.sum_equiv e.permCongr
    intro s
    rw [permutationWeight_siteEquiv]
    rfl
  have h := frozenCentral_eigenvalue_eq_partitionScalar rho (he.symm ▸ hx)
  obtain ⟨p, hp⟩ := h
  refine ⟨p, ?_⟩
  rw [partitionScalar_eq_frobeniusScalar] at hp
  simpa only [Complex.ofReal_re, Complex.ratCast_re] using congrArg Complex.re hp

theorem frozen_pure_lower {I : Type} [Fintype I] [AddCommGroup I]
    (hn : 2 < Fintype.card I) (a : I → ℕ) :
    idealRate (addTranslate : I → I → I) ≤ symmetrizedRate addTranslate a :=
  frozen_pure_lower_of_spectrum hn (wordSpectralIdentification I) a

theorem frozen_mixture_lower {I : Type} [Fintype I] [AddCommGroup I]
    (hn : 2 < Fintype.card I) (a : I → ℕ) (k : ℕ) (hk : k ≤ Fintype.card I) :
    (∀ q : ℕ, 0 < q →
      inverseSize I * idealRate (addTranslate : I → I → I) ≤ rateMean (errorInputs I q k)
        (fun labels => heraldingRate addTranslate (fun i => (labels i).val))) ∧
    inverseSize I * idealRate (addTranslate : I → I → I) ≤
      rateMean (supportInputs I k) (supportedHeraldingRate addTranslate a) :=
  frozen_mixture_lower_of_pure_lower hn (frozen_pure_lower hn) a k hk

end A1C9.VirtualCharacter
