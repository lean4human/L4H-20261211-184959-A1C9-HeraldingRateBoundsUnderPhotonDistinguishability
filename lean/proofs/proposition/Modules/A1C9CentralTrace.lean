import A1C9CentralKernel
import Mathlib.RepresentationTheory.FinGroupCharZero

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [DecidableEq I]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
theorem frozenCentral_trace (ρ : Representation ℂ (Equiv.Perm I) V) :
    LinearMap.trace ℂ V (frozenCentral ρ) =
      ∑ σ : Equiv.Perm I, (A1C9.permutationWeight σ : ℂ) * ρ.character σ := by
  unfold frozenCentral Representation.character
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The actual scalar is the normalized character trace whenever centrality
has been converted to scalarity by Schur's lemma. -/
theorem frozenCentral_scalar_eq_trace (ρ : Representation ℂ (Equiv.Perm I) V)
    (z : ℂ) (hn : 0 < Module.finrank ℂ V) (hz : frozenCentral ρ = z • 1) :
    z = (∑ σ : Equiv.Perm I, (A1C9.permutationWeight σ : ℂ) * ρ.character σ) /
          (Module.finrank ℂ V : ℂ) := by
  have hdim : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  apply (eq_div_iff hdim).mpr
  rw [← frozenCentral_trace ρ, hz, map_smul, LinearMap.trace_one, smul_eq_mul]

/-- Schur's lemma on the literal central kernel, using the scalar
endomorphism theorem for irreducible representations over ℂ. -/
theorem frozenCentral_on_irreducible (ρ : Representation ℂ (Equiv.Perm I) V)
    [Representation.IsIrreducible ρ] :
    ∃ z : ℂ, frozenCentral ρ = z • 1 := by
  let F : Representation.IntertwiningMap ρ ρ :=
    { toLinearMap := frozenCentral ρ
      isIntertwining' := fun g => (frozenCentral_commutes ρ g).symm }
  obtain ⟨z, hz⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).2 F
  refine ⟨z, ?_⟩
  have h := congrArg Representation.IntertwiningMap.toLinearMap hz
  change (algebraMap ℂ (Representation.IntertwiningMap ρ ρ) z).toLinearMap =
    frozenCentral ρ at h
  rw [Algebra.algebraMap_eq_smul_one, Representation.IntertwiningMap.toLinearMap_smul] at h
  exact h.symm

theorem frozenCentral_irreducible_eq_normalizedTrace
    (ρ : Representation ℂ (Equiv.Perm I) V)
    [Representation.IsIrreducible ρ] (hn : 0 < Module.finrank ℂ V) :
    frozenCentral ρ =
      ((∑ σ : Equiv.Perm I, (A1C9.permutationWeight σ : ℂ) * ρ.character σ) /
        (Module.finrank ℂ V : ℂ)) • 1 := by
  obtain ⟨z, hz⟩ := frozenCentral_on_irreducible ρ
  rw [← frozenCentral_scalar_eq_trace ρ z hn hz]
  exact hz


end A1C9.VirtualCharacter
