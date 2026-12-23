import PartitionSpectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.RepresentationTheory.Submodule

open scoped BigOperators Classical InnerProductSpace ComplexConjugate MonoidAlgebra

namespace A1C9.VirtualCharacter

/-- Semisimplicity is applied inside an eigenspace, so no orthogonality of
a chosen decomposition of the group module is required. -/
theorem frozenCentral_eigenvalue_eq_partitionScalar {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) {z : ℂ}
    (hz : (frozenCentral ρ).HasEigenvalue z) :
    ∃ p : Nat.Partition n, z = (fallingDetScalar (partitionRows p) : ℂ) := by
  classical
  let G := Equiv.Perm (Fin n)
  let T := frozenCentral ρ
  let E := Module.End.eigenspace T z
  have hinv : E ∈ ρ.invtSubmodule := by
    apply (ρ.mem_invtSubmodule).mpr
    intro g
    change ∀ x, x ∈ E → ρ g x ∈ E
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have h := DFunLike.congr_fun (frozenCentral_commutes ρ g) x
    change ρ g (T x) = T (ρ g x) at h
    rw [← h, hx, map_smul]
  let N : Submodule ℂ[G] ρ.asModule := ρ.mapSubmodule ⟨E, hinv⟩
  have hN : N ≠ ⊥ := by
    intro h
    have h' : (⟨E, hinv⟩ : ρ.invtSubmodule) = ⊥ :=
      (ρ.mapSubmodule).injective (h.trans (ρ.mapSubmodule.map_bot).symm)
    exact (Module.End.hasEigenvalue_iff.mp hz) (congrArg Subtype.val h')
  let _ : NeZero (Nat.card G : ℂ) := ⟨by rw [Nat.card_eq_fintype_card]; exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)⟩
  obtain ⟨S, hS, hs⟩ :=
    (IsSemisimpleModule.eq_bot_or_exists_simple_le N).resolve_left hN
  let σ := constituentRep ρ S
  let _ : Representation.IsIrreducible σ := constituentRep_isIrreducible ρ S hs
  obtain ⟨p, hp⟩ := frozenCentral_irreducible_in_falling_spectrum σ
  let _ : IsSimpleModule ℂ[G] S := hs
  let _ : Nontrivial S := IsSimpleModule.nontrivial ℂ[G] S
  obtain ⟨v, hv⟩ := exists_ne (0 : S)
  let x : S.restrictScalars ℂ := ⟨v.val, v.property⟩
  let L : (S.restrictScalars ℂ) →ₗ[ℂ] V :=
    ρ.asModuleEquiv.toLinearMap.comp (S.restrictScalars ℂ).subtype
  have hL (g : G) (y : S.restrictScalars ℂ) :
      L (σ g y) = ρ g (L y) := by
    change ρ.asModuleEquiv (MonoidAlgebra.of ℂ G g • y.val) = _
    rw [Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    rfl
  have hTx : T (L x) = L (frozenCentral σ x) := by
    simp only [T, frozenCentral, LinearMap.sum_apply, LinearMap.smul_apply,
      map_sum, map_smul, hL]
  have hxE : L x ∈ E := by
    have hmem : v.val ∈ N := hS v.property
    change v.val ∈ E.toAddSubmonoid.map ρ.asModuleEquiv.symm at hmem
    obtain ⟨w, hw, he⟩ := AddSubmonoid.mem_map.mp hmem
    have he' := congrArg ρ.asModuleEquiv he
    rw [LinearEquiv.apply_symm_apply] at he'
    change w = L x at he'
    exact he' ▸ hw
  have hne : L x ≠ 0 := by
    intro h0
    apply hv
    apply Subtype.ext
    apply ρ.asModuleEquiv.injective
    exact h0
  refine ⟨p, ?_⟩
  have h₁ : T (L x) = z • L x := Module.End.mem_eigenspace_iff.mp hxE
  have h₂ : T (L x) = (fallingDetScalar (partitionRows p) : ℂ) • L x := by
    rw [hTx, hp, LinearMap.smul_apply, Module.End.one_apply, map_smul]
  exact smul_left_injective ℂ hne (h₁.symm.trans h₂)


end A1C9.VirtualCharacter
