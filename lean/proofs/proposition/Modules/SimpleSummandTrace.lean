import CharacterDegree
import Mathlib.RepresentationTheory.Maschke
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.DFinsupp

open scoped BigOperators Classical MonoidAlgebra

namespace A1C9.VirtualCharacter

section Trace

variable {J G : Type*} [Fintype J] [Group G]
variable {V : J → Type*} [∀ j, AddCommGroup (V j)]
  [∀ j, Module ℂ (V j)] [∀ j, FiniteDimensional ℂ (V j)]

theorem trace_piMap (f : ∀ j, Module.End ℂ (V j)) :
    LinearMap.trace ℂ (∀ j, V j) (LinearMap.piMap f) =
      ∑ j, LinearMap.trace ℂ (V j) (f j) := by
  classical
  let b (j : J) := Module.finBasis ℂ (V j)
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basis b)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
    Fintype.sum_sigma, Pi.basis_apply, Pi.basis_repr, LinearMap.coe_piMap, Pi.map_apply,
    Pi.single_eq_same]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.trace_eq_matrix_trace ℂ (b j)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply]

theorem character_directSum_eq_sum (ρ : ∀ j, Representation ℂ G (V j)) :
    (Representation.directSum ρ).character = ∑ j, (ρ j).character := by
  classical
  let e : (Π₀ j, V j) ≃ₗ[ℂ] (∀ j, V j) := DFinsupp.linearEquivFunOnFintype
  funext g
  have h : e.conj (Representation.directSum ρ g) = LinearMap.piMap (fun j => ρ j g) := by
    ext x j
    rfl
  simp only [Representation.character, Finset.sum_apply]
  rw [← LinearMap.trace_conj' (Representation.directSum ρ g) e, h, trace_piMap]

end Trace

section GroupModule

variable {G W : Type*} [Group G] [Fintype G] [AddCommGroup W]
  [Module ℂ W] [FiniteDimensional ℂ W]
  (ρ : Representation ℂ G W)

noncomputable def constituentRep (S : Submodule ℂ[G] ρ.asModule) :
    Representation ℂ G (S.restrictScalars ℂ) where
  toFun g :=
    { toFun := fun x => ⟨MonoidAlgebra.of ℂ G g • x.val,
        S.smul_mem _ x.property⟩
      map_add' := fun x y => Subtype.ext (smul_add _ _ _)
      map_smul' := fun c x => Subtype.ext (smul_comm _ _ _) }
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change MonoidAlgebra.of ℂ G (1 : G) • x.val = x.val
    rw [map_one, one_smul]
  map_mul' := by
    intro g h
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change MonoidAlgebra.of ℂ G (g * h) • x.val =
      MonoidAlgebra.of ℂ G g • (MonoidAlgebra.of ℂ G h • x.val)
    rw [map_mul, mul_smul]

omit [Fintype G] [FiniteDimensional ℂ W] in
theorem constituentRep_isIrreducible (S : Submodule ℂ[G] ρ.asModule)
    (hS : IsSimpleModule ℂ[G] S) : Representation.IsIrreducible (constituentRep ρ S) := by
  let _ : IsSimpleModule ℂ[G] S := hS
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  let e : (constituentRep ρ S).asModule ≃ₗ[ℂ[G]] S :=
    { toFun := fun x => ⟨x.val, x.property⟩
      invFun := fun x => ⟨x.val, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        apply Subtype.ext
        change ((constituentRep ρ S).asAlgebraHom r
          ((constituentRep ρ S).asModuleEquiv x)).val = r • x.val
        induction r using MonoidAlgebra.induction_on with
        | of g => rw [Representation.asAlgebraHom_of]; rfl
        | add a b ha hb => simp [ha, hb, add_smul]
        | smul c a ha => simp [ha, smul_assoc] }
  exact IsSimpleModule.congr e

/-- Maschke decomposition on the actual representation and exact character
trace of the finite constituents. All representations inhabit concrete
subspaces of the same original vector space. -/
theorem exists_simpleSummand_character_sum :
    ∃ (r : ℕ) (S : Fin r → Submodule ℂ[G] ρ.asModule),
      (∀ j, Representation.IsIrreducible (constituentRep ρ (S j))) ∧
      ρ.character = ∑ j, (constituentRep ρ (S j)).character := by
  classical
  let _ : NeZero (Nat.card G : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)⟩
  let _ : Module.Finite ℂ[G] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite ℂ ℂ[G] ρ.asModule
  obtain ⟨r, S, e, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp ℂ[G] ρ.asModule
  let D := fun j => S j |>.restrictScalars ℂ
  let eC : W ≃ₗ[ℂ] (Π₀ j, D j) :=
    ρ.asModuleEquiv.symm.trans (e.restrictScalars ℂ)
  let σ : ∀ j, Representation ℂ G (D j) := fun j => constituentRep ρ (S j)
  have h : ∀ g, eC.conj (ρ g) = Representation.directSum σ g := by
    intro g
    apply LinearMap.ext
    intro x
    apply DFinsupp.ext
    intro j
    rw [LinearEquiv.conj_apply]
    change (e (ρ.asModuleEquiv.symm (ρ g (ρ.asModuleEquiv (e.symm x))))) j =
      (DirectSum.lmap (fun j => σ j g) x) j
    rw [ρ.asModuleEquiv_symm_map_rho, LinearEquiv.symm_apply_apply, e.map_smul]
    have hcancel : e (e.symm x) = (x : Π₀ j, S j) := e.apply_symm_apply (x : Π₀ j, S j)
    rw [hcancel, DirectSum.lmap_apply]
    rfl
  refine ⟨r, S, fun j => constituentRep_isIrreducible ρ (S j) (hS j), ?_⟩
  rw [← character_directSum_eq_sum σ]
  funext g
  simp only [Representation.character]
  rw [← h g, LinearMap.trace_conj']

end GroupModule

end A1C9.VirtualCharacter
