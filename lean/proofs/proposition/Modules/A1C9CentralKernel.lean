import FrozenKernel


open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Left action on words, with the inverse on sites as in the frozen pairing. -/
def permuteWord {C : Type*} (σ : Equiv.Perm I) (w : I → C) : I → C :=
  w ∘ σ.symm

theorem permutationWeight_conj (τ σ : Equiv.Perm I) :
    A1C9.permutationWeight (τ * σ * τ⁻¹) = A1C9.permutationWeight σ := by
  classical
  unfold A1C9.permutationWeight
  congr 1
  apply Fintype.sum_equiv τ.symm
  intro j
  apply Finset.prod_equiv τ.symm
  · intro i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, τ.symm.injective.ne_iff]
  intro i _
  have hfix : i = (τ * σ * τ⁻¹) i ↔ τ.symm i = σ (τ.symm i) := by
    change i = τ (σ (τ.symm i)) ↔ _
    constructor
    · intro h
      simpa using congrArg τ.symm h
    · intro h
      simpa using congrArg τ h
  by_cases hf : τ.symm i = σ (τ.symm i)
  · rw [ite_eq_left (hfix.mpr hf), ite_eq_left hf]
  · rw [ite_eq_right (mt hfix.mp hf), ite_eq_right hf]

theorem permutationWeight_inv (σ : Equiv.Perm I) :
    A1C9.permutationWeight σ⁻¹ = A1C9.permutationWeight σ := by
  classical
  unfold A1C9.permutationWeight
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  have h : i = σ⁻¹ i ↔ i = σ i := by
    change i = σ.symm i ↔ _
    constructor
    · intro he
      have h' := congrArg σ he
      simpa using h'.symm
    · intro he
      have h' := congrArg σ.symm he
      simpa using h'.symm
  by_cases hf : i = σ i
  · rw [ite_eq_left (h.mpr hf), ite_eq_left hf]
  · rw [ite_eq_right (mt h.mp hf), ite_eq_right hf]

theorem kernel_eq_permuteWord_sum (a b : I → ℕ) :
    A1C9.kernel a b = ∑ σ : Equiv.Perm I,
      if permuteWord σ b = a then A1C9.permutationWeight σ else 0 := by
  classical
  unfold A1C9.kernel
  have hu : (Finset.univ : Finset (Equiv.Perm I)) =
      @Finset.univ (Equiv.Perm I) (@Equiv.instFintype I I
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)) _ _) := by
    ext x
    constructor
    · intro _
      exact @Finset.mem_univ (Equiv.Perm I) (@Equiv.instFintype I I
        (fun a b => Classical.propDecidable (a = b))
        (fun a b => Classical.propDecidable (a = b)) _ _) x
    · intro _
      exact Finset.mem_univ x
  rw [← hu]
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm I))
  intro σ
  simp only [Equiv.inv_apply, permutationWeight_inv, permuteWord]
  have h : (∀ i, a i = b (σ i)) ↔ b ∘ σ = a :=
    ⟨fun he => funext fun i => (he i).symm, fun he i => (congrFun he i).symm⟩
  change (if ∀ i, a i = b (σ i) then _ else _) =
    (if b ∘ σ = a then _ else _)
  by_cases he : b ∘ σ = a
  · rw [ite_eq_left (h.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt h.mp he), ite_eq_right he]

section Action

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

noncomputable def frozenCentral (ρ : Representation ℂ (Equiv.Perm I) V) : Module.End ℂ V :=
  ∑ σ : Equiv.Perm I, (A1C9.permutationWeight σ : ℂ) • ρ σ

theorem frozenCentral_commutes (ρ : Representation ℂ (Equiv.Perm I) V)
    (g : Equiv.Perm I) : ρ g * frozenCentral ρ = frozenCentral ρ * ρ g := by
  classical
  unfold frozenCentral
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  let e := (Equiv.mulLeft g).trans (Equiv.mulRight g⁻¹)
  apply Fintype.sum_equiv e
  intro σ
  have he : e σ = g * σ * g⁻¹ := rfl
  rw [he, permutationWeight_conj, ← map_mul, ← map_mul, inv_mul_cancel_right]


end Action
end A1C9.VirtualCharacter
