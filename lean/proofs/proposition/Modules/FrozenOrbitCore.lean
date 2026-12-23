import A1C9CentralKernel
import TranslationFibers
import Mathlib.Analysis.InnerProductSpace.Spectrum

open scoped BigOperators Classical InnerProductSpace ComplexConjugate

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The frozen weight is unchanged by reindexing the original sites. -/
theorem permutationWeight_siteEquiv {J : Type} [Fintype J] [DecidableEq J]
    (e : I ≃ J) (σ : Equiv.Perm I) :
    A1C9.permutationWeight (e.permCongr σ) = A1C9.permutationWeight σ := by
  classical
  have hsize : A1C9.inverseSize J = A1C9.inverseSize I := by
    unfold A1C9.inverseSize
    rw [Fintype.card_congr e]
  unfold A1C9.permutationWeight
  rw [hsize]
  congr 1
  symm
  apply Fintype.sum_equiv e
  intro a
  apply Finset.prod_equiv e
  · intro i
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, e.injective.ne_iff]
  intro i _
  have h : e i = (e.permCongr σ) (e i) ↔ i = σ i := by
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, e.injective.eq_iff]
  by_cases hi : i = σ i
  · rw [ite_eq_left hi, ite_eq_left (h.mpr hi)]
  · rw [ite_eq_right hi, ite_eq_right (mt h.mp hi)]

/-- Complex Euclidean space on a finite word alphabet, including all words. -/
abbrev WordHilbert (I : Type) (q : ℕ) := EuclideanSpace ℂ (I → Fin q)

noncomputable def wordRep (q : ℕ) :
    Representation ℂ (Equiv.Perm I) (WordHilbert I q) where
  toFun g :=
    { toFun := fun x => WithLp.toLp 2 (fun u => x (permuteWord g⁻¹ u))
      map_add' := by intro x y; ext u; rfl
      map_smul' := by intro c x; ext u; rfl }
  map_one' := by ext x u; rfl
  map_mul' := by intro g h; ext x u; rfl

omit [Fintype I] [DecidableEq I] in
@[simp] theorem wordRep_apply {q : ℕ} (g : Equiv.Perm I)
    (x : WordHilbert I q) (u : I → Fin q) :
    wordRep q g x u = x (u ∘ g) := by
  rfl

private def wordColumnPerm (q : ℕ) (g : Equiv.Perm I) : Equiv.Perm (I → Fin q) where
  toFun u := u ∘ g
  invFun u := u ∘ g.symm
  left_inv u := funext fun i => by simp
  right_inv u := funext fun i => by simp

theorem wordRep_inner (q : ℕ) (g : Equiv.Perm I) (x y : WordHilbert I q) :
    ⟪wordRep q g x, y⟫_ℂ = ⟪x, wordRep q g⁻¹ y⟫_ℂ := by
  simp only [PiLp.inner_apply, wordRep_apply]
  apply Fintype.sum_equiv (wordColumnPerm q g)
  intro u
  simp [wordColumnPerm, Function.comp_def]

theorem frozenCentral_wordRep_symmetric (q : ℕ) :
    (frozenCentral (wordRep (I := I) q)).IsSymmetric := by
  intro x y
  unfold frozenCentral
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right]
  simp_rw [wordRep_inner]
  symm
  apply Fintype.sum_equiv (Equiv.inv (Equiv.Perm I))
  intro σ
  change (A1C9.permutationWeight σ : ℂ) * ⟪x, wordRep q σ y⟫_ℂ =
    conj (A1C9.permutationWeight σ⁻¹ : ℂ) * ⟪x, wordRep q (σ⁻¹)⁻¹ y⟫_ℂ
  rw [inv_inv, permutationWeight_inv]
  have hreal : conj (A1C9.permutationWeight σ : ℂ) = (A1C9.permutationWeight σ : ℂ) := by
    simpa only [Complex.ofReal_ratCast] using
      Complex.conj_ofReal (A1C9.permutationWeight σ : ℝ)
  rw [hreal]

private noncomputable def wordDelta {q : ℕ} (a : I → Fin q) : WordHilbert I q :=
  EuclideanSpace.single a 1

omit [DecidableEq I] in
private theorem wordDelta_apply {q : ℕ} (a b : I → Fin q) :
    wordDelta a b = if b = a then 1 else 0 := by
  classical
  simp [wordDelta, PiLp.single_apply, eq_comm]

private theorem kernel_eq_finite_alphabet {q : ℕ} (a b : I → Fin q) :
    A1C9.kernel (fun i => (a i).val) (fun i => (b i).val) =
      ∑ σ : Equiv.Perm I, if a ∘ σ = b then A1C9.permutationWeight σ else 0 := by
  classical
  rw [kernel_eq_permuteWord_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have h : permuteWord σ (fun i => (b i).val) = (fun i => (a i).val) ↔ a ∘ σ = b := by
    constructor
    · intro h
      funext i
      apply Fin.ext
      simpa [permuteWord] using (congrFun h (σ i)).symm
    · intro h
      funext i
      simpa [permuteWord, Function.comp_def] using
        (congrArg Fin.val (congrFun h (σ.symm i))).symm
  by_cases he : a ∘ σ = b
  · rw [ite_eq_left (h.mpr he), ite_eq_left he]
  · rw [ite_eq_right (mt h.mp he), ite_eq_right he]

theorem frozenCentral_wordDelta_apply {q : ℕ} (a b : I → Fin q) :
    frozenCentral (wordRep (I := I) q) (wordDelta b) a =
      (A1C9.kernel (fun i => (a i).val) (fun i => (b i).val) : ℂ) := by
  classical
  rw [kernel_eq_finite_alphabet, Rat.cast_sum]
  simp only [frozenCentral, LinearMap.sum_apply, LinearMap.smul_apply]
  let ev : WordHilbert I q →ₗ[ℂ] ℂ :=
    (LinearMap.proj a).comp (WithLp.linearEquiv 2 ℂ ((I → Fin q) → ℂ)).toLinearMap
  change ev (∑ σ : Equiv.Perm I, (A1C9.permutationWeight σ : ℂ) •
    wordRep q σ (wordDelta b)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_smul]
  change (A1C9.permutationWeight σ : ℂ) * wordRep q σ (wordDelta b) a = _
  rw [wordRep_apply]
  by_cases h : a ∘ σ = b <;> simp [wordDelta_apply, h]

section Regular

variable [AddCommGroup I]

private def translationPerm (g : I) : Equiv.Perm I where
  toFun i := i + g
  invFun i := i - g
  left_inv _ := add_sub_cancel_right _ _
  right_inv _ := sub_add_cancel _ _

noncomputable def finiteOrbit {q : ℕ} (a : I → Fin q) : Finset (I → Fin q) :=
  Finset.univ.image fun g => a ∘ translationPerm g

omit [DecidableEq I] in
theorem finiteOrbit_self {q : ℕ} (a : I → Fin q) : a ∈ finiteOrbit a := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨0, Finset.mem_univ _, funext fun i => by simp [translationPerm]⟩

omit [DecidableEq I] in
private theorem finiteOrbit_translate {q : ℕ} (a : I → Fin q) (g : I) :
    (finiteOrbit a).map (wordColumnPerm q (translationPerm g)).toEmbedding = finiteOrbit a := by
  classical
  ext u
  constructor
  · intro hu
    obtain ⟨v, hv, hvu⟩ := Finset.mem_map.mp hu
    obtain ⟨h, _, hh⟩ := Finset.mem_image.mp hv
    refine Finset.mem_image.mpr ⟨g + h, Finset.mem_univ _, ?_⟩
    rw [← hvu, ← hh]
    funext i
    simp [wordColumnPerm, translationPerm, Function.comp_def, add_assoc]
  · intro hu
    obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hu
    refine Finset.mem_map.mpr ⟨a ∘ translationPerm (h - g), ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨h - g, Finset.mem_univ _, rfl⟩
    · funext i
      change a ((i + g) + (h - g)) = a (i + h)
      congr 1
      abel

noncomputable def orbitIndicator {q : ℕ} (a : I → Fin q) : WordHilbert I q :=
  ∑ b ∈ finiteOrbit a, wordDelta b

omit [DecidableEq I] in
private theorem orbitIndicator_apply {q : ℕ} (a u : I → Fin q) :
    orbitIndicator a u = if u ∈ finiteOrbit a then 1 else 0 := by
  classical
  let ev : WordHilbert I q →ₗ[ℂ] ℂ :=
    (LinearMap.proj u).comp (WithLp.linearEquiv 2 ℂ ((I → Fin q) → ℂ)).toLinearMap
  change ev (∑ b ∈ finiteOrbit a, wordDelta b) = _
  rw [map_sum]
  change (∑ b ∈ finiteOrbit a, wordDelta b u) = _
  simp [wordDelta_apply]

omit [DecidableEq I] in
private theorem orbitIndicator_invariant {q : ℕ} (a : I → Fin q) (g : I) :
    wordRep q (translationPerm g) (orbitIndicator a) = orbitIndicator a := by
  classical
  ext u
  simp only [wordRep_apply, orbitIndicator_apply]
  have h : u ∘ translationPerm g ∈ finiteOrbit a ↔ u ∈ finiteOrbit a := by
    change wordColumnPerm q (translationPerm g) u ∈ finiteOrbit a ↔ _
    conv_lhs => rw [← finiteOrbit_translate a g]
    simp
  by_cases hu : u ∈ finiteOrbit a
  · rw [ite_eq_left (h.mpr hu), ite_eq_left hu]
  · rw [ite_eq_right (mt h.mp hu), ite_eq_right hu]

/-- The frozen orbit normalization is exactly the quotient of the
quadratic form on the indicator by its square norm. -/
theorem orbitIndicator_quadratic {q : ℕ} (a : I → Fin q) :
    (⟪orbitIndicator a, frozenCentral (wordRep q) (orbitIndicator a)⟫_ℂ).re =
      ((finiteOrbit a).card : ℝ) *
        (A1C9.symmetrizedRate A1C9.addTranslate (fun i => (a i).val) : ℝ) := by
  classical
  let A := frozenCentral (wordRep (I := I) q)
  let f := orbitIndicator a
  have hy (b : I → Fin q) (hb : b ∈ finiteOrbit a) : A f b = A f a := by
    obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hb
    have h := DFunLike.congr_fun (frozenCentral_commutes (wordRep q) (translationPerm g)) f
    change wordRep q (translationPerm g) (A f) = A (wordRep q (translationPerm g) f) at h
    rw [orbitIndicator_invariant a g] at h
    exact congrArg (fun y : WordHilbert I q => y a) h
  have hAf : A f a = (A1C9.symmetrizedRate A1C9.addTranslate (fun i => (a i).val) : ℂ) := by
    have hi : Function.Injective (fun u : I → Fin q => fun i => (u i).val) := by
      intro u v h; funext i; exact Fin.ext (congrFun h i)
    rw [A1C9.symmetrizedRate_eq_sum_orbitWords, Rat.cast_sum]
    have hmap : (finiteOrbit a).image (fun u : I → Fin q => fun i => (u i).val) =
        A1C9.orbitWords (fun i => (a i).val) := by
      simp only [finiteOrbit, A1C9.orbitWords, Finset.image_image]
      rfl
    rw [← hmap, Finset.sum_image hi.injOn]
    change A (∑ b ∈ finiteOrbit a, wordDelta b) a = _
    let ev : WordHilbert I q →ₗ[ℂ] ℂ :=
      (LinearMap.proj a).comp (WithLp.linearEquiv 2 ℂ ((I → Fin q) → ℂ)).toLinearMap
    change ev (A (∑ b ∈ finiteOrbit a, wordDelta b)) = _
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro b _
    exact frozenCentral_wordDelta_apply a b
  have hinner : ⟪f, A f⟫_ℂ = ∑ b ∈ finiteOrbit a, A f b := by
    change ⟪(∑ b ∈ finiteOrbit a, wordDelta b), A f⟫_ℂ = _
    simp [wordDelta, EuclideanSpace.inner_single_left]
  rw [hinner, Finset.sum_congr rfl hy, Finset.sum_const, nsmul_eq_mul, hAf]
  change Complex.reCLM (((finiteOrbit a).card : ℂ) * _) = _
  simp [Complex.mul_re]

theorem orbitIndicator_norm_sq {q : ℕ} (a : I → Fin q) :
    ‖orbitIndicator a‖ ^ 2 = ((finiteOrbit a).card : ℝ) := by
  classical
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪(∑ b ∈ finiteOrbit a, wordDelta b), orbitIndicator a⟫_ℂ).re = _
  simp [wordDelta, EuclideanSpace.inner_single_left, orbitIndicator_apply]


end Regular
end A1C9.VirtualCharacter
