import SimpleSummandTrace

open scoped BigOperators Classical MonoidAlgebra

namespace A1C9.VirtualCharacter

variable {G : Type*} [Group G] [Fintype G]
variable {J : Type*} [Fintype J]

/-- Combine repeated simple characters by equality of their class functions.
The chosen set consists of exactly the distinct actual constituents. -/
theorem positive_signed_sum_eq_member (f : J → G → ℂ) (c : J → ℤ)
    (hpair : ∀ i j, charPair (f i) (f j) = if f i = f j then 1 else 0)
    (hpos : ∀ i, 0 < (f i 1).re)
    (hnorm : charPair (∑ i, (c i : ℂ) • f i) (∑ i, (c i : ℂ) • f i) = 1)
    (hdegree : 0 < ((∑ i, (c i : ℂ) • f i) 1).re) :
    ∃ i, (∑ j, (c j : ℂ) • f j) = f i := by
  classical
  let T := (Finset.univ : Finset J).image f
  let a (t : T) : ℤ := ∑ i ∈ Finset.univ.filter (fun i => f i = t.val), c i
  have hfold : (∑ i, (c i : ℂ) • f i) = ∑ t : T, (a t : ℂ) • t.val := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset J)) (t := T)
      (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)]
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro t _
    simp only [a, Int.cast_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]
  have hp (x y : T) : charPair x.val y.val = if x = y then 1 else 0 := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp x.property
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp y.property
    calc
      charPair x.val y.val = charPair (f i) (f j) := by rw [hi, hj]
      _ = if x = y then 1 else 0 := by
        rw [hpair, hi, hj]
        simp
  have hpos' (t : T) : 0 < (t.val 1).re := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp t.property
    rw [← hi]
    exact hpos i
  rw [hfold] at hnorm hdegree
  obtain ⟨t, ht⟩ := positive_intCombination_eq_constituent
    (fun t : T => t.val) a (fun i j => by by_cases h : i = j <;> simpa [h] using hp i j)
      hpos' hnorm hdegree
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp t.property
  exact ⟨i, hfold.trans (ht.trans hi.symm)⟩

/-- Mathlib orthogonality gives the exact equality test on the actual simple
character functions, permitting the duplicate-collapse theorem above. -/
theorem charPair_irreducible_eq_test
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ] :
    charPair ρ.character σ.character = if ρ.character = σ.character then 1 else 0 := by
  classical
  let _ : Invertible (Nat.card G : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0))
  have h := Representation.char_orthonormal ρ σ
  rw [Nat.card_eq_fintype_card] at h
  change charPair ρ.character σ.character = _ at h
  have heq : Nonempty (Representation.Equiv σ ρ) ↔ ρ.character = σ.character := by
    constructor
    · rintro ⟨e⟩
      exact (Representation.char_iso e).symm
    · intro he
      by_contra hn
      rw [ite_eq_right hn, he] at h
      have hh := Representation.char_orthonormal σ σ
      rw [Nat.card_eq_fintype_card] at hh
      have hone : charPair σ.character σ.character = 1 := by
        have he : Nonempty (Representation.Equiv σ σ) := ⟨Representation.Equiv.refl σ⟩
        simpa only [charPair, ite_eq_left he, Nat.cast_one] using hh
      rw [hone] at h
      exact one_ne_zero h
  rw [h]
  simp [heq]


section FiniteFamily

variable {V : J → Type*} [∀ i, AddCommGroup (V i)]
  [∀ i, Module ℂ (V i)] [∀ i, FiniteDimensional ℂ (V i)]

/-- A positive norm-one signed combination is an actual simple summand of
one of the supplied honest representations. All summands come from Maschke. -/
theorem positive_signed_characters_eq_constituent
    (ρ : ∀ i, Representation ℂ G (V i)) (c : J → ℤ)
    (hnorm : charPair (∑ i, (c i : ℂ) • (ρ i).character)
      (∑ i, (c i : ℂ) • (ρ i).character) = 1)
    (hdegree : 0 < ((∑ i, (c i : ℂ) • (ρ i).character) 1).re) :
    ∃ (i : J) (S : Submodule ℂ[G] (ρ i).asModule),
      Representation.IsIrreducible (constituentRep (ρ i) S) ∧
      (∑ i, (c i : ℂ) • (ρ i).character) = (constituentRep (ρ i) S).character := by
  classical
  choose r S hs htrace using fun i => exists_simpleSummand_character_sum (ρ i)
  let J' := Σ i, Fin (r i)
  let τ (j : J') := constituentRep (ρ j.1) (S j.1 j.2)
  let f (j : J') : G → ℂ := (τ j).character
  let b (j : J') : ℤ := c j.1
  have hsum : (∑ i, (c i : ℂ) • (ρ i).character) = ∑ j : J', (b j : ℂ) • f j := by
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro i _
    simp only [htrace i, Finset.smul_sum, b, f, τ]
  have hpair (i j : J') : charPair (f i) (f j) = if f i = f j then 1 else 0 := by
    let _ : Representation.IsIrreducible (τ i) := hs i.1 i.2
    let _ : Representation.IsIrreducible (τ j) := hs j.1 j.2
    exact charPair_irreducible_eq_test (τ i) (τ j)
  have hpos (i : J') : 0 < (f i 1).re := by
    let _ : Representation.IsIrreducible (τ i) := hs i.1 i.2
    let _ := IsSimpleModule.nontrivial ℂ[G] (τ i).asModule
    have hd := Module.finrank_pos (R := ℂ) (M := (τ i).asModule)
    have he := (τ i).asModuleEquiv.finrank_eq
    rw [he] at hd
    simp only [f, Representation.char_one, Complex.natCast_re]
    exact_mod_cast hd
  rw [hsum] at hnorm hdegree
  obtain ⟨i, hi⟩ := positive_signed_sum_eq_member f b hpair hpos hnorm hdegree
  exact ⟨i.1, S i.1 i.2, hs i.1 i.2, hsum.trans hi⟩

end FiniteFamily

section Determinant

variable {n d : ℕ}

/-- Honest permutation representation for each signed determinant term. An
invalid margin will receive coefficient zero, so its toNat value is immaterial. -/
noncomputable def hookYoungRep (rows : RowIndex d → ℕ) (σ : Equiv.Perm (RowIndex d)) :=
  Representation.ofMulAction ℂ (Equiv.Perm (Fin n))
    (ContentWord n (fun i => (hookIndex rows i (σ i)).toNat))

private noncomputable def signedHookWeight (rows : RowIndex d → ℕ)
    (σ : Equiv.Perm (RowIndex d)) : ℤ :=
  if ∀ i, 0 ≤ hookIndex rows i (σ i) then (Equiv.Perm.sign σ : ℤ) else 0

theorem determinantCharacter_eq_constituent (rows : RowIndex d → ℕ)
    (hn : ∑ i, rows i = n) (hrows : Antitone rows) :
    ∃ (σ : Equiv.Perm (RowIndex d)) (S : Submodule ℂ[Equiv.Perm (Fin n)]
      (hookYoungRep (n := n) rows σ).asModule),
      Representation.IsIrreducible (k := ℂ) (V := S.restrictScalars ℂ)
        (constituentRep (hookYoungRep (n := n) rows σ) S) ∧
      determinantCharacter n rows =
        Representation.character (V := S.restrictScalars ℂ)
          (constituentRep (hookYoungRep (n := n) rows σ) S) := by
  classical
  have hsum : determinantCharacter n rows =
      ∑ σ, (signedHookWeight rows σ : ℂ) • (hookYoungRep (n := n) rows σ).character := by
    unfold determinantCharacter
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : ∀ i, 0 ≤ hookIndex rows i (σ i)
    · simp only [signedHookWeight, youngPermutationCharacter, ite_eq_left h]
      congr 1
      funext g
      exact (representation_character_eq_fixedCount g).symm
    · simp [signedHookWeight, youngPermutationCharacter, h]
  have hp := determinantCharacter_pair hrows hrows hn hn
  have hn' : charPair (determinantCharacter n rows) (determinantCharacter n rows) = 1 := by
    simpa using hp
  have hpos := determinantCharacter_degree_pos rows hn hrows
  rw [hsum] at hn' hpos
  obtain ⟨σ, S, hs, hS⟩ := positive_signed_characters_eq_constituent
    (hookYoungRep (n := n) rows) (signedHookWeight rows) hn' hpos
  exact ⟨σ, S, hs, hsum.trans hS⟩

end Determinant

end A1C9.VirtualCharacter
