import A1C9SupportTrace
import ResidualMultinomial

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

/-- Split the original sites into the chosen support and its complement. -/
noncomputable def supportSplit {n : ℕ} (s : Finset (Fin n)) :
    Fin s.card ⊕ Fin (n - s.card) ≃ Fin n := by
  classical
  let es : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let ec : {i : Fin n // i ∉ s} ≃ Fin (n - s.card) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
  exact (Equiv.sumCongr es.symm ec.symm).trans (Equiv.sumCompl (· ∈ s))

theorem supportSplit_inl_mem {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) :
    supportSplit s (.inl i) ∈ s := by
  unfold supportSplit
  exact Subtype.property _

theorem supportSplit_inr_notMem {n : ℕ} (s : Finset (Fin n)) (i : Fin (n - s.card)) :
    supportSplit s (.inr i) ∉ s := by
  let ec : {i : Fin n // i ∉ s} ≃ Fin (n - s.card) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe])
  exact (ec.symm i).property

private theorem supportSplit_inl_equiv {n : ℕ} (s : Finset (Fin n)) :
    Function.Bijective (fun i : Fin s.card =>
      (⟨supportSplit s (.inl i), supportSplit_inl_mem s i⟩ : s)) := by
  classical
  constructor
  · intro i j h
    exact Sum.inl.inj ((supportSplit s).injective (congrArg Subtype.val h))
  · intro j
    obtain ⟨x, hx⟩ := (supportSplit s).surjective j.val
    cases x with
    | inl i => exact ⟨i, Subtype.ext hx⟩
    | inr i => exact (supportSplit_inr_notMem s i (hx.symm ▸ j.property)).elim

/-- Explicit bijection of supported permutations with the full prefix group. -/
noncomputable def supportPermutationEquiv {n : ℕ} (s : Finset (Fin n)) :
    Equiv.Perm (Fin s.card) ≃ supportedPermutations s := by
  classical
  let es : Fin s.card ≃ s :=
    Equiv.ofBijective _ (supportSplit_inl_equiv s)
  exact es.permCongr.trans (Equiv.Perm.subtypeEquivSubtypePerm (· ∈ s))

theorem supportPermutationEquiv_val {n : ℕ} (s : Finset (Fin n))
    (g : Equiv.Perm (Fin s.card)) :
    (supportPermutationEquiv s g).val = (supportSplit s).permCongr (prefixPerm g) := by
  classical
  apply Equiv.ext
  intro j
  obtain ⟨x, rfl⟩ := (supportSplit s).surjective j
  cases x with
  | inl i =>
    let es : Fin s.card ≃ s := Equiv.ofBijective _ (supportSplit_inl_equiv s)
    change Equiv.Perm.ofSubtype (es.permCongr g) (supportSplit s (.inl i)) = _
    rw [Equiv.Perm.ofSubtype_apply_of_mem _ (supportSplit_inl_mem s i),
      Equiv.permCongr_apply]
    change ((es (g (es.symm (es i)))) : Fin n) = _
    rw [es.symm_apply_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl
  | inr i =>
    have h := (supportPermutationEquiv s g).property
      (supportSplit s (.inr i)) (supportSplit_inr_notMem s i)
    rw [h, Equiv.permCongr_apply, Equiv.symm_apply_apply]
    rfl

/-- Site transport of content words preserves every fiber cardinality. -/
noncomputable def splitContentEquiv {n m k : ℕ} {C : Type*}
    [Fintype C] [DecidableEq C]
    (e : Fin m ⊕ Fin k ≃ Fin n) (a : C → ℕ) :
    sumContentWord m k a ≃ ContentWord n a where
  toFun w := ⟨w.val ∘ e.symm, fun c => by
    rw [wordContent_eq_fiberCard, ← w.property c, ← Fintype.card_subtype]
    exact Fintype.card_congr (e.symm.subtypeEquiv fun _ => Iff.rfl)⟩
  invFun w := ⟨w.val ∘ e, fun c => by
    rw [← Fintype.card_subtype, ← w.property c, wordContent_eq_fiberCard]
    exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)⟩
  left_inv w := Subtype.ext (funext fun i => by simp)
  right_inv w := Subtype.ext (funext fun i => by simp)

theorem splitContentEquiv_smul {n m k : ℕ} {C : Type*}
    [Fintype C] [DecidableEq C]
    (e : Fin m ⊕ Fin k ≃ Fin n) (a : C → ℕ) (g : Equiv.Perm (Fin m))
    (w : sumContentWord m k a) :
    splitContentEquiv e a (g • w) =
      (e.permCongr (prefixPerm g)) • splitContentEquiv e a w := by
  apply Subtype.ext
  funext i
  change w.val ((prefixPerm g).symm (e.symm i)) =
    w.val (e.symm ((e.permCongr (prefixPerm g)).symm i))
  change w.val ((prefixPerm g).symm (e.symm i)) =
    w.val (e.symm ((e.permCongr (prefixPerm g).symm) i))
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]

/-- All supported-subgroup fixed-word sums, on the literal original site type. -/
theorem sum_supported_fixedCounts_eq {n d : ℕ} (a : Fin d → ℕ)
    (ha : ∑ i, a i = n) (s : Finset (Fin n)) :
    (∑ σ : supportedPermutations s, fixedCount (ContentWord n a) σ.val) =
      s.card.factorial * Fintype.card (ResidualWord (n - s.card) a) := by
  classical
  let m := s.card
  let k := n - m
  let e := supportSplit s
  let X := sumContentWord m k a
  let E := splitContentEquiv e a
  have hsum : ∑ i, a i = m + k := by
    have hs : m ≤ n := by simpa [m] using Finset.card_le_univ s
    dsimp only [k]
    omega
  have hfix (g : Equiv.Perm (Fin m)) :
      fixedCount X g = fixedCount (ContentWord n a) (supportPermutationEquiv s g).val := by
    unfold fixedCount
    apply Nat.card_congr
    refine E.subtypeEquiv fun w => ?_
    change g • w = w ↔ (supportPermutationEquiv s g).val • E w = E w
    rw [supportPermutationEquiv_val]
    change g • w = w ↔ (e.permCongr (prefixPerm g)) • E w = E w
    rw [← splitContentEquiv_smul]
    exact E.injective.eq_iff.symm
  calc
    _ = ∑ g : Equiv.Perm (Fin m), fixedCount X g := by
      symm
      exact Fintype.sum_equiv (supportPermutationEquiv s) _ _ hfix
    _ = _ := by
      have h : (∑ g : Equiv.Perm (Fin m), fixedCount X g) =
          Fintype.card (Quotient (MulAction.orbitRel (Equiv.Perm (Fin m)) X)) *
          Fintype.card (Equiv.Perm (Fin m)) := by
        simpa only [fixedCount, Fintype.card_eq_nat_card] using
          (MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
            (G := Equiv.Perm (Fin m)) (X := X))
      rw [Fintype.card_congr (residualWordOrbitEquiv a hsum),
        Fintype.card_perm, Fintype.card_fin, mul_comm] at h
      exact h

/-- A signed Young permutation-character term already has a valid subgroup
coefficient, including negative margins. -/
theorem sum_supported_youngCharacter_eq {n d : ℕ} (a : Fin d → ℤ)
    (ha : ∑ i, a i = (n : ℤ)) (s : Finset (Fin n)) :
    (∑ σ : supportedPermutations s, youngPermutationCharacter (n := n) a σ.val) =
      (s.card.factorial : ℂ) * ((n - s.card).factorial : ℂ) *
        ((∏ i, factorialPrefix (a i)).coeff (n - s.card) : ℂ) := by
  classical
  by_cases h : ∀ i, 0 ≤ a i
  · let b := fun i => (a i).toNat
    have hb : ∑ i, b i = n := by
      have hcast : ((∑ i, b i : ℕ) : ℤ) = (n : ℤ) := by
        calc
          ((∑ i, b i : ℕ) : ℤ) = ∑ i, a i := by
            simp only [Nat.cast_sum, b, Int.toNat_of_nonneg (h _)]
          _ = (n : ℤ) := ha
      exact_mod_cast hcast
    have hc : (∏ i, factorialPrefix (a i)) = ∏ i, factorialPrefix (b i : ℤ) :=
      Finset.prod_congr rfl fun i _ => by rw [Int.toNat_of_nonneg (h i)]
    simp only [youngPermutationCharacter, ite_eq_left h, ← Nat.cast_sum]
    rw [sum_supported_fixedCounts_eq b hb s, hc]
    have hr := congrArg (fun q : ℚ => (q : ℂ))
      (card_residualWord_eq_prefix_coeff (n - s.card) b)
    push_cast at hr ⊢
    rw [hr]
    ring
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : factorialPrefix (a i) = 0 := by simp [factorialPrefix, not_le_of_gt hi]
    have hp : (∏ j, factorialPrefix (a j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hn : ¬∀ j, 0 ≤ a j := fun h' => (not_le_of_gt hi) (h' i)
    simp [youngPermutationCharacter, hn, hp]

end A1C9.VirtualCharacter
