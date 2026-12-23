import PermutationCharacter
import Mathlib.GroupTheory.Perm.DomMulAct
import Mathlib.GroupTheory.GroupAction.Quotient

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

def prefixPerm {m k : ℕ} : Equiv.Perm (Fin m) →* Equiv.Perm (Fin m ⊕ Fin k) where
  toFun σ := Equiv.sumCongr σ (Equiv.refl _)
  map_one' := by ext x; cases x <;> rfl
  map_mul' σ τ := by ext x; cases x <;> rfl

def sumContentWord (m k : ℕ) {C : Type*} [DecidableEq C] (a : C → ℕ) :=
  {w : Fin m ⊕ Fin k → C // ∀ c,
    (Finset.univ.filter fun i => w i = c).card = a c}

instance {m k : ℕ} {C : Type*} [DecidableEq C] [Fintype C] (a : C → ℕ) :
    Fintype (sumContentWord m k a) := by
  unfold sumContentWord
  infer_instance

instance prefixWordAction {m k : ℕ} {C : Type*} [DecidableEq C] (a : C → ℕ) :
    MulAction (Equiv.Perm (Fin m)) (sumContentWord m k a) where
  smul σ w := ⟨w.val ∘ (prefixPerm σ).symm, fun c => by
    rw [← Fintype.card_subtype, ← w.property c, ← Fintype.card_subtype]
    exact Fintype.card_congr ((prefixPerm σ).symm.subtypeEquiv fun _ => Iff.rfl)⟩
  one_smul w := by apply Subtype.ext; funext x; cases x <;> rfl
  mul_smul σ τ w := by apply Subtype.ext; funext x; cases x <;> rfl

def ResidualWord (k : ℕ) {C : Type*} [DecidableEq C] (a : C → ℕ) :=
  { w : Fin k → C // ∀ c, wordContent w c ≤ a c }

instance {k : ℕ} {C : Type*} [DecidableEq C] [Fintype C] (a : C → ℕ) :
    Fintype (ResidualWord k a) := by
  unfold ResidualWord
  infer_instance

private theorem sumWordContent {m k : ℕ} {C : Type*} [DecidableEq C]
    (w : Fin m ⊕ Fin k → C) (c : C) :
    (Finset.univ.filter fun i => w i = c).card =
      wordContent (w ∘ Sum.inl) c + wordContent (w ∘ Sum.inr) c := by
  classical
  rw [← Fintype.card_subtype, wordContent_eq_fiberCard, wordContent_eq_fiberCard,
    ← Fintype.card_sum]
  apply Fintype.card_congr
  exact Equiv.subtypeSum

def restrictRight {m k : ℕ} {C : Type*} [DecidableEq C] {a : C → ℕ}
    (w : sumContentWord m k a) : ResidualWord k a :=
  ⟨w.val ∘ Sum.inr, fun c => by
    have h := sumWordContent w.val c
    rw [w.property] at h
    omega⟩

theorem restrictRight_eq_iff {m k : ℕ} {C : Type*} [DecidableEq C] {a : C → ℕ}
    (u v : sumContentWord m k a) :
    restrictRight u = restrictRight v ↔
      u ∈ MulAction.orbit (Equiv.Perm (Fin m)) v := by
  constructor
  · intro h
    have hR : u.val ∘ Sum.inr = v.val ∘ Sum.inr := congrArg Subtype.val h
    have hL : wordContent (v.val ∘ Sum.inl) = wordContent (u.val ∘ Sum.inl) := by
      funext c
      have hu := sumWordContent u.val c
      have hv := sumWordContent v.val c
      rw [u.property, hR] at hu
      rw [v.property] at hv
      omega
    obtain ⟨σ, hσ⟩ := exists_perm_of_wordContent_eq _ _ hL
    refine MulAction.mem_orbit_iff.mpr ⟨σ, Subtype.ext (funext fun i => ?_)⟩
    cases i with
    | inl i =>
      change v.val (Sum.inl (σ.symm i)) = u.val (Sum.inl i)
      simpa [Function.comp_def] using (congrFun hσ (σ.symm i)).symm
    | inr j => exact (congrFun hR j).symm
  · intro h
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp h
    rfl

theorem restrictRight_surjective {m k : ℕ} {C : Type*} [DecidableEq C] [Fintype C]
    (a : C → ℕ) (ha : ∑ c, a c = m + k) :
    Function.Surjective (restrictRight (m := m) (k := k) (a := a)) := by
  intro w
  let b := fun c => a c - wordContent w.val c
  have hb (c : C) : b c + wordContent w.val c = a c := Nat.sub_add_cancel (w.property c)
  have hsum : ∑ c, b c = m := by
    have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => hb c)
    rw [Finset.sum_add_distrib, sum_wordContent, ha] at h
    exact Nat.add_right_cancel h
  obtain ⟨u, hu⟩ := exists_word_of_content b hsum
  refine ⟨⟨Sum.elim u w.val, fun c => ?_⟩, rfl⟩
  rw [sumWordContent]
  change wordContent u c + wordContent w.val c = a c
  rw [hu, hb]

noncomputable def residualWordOrbitEquiv {m k : ℕ} {C : Type*}
    [DecidableEq C] [Fintype C] (a : C → ℕ) (ha : ∑ c, a c = m + k) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin m)) (sumContentWord m k a)) ≃
      ResidualWord k a := by
  let f := Quotient.lift (restrictRight (m := m) (k := k) (a := a)) (fun u v h =>
    (restrictRight_eq_iff u v).2 (MulAction.orbitRel_apply.mp h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v h
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ((restrictRight_eq_iff u v).1 h))
  · intro w
    obtain ⟨u, hu⟩ := restrictRight_surjective a ha w
    exact ⟨Quotient.mk _ u, hu⟩

end A1C9.VirtualCharacter
