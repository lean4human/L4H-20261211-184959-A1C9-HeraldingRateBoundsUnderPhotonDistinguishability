import AlternatingContingency
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

def wordContent {n : ℕ} {C : Type*} [DecidableEq C] (w : Fin n → C) (c : C) : ℕ :=
  (Finset.univ.filter fun i => w i = c).card

def ContentWord (n : ℕ) {C : Type*} [DecidableEq C] (a : C → ℕ) :=
  {w : Fin n → C // ∀ c, wordContent w c = a c}

instance {n : ℕ} {C : Type*} [DecidableEq C] [Fintype C] (a : C → ℕ) :
    Fintype (ContentWord n a) := by
  unfold ContentWord
  infer_instance

theorem wordContent_eq_fiberCard {n : ℕ} {C : Type*} [DecidableEq C]
    (w : Fin n → C) (c : C) :
    wordContent w c = Fintype.card {i // w i = c} := by
  rw [Fintype.card_subtype]
  rfl

theorem wordContent_comp_perm {n : ℕ} {C : Type*} [DecidableEq C]
    (w : Fin n → C) (σ : Equiv.Perm (Fin n)) :
    wordContent (w ∘ σ) = wordContent w := by
  funext c
  rw [wordContent_eq_fiberCard, wordContent_eq_fiberCard]
  exact Fintype.card_congr (σ.subtypeEquiv fun _ => Iff.rfl)

instance contentWordAction {n : ℕ} {C : Type*} [DecidableEq C] (a : C → ℕ) :
    MulAction (Equiv.Perm (Fin n)) (ContentWord n a) where
  smul σ w := ⟨w.val ∘ σ.symm, fun c =>
    (congrFun (wordContent_comp_perm w.val σ.symm) c).trans (w.property c)⟩
  one_smul w := by apply Subtype.ext; rfl
  mul_smul σ τ w := by apply Subtype.ext; rfl

@[simp] theorem contentWord_smul_apply {n : ℕ} {C : Type*} [DecidableEq C]
    {a : C → ℕ} (σ : Equiv.Perm (Fin n)) (w : ContentWord n a) (i : Fin n) :
    (σ • w).val i = w.val (σ.symm i) := rfl

theorem exists_perm_of_wordContent_eq {n : ℕ} {C : Type*} [DecidableEq C]
    (w v : Fin n → C) (h : wordContent w = wordContent v) :
    ∃ σ : Equiv.Perm (Fin n), v ∘ σ = w := by
  classical
  let e (c : C) : {i // w i = c} ≃ {i // v i = c} :=
    Fintype.equivOfCardEq (by rw [← wordContent_eq_fiberCard, ← wordContent_eq_fiberCard, h])
  exact ⟨Equiv.ofFiberEquiv e, funext (Equiv.ofFiberEquiv_map e)⟩

theorem sum_wordContent {n : ℕ} {C : Type*} [DecidableEq C] [Fintype C]
    (w : Fin n → C) : ∑ c, wordContent w c = n := by
  classical
  simpa only [wordContent, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_eq_sum_card_fiberwise (f := w) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)).symm

/-- Form a word by allocating exactly the requested finite set of positions to each color. -/
theorem exists_word_of_content {n : ℕ} {C : Type*} [DecidableEq C] [Fintype C]
    (a : C → ℕ) (ha : ∑ c, a c = n) : ∃ w : Fin n → C, wordContent w = a := by
  classical
  let e : Fin n ≃ Σ c, Fin (a c) := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_sigma]
    simpa only [Fintype.card_fin] using ha.symm)
  refine ⟨fun i => (e i).1, funext fun c => ?_⟩
  rw [wordContent_eq_fiberCard]
  let f : {i : Fin n // (e i).1 = c} ≃ Fin (a c) := by
    let E : {i : Fin n // (e i).1 = c} ≃ {y : (Σ j, Fin (a j)) // y.1 = c} :=
      e.subtypeEquiv (fun _ => Iff.rfl)
    refine E.trans
      { toFun := fun ⟨⟨j, b⟩, h⟩ => Eq.mp (congrArg (fun k => Fin (a k)) h) b
        invFun := fun b => ⟨⟨c,b⟩,rfl⟩
        left_inv := ?_
        right_inv := ?_ }
    · rintro ⟨⟨j,b⟩,rfl⟩
      rfl
    · intro b
      rfl
  exact (Fintype.card_congr f).trans (Fintype.card_fin _)

abbrev JoinedWords (n d : ℕ) (a b : Fin d → ℕ) :=
  ContentWord n a × ContentWord n b

def jointWord {n d : ℕ} {a b : Fin d → ℕ} (w : JoinedWords n d a b) :
    Fin n → Fin d × Fin d := fun i => (w.1.val i, w.2.val i)

def jointCount {n d : ℕ} {a b : Fin d → ℕ} (w : JoinedWords n d a b) :
    Fin d × Fin d → Fin (n + 1) := fun p =>
  ⟨wordContent (jointWord w) p, Nat.lt_succ_of_le (by
    unfold wordContent
    simpa only [Fintype.card_fin] using
      (Finset.card_le_univ (Finset.univ.filter fun x => jointWord w x = p)))⟩

noncomputable def Contingency (n d : ℕ) (a b : Fin d → ℕ) :=
  { M : Fin d × Fin d → Fin (n + 1) // tableMargins M a b }

noncomputable instance {n d : ℕ} {a b : Fin d → ℕ} : Fintype (Contingency n d a b) := by
  unfold Contingency
  infer_instance

private theorem wordContent_fst {n d : ℕ} (w : Fin n → Fin d × Fin d) (i : Fin d) :
    wordContent (fun x => (w x).1) i = ∑ j, wordContent w (i,j) := by
  classical
  unfold wordContent
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (w x).2)
    (t := (Finset.univ : Finset (Fin d))) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ext x
  simp [Prod.ext_iff]

private theorem wordContent_snd {n d : ℕ} (w : Fin n → Fin d × Fin d) (j : Fin d) :
    wordContent (fun x => (w x).2) j = ∑ i, wordContent w (i,j) := by
  classical
  unfold wordContent
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x => (w x).1)
    (t := (Finset.univ : Finset (Fin d))) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ext x
  simp [Prod.ext_iff, and_comm]

def joinedToContingency {n d : ℕ} {a b : Fin d → ℕ} (w : JoinedWords n d a b) :
    Contingency n d a b :=
  ⟨jointCount w, ⟨fun i => (wordContent_fst (jointWord w) i).symm.trans (w.1.property i),
    fun j => (wordContent_snd (jointWord w) j).symm.trans (w.2.property j)⟩⟩

theorem joinedToContingency_smul {n d : ℕ} {a b : Fin d → ℕ}
    (σ : Equiv.Perm (Fin n)) (w : JoinedWords n d a b) :
    joinedToContingency (σ • w) = joinedToContingency w := by
  apply Subtype.ext
  funext p
  apply Fin.ext
  exact congrFun (wordContent_comp_perm (jointWord w) σ.symm) p

theorem joinedToContingency_eq_iff {n d : ℕ} {a b : Fin d → ℕ}
    (w v : JoinedWords n d a b) :
    joinedToContingency w = joinedToContingency v ↔
      w ∈ MulAction.orbit (Equiv.Perm (Fin n)) v := by
  constructor
  · intro h
    have hword : wordContent (jointWord v) = wordContent (jointWord w) := by
      funext p
      exact (congrArg (fun t : Contingency n d a b => (t.val p).val) h).symm
    obtain ⟨σ, hσ⟩ := exists_perm_of_wordContent_eq _ _ hword
    refine MulAction.mem_orbit_iff.mpr ⟨σ, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · funext x
      have hx := congrFun hσ (σ.symm x)
      simpa [jointWord, Function.comp_def] using (congrArg Prod.fst hx).symm
    · funext x
      have hx := congrFun hσ (σ.symm x)
      simpa [jointWord, Function.comp_def] using (congrArg Prod.snd hx).symm
  · intro h
    obtain ⟨σ, rfl⟩ := MulAction.mem_orbit_iff.mp h
    exact joinedToContingency_smul σ v

theorem joinedToContingency_surjective {n d : ℕ} {a b : Fin d → ℕ}
    (ha : ∑ i, a i = n) :
    Function.Surjective (joinedToContingency (n := n) (a := a) (b := b)) := by
  classical
  intro M
  have hsum : (∑ p, (M.val p).val) = n := by
    rw [Fintype.sum_prod_type]
    simpa only [M.property.1] using ha
  obtain ⟨w, hw⟩ := exists_word_of_content (fun p => (M.val p).val) hsum
  let u : ContentWord n a := ⟨fun x => (w x).1, fun i => by
    rw [wordContent_fst w, hw, M.property.1]⟩
  let v : ContentWord n b := ⟨fun x => (w x).2, fun j => by
    rw [wordContent_snd w, hw, M.property.2]⟩
  refine ⟨(u,v), Subtype.ext (funext fun p => Fin.ext ?_)⟩
  change wordContent w p = (M.val p).val
  exact congrFun hw p

noncomputable def contingencyOrbitEquiv {n d : ℕ} {a b : Fin d → ℕ}
    (ha : ∑ i, a i = n) :
    Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (JoinedWords n d a b)) ≃
      Contingency n d a b := by
  classical
  let f : Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (JoinedWords n d a b)) →
      Contingency n d a b :=
    Quotient.lift joinedToContingency (fun x y h =>
      (joinedToContingency_eq_iff x y).2 (MulAction.orbitRel_apply.mp h))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro v w h
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ((joinedToContingency_eq_iff v w).1 h))
  · intro M
    obtain ⟨w, hw⟩ := joinedToContingency_surjective ha M
    exact ⟨Quotient.mk _ w, hw⟩

end A1C9.VirtualCharacter
