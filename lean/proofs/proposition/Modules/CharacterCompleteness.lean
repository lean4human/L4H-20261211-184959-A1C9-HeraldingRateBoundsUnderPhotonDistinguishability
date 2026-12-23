import VirtualCharacterOrthogonality
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

section Pair

variable {G : Type*} [Group G] [Fintype G]

theorem charPair_sum_left {J : Type*} [Fintype J] (f : J → G → ℂ) (g : G → ℂ) :
    charPair (∑ j, f j) g = ∑ j, charPair (f j) g := by
  simp only [charPair, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem charPair_smul_left (c : ℂ) (f g : G → ℂ) :
    charPair (c • f) g = c * charPair f g := by
  simp only [charPair, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

theorem charPair_zero_left (f : G → ℂ) : charPair 0 f = 0 := by simp [charPair]

theorem charPair_comm (f g : G → ℂ) : charPair f g = charPair g f := by
  unfold charPair
  congr 1
  rw [← Equiv.sum_comp (Equiv.inv G)]
  simp [mul_comm]

theorem charPair_sum_right {J : Type*} [Fintype J] (f : G → ℂ) (g : J → G → ℂ) :
    charPair f (∑ j, g j) = ∑ j, charPair f (g j) := by
  rw [charPair_comm, charPair_sum_left]
  exact Finset.sum_congr rfl fun _ _ => charPair_comm _ _

theorem charPair_smul_right (c : ℂ) (f g : G → ℂ) :
    charPair f (c • g) = c * charPair f g := by
  rw [charPair_comm, charPair_smul_left, charPair_comm g f]

theorem charPair_singleton_left {J : Type*} [Fintype J] (f : J → G → ℂ)
    (c : J → ℂ) (h : ∀ i j, charPair (f i) (f j) = if i = j then 1 else 0)
    (j : J) : charPair (∑ i, c i • f i) (f j) = c j := by
  rw [charPair_sum_left]
  simp_rw [charPair_smul_left, h, mul_ite, mul_one, mul_zero]
  simp

theorem charPair_linearIndependent {J : Type*} [Fintype J] (f : J → G → ℂ)
    (h : ∀ i j, charPair (f i) (f j) = if i = j then 1 else 0) :
    LinearIndependent ℂ f := by
  rw [Fintype.linearIndependent_iffₛ]
  intro a b hab j
  have h' := congrArg (fun k => charPair k (f j)) hab
  rwa [charPair_singleton_left f a h j, charPair_singleton_left f b h j] at h'

theorem charPair_intCombination_norm {J : Type*} [Fintype J] (f : J → G → ℂ)
    (c : J → ℤ) (h : ∀ i j, charPair (f i) (f j) = if i = j then 1 else 0) :
    charPair (∑ i, (c i : ℂ) • f i) (∑ i, (c i : ℂ) • f i) =
      (∑ i, (c i)^2 : ℤ) := by
  rw [charPair_sum_right]
  simp_rw [charPair_smul_right, charPair_singleton_left f (fun i => (c i : ℂ)) h]
  push_cast
  simp only [pow_two]

theorem int_sq_sum_eq_one {J : Type*} [Fintype J] (c : J → ℤ)
    (h : ∑ i, (c i)^2 = 1) :
    ∃ i, (c i = 1 ∨ c i = -1) ∧ ∀ j, j ≠ i → c j = 0 := by
  have hn : ∃ i, c i ≠ 0 := by
    by_contra! H
    simp [H] at h
  obtain ⟨i, hi⟩ := hn
  have hs : (c i)^2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (c j)) (Finset.mem_univ i)
  have hunit : c i = 1 ∨ c i = -1 := by
    have hb : -1 ≤ c i ∧ c i ≤ 1 := by constructor <;> nlinarith only [hs]
    omega
  have hp : (c i)^2 = 1 := by rcases hunit with h' | h' <;> norm_num [h']
  have hz : (∑ j ∈ (Finset.univ : Finset J).erase i, (c j)^2) = 0 := by
    have hsplit := Finset.sum_erase_add (Finset.univ : Finset J)
      (fun j => (c j)^2) (Finset.mem_univ i)
    omega
  refine ⟨i, hunit, ?_⟩
  intro j hj
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hz
    j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  simpa only [pow_two, mul_eq_zero, or_self] using hzero

/-- Positive dimension selects the sign of a norm-one virtual character. -/
theorem positive_intCombination_eq_constituent {J : Type*} [Fintype J]
    (f : J → G → ℂ) (c : J → ℤ)
    (h : ∀ i j, charPair (f i) (f j) = if i = j then 1 else 0)
    (hpos : ∀ i, 0 < (f i 1).re)
    (hnorm : charPair (∑ i, (c i : ℂ) • f i) (∑ i, (c i : ℂ) • f i) = 1)
    (hdegree : 0 < ((∑ i, (c i : ℂ) • f i) 1).re) :
    ∃ i, (∑ j, (c j : ℂ) • f j) = f i := by
  rw [charPair_intCombination_norm f c h] at hnorm
  have hZ : ∑ i, (c i)^2 = 1 := by exact_mod_cast hnorm
  obtain ⟨i, hi, hz⟩ := int_sq_sum_eq_one c hZ
  have hsum : (∑ j, (c j : ℂ) • f j) = (c i : ℂ) • f i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [hz j hj]
    · simp
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · simp [hsum, hi]
  · simp only [hsum, hi, Int.cast_neg, Int.cast_one, neg_smul, one_smul, Pi.neg_apply,
      Complex.neg_re] at hdegree
    linarith [hpos i]

end Pair

/-- Class-function rank bound, supplied by actual permutation cycle partitions. -/
theorem cycleClass_card_le_partitions {n : ℕ} (C : Type*) [Fintype C]
    (lift : C → (Equiv.Perm (Fin n) → ℂ)) (lin : LinearIndependent ℂ lift)
    (hclass : ∀ c σ τ, σ.partition = τ.partition → lift c σ = lift c τ) :
    Fintype.card C ≤ Fintype.card (Nat.Partition n) := by
  classical
  let representative (p : (Fintype.card (Fin n)).Partition) : Equiv.Perm (Fin n) :=
    if h : ∃ σ : Equiv.Perm (Fin n), σ.partition = p then Classical.choose h else 1
  let f (c : C) (p : (Fintype.card (Fin n)).Partition) := lift c (representative p)
  have hrep (σ : Equiv.Perm (Fin n)) : (representative σ.partition).partition = σ.partition := by
    unfold representative
    have h : ∃ τ : Equiv.Perm (Fin n), τ.partition = σ.partition := ⟨σ,rfl⟩
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  have hf : LinearIndependent ℂ f := by
    rw [Fintype.linearIndependent_iffₛ]
    intro u v huv
    apply Fintype.linearIndependent_iffₛ.mp lin u v
    funext σ
    have hσ := congrFun huv σ.partition
    simp only [Finset.sum_apply, Pi.smul_apply] at hσ ⊢
    simpa only [f, hclass _ (representative σ.partition) σ (hrep σ)] using hσ
  simpa only [Module.finrank_pi, Fintype.card_fin] using hf.fintype_card_le_finrank

/-- A full orthonormal family of class functions admits no additional
norm-one class function orthogonal to all of them. -/
theorem no_extra_character {n : ℕ} {C : Type*} [Fintype C]
    (hc : Fintype.card C = Fintype.card (Nat.Partition n))
    (f : C → Equiv.Perm (Fin n) → ℂ)
    (hpair : ∀ i j, charPair (f i) (f j) = if i = j then 1 else 0)
    (hclass : ∀ c σ τ, σ.partition = τ.partition → f c σ = f c τ)
    (g : Equiv.Perm (Fin n) → ℂ) (hgnorm : charPair g g = 1)
    (hgclass : ∀ σ τ, σ.partition = τ.partition → g σ = g τ) :
    ∃ c, charPair g (f c) ≠ 0 := by
  classical
  by_contra! hz
  let e : Option C → Equiv.Perm (Fin n) → ℂ := fun c => c.elim g f
  have he : ∀ i j, charPair (e i) (e j) = if i = j then 1 else 0 := by
    intro i j
    cases i with
    | none =>
      cases j <;> simp [e, hgnorm, hz]
    | some x =>
      cases j with
      | none => simp [e, charPair_comm (f x) g, hz]
      | some y => simpa [e] using hpair x y
  have hce : ∀ c σ τ, σ.partition = τ.partition → e c σ = e c τ := by
    intro c σ τ ht
    cases c with
    | none => exact hgclass σ τ ht
    | some c => exact hclass c σ τ ht
  have hbound := cycleClass_card_le_partitions (Option C) e (charPair_linearIndependent e
    (fun i j => by by_cases h : i = j <;> simpa [h] using he i j)) hce
  simp only [Fintype.card_option, hc] at hbound
  omega

end A1C9.VirtualCharacter
