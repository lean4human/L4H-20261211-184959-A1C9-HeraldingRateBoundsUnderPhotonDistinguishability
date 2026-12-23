import SimpleCoordinates
import PartitionCoordinates

open scoped BigOperators Classical MonoidAlgebra

namespace A1C9.VirtualCharacter

theorem partitionRows_injective (n : ℕ) : Function.Injective (@partitionRows n) := by
  intro p q he
  have hrow (i : ℕ) :
      (YoungDiagram.ofPartition p).rowLen i = (YoungDiagram.ofPartition q).rowLen i := by
    by_cases hi : i < n + 1
    · exact congrFun he ⟨i, hi⟩
    · rw [partition_rowLen_zero_of_le p (by omega), partition_rowLen_zero_of_le q (by omega)]
  have hμ : YoungDiagram.ofPartition p = YoungDiagram.ofPartition q := by
    apply YoungDiagram.ext
    apply Finset.ext
    rintro ⟨i,j⟩
    change (i,j) ∈ YoungDiagram.ofPartition p ↔ (i,j) ∈ YoungDiagram.ofPartition q
    rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, hrow i]
  exact (YoungDiagram.equivPartition (n := n)).symm.injective (Subtype.ext hμ)

private theorem character_constant_on_partition {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) {g h : Equiv.Perm (Fin n)}
    (he : g.partition = h.partition) : ρ.character g = ρ.character h := by
  obtain ⟨k, hk⟩ := isConj_iff.mp (Equiv.Perm.partition_eq_of_isConj.mpr he)
  rw [← hk, Representation.char_conj]

private noncomputable def paddedCharacter {n : ℕ} (p : Nat.Partition n) :
    Equiv.Perm (Fin n) → ℂ := determinantCharacter n (partitionRows p)

private theorem paddedCharacter_pair {n : ℕ} (p q : Nat.Partition n) :
    charPair (paddedCharacter p) (paddedCharacter q) = if p = q then 1 else 0 := by
  unfold paddedCharacter
  rw [determinantCharacter_pair (partitionRows_antitone p) (partitionRows_antitone q)
    (partitionRows_sum p) (partitionRows_sum q)]
  by_cases h : p = q
  · subst q
    simp
  · rw [ite_eq_right (fun h' => h (partitionRows_injective n h')), ite_eq_right h]

private theorem paddedCharacter_class {n : ℕ} (p : Nat.Partition n)
    (g h : Equiv.Perm (Fin n)) (he : g.partition = h.partition) :
    paddedCharacter p g = paddedCharacter p h := by
  obtain ⟨s, S, hS, hchar⟩ := determinantCharacter_eq_constituent (partitionRows p)
    (partitionRows_sum p) (partitionRows_antitone p)
  change determinantCharacter n (partitionRows p) g = determinantCharacter n (partitionRows p) h
  rw [hchar]
  exact character_constant_on_partition _ he

private theorem paddedCharacter_identify {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [Representation.IsIrreducible ρ]
    (p : Nat.Partition n) (hp : charPair ρ.character (paddedCharacter p) ≠ 0) :
    ρ.character = paddedCharacter p := by
  classical
  obtain ⟨s, S, hS, hchar⟩ := determinantCharacter_eq_constituent (partitionRows p)
    (partitionRows_sum p) (partitionRows_antitone p)
  let tau : Representation ℂ (Equiv.Perm (Fin n)) (S.restrictScalars ℂ) :=
    constituentRep (hookYoungRep (n := n) (partitionRows p) s) S
  let _ : Representation.IsIrreducible (k := ℂ) (V := S.restrictScalars ℂ) tau := hS
  have ht : paddedCharacter p = Representation.character (V := S.restrictScalars ℂ) tau := hchar
  rw [ht] at hp ⊢
  by_contra he
  apply hp
  rw [charPair_irreducible_eq_test (W := S.restrictScalars ℂ) ρ tau, ite_eq_right he]

/-- Every simple character of the actual permutation group belongs to
the indexed family of padded determinant characters. -/
theorem irreducible_character_eq_partition {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [Representation.IsIrreducible ρ] :
    ∃ p : Nat.Partition n, ρ.character = determinantCharacter n (partitionRows p) := by
  classical
  have hnorm : charPair ρ.character ρ.character = 1 := by
    rw [charPair_irreducible_eq_test ρ ρ, ite_eq_left rfl]
  obtain ⟨p, hp⟩ := no_extra_character (n := n) (C := Nat.Partition n) rfl
    paddedCharacter (fun i j => by by_cases h : i = j <;> simpa [h] using paddedCharacter_pair i j)
    paddedCharacter_class ρ.character hnorm (fun _ _ he => character_constant_on_partition ρ he)
  exact ⟨p, paddedCharacter_identify ρ p hp⟩

/-- Final representation-theoretic interface. Every finite-dimensional
irreducible of S_n has a frozen scalar from the exact determinant family. -/
theorem frozenCentral_irreducible_in_falling_spectrum {n : ℕ}
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm (Fin n)) V) [Representation.IsIrreducible ρ] :
    ∃ p : Nat.Partition n, frozenCentral ρ =
      (fallingDetScalar (partitionRows p) : ℂ) • (1 : Module.End ℂ V) := by
  obtain ⟨p, hp⟩ := irreducible_character_eq_partition ρ
  let _ := IsSimpleModule.nontrivial ℂ[Equiv.Perm (Fin n)] ρ.asModule
  have hd := Module.finrank_pos (R := ℂ) (M := ρ.asModule)
  rw [ρ.asModuleEquiv.finrank_eq] at hd
  exact ⟨p, frozenCentral_eq_fallingDetScalar_of_character ρ _ (partitionRows_sum p) hd hp⟩

end A1C9.VirtualCharacter
