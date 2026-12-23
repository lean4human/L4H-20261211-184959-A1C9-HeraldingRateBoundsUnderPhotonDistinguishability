import DiagramHooks
import FrobeniusCoordinates
import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

/-- Pad all partition diagrams to n+1 rows. There is room even for the
empty partition, and the zero padding changes neither size nor character. -/
noncomputable def partitionRows {n : ℕ} (p : Nat.Partition n) : RowIndex n → ℕ :=
  fun i => (YoungDiagram.ofPartition p).rowLen i.val

theorem partitionRows_antitone {n : ℕ} (p : Nat.Partition n) :
    Antitone (partitionRows p) :=
  fun _ _ hij => (YoungDiagram.ofPartition p).rowLen_anti _ _ hij

theorem partition_rowLen_zero_of_le {n : ℕ} (p : Nat.Partition n) {i : ℕ}
    (hi : n ≤ i) : (YoungDiagram.ofPartition p).rowLen i = 0 := by
  let μ := YoungDiagram.ofPartition p
  have hc : μ.colLen 0 ≤ n := by
    rw [YoungDiagram.colLen_eq_card, ← YoungDiagram.card_ofPartition p]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  by_contra hn
  have hcell : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hn)
  have hlt := YoungDiagram.mem_iff_lt_colLen.mp hcell
  omega

theorem partitionRows_sum {n : ℕ} (p : Nat.Partition n) : ∑ i, partitionRows p i = n := by
  classical
  let μ := YoungDiagram.ofPartition p
  have hcell (c : ℕ × ℕ) (hc : c ∈ μ.cells) : c.1 ∈ Finset.range (n + 1) := by
    by_contra h
    have hge : n + 1 ≤ c.1 := Nat.le_of_not_gt (fun hl => h (Finset.mem_range.mpr hl))
    have hle : n ≤ c.1 := by omega
    have hz := partition_rowLen_zero_of_le p hle
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp (show c ∈ μ from hc)
    change c.2 < (YoungDiagram.ofPartition p).rowLen c.1 at hlt
    omega
  have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) hcell
  change μ.card = _ at hcard
  calc
    ∑ i, partitionRows p i = ∑ i ∈ Finset.range (n+1), μ.rowLen i := by
      exact Fin.sum_univ_eq_sum_range μ.rowLen (n + 1)
    _ = μ.card := by
      rw [hcard]
      apply Finset.sum_congr rfl
      intro i _
      rw [YoungDiagram.rowLen_eq_card, YoungDiagram.row]
    _ = n := YoungDiagram.card_ofPartition p


theorem partitionColumnHeight_eq {n : ℕ} (p : Nat.Partition n) (j : RowIndex n) :
    columnHeight (partitionRows p) j = (YoungDiagram.ofPartition p).colLen j.val := by
  let μ := YoungDiagram.ofPartition p
  let S := Finset.univ.filter fun i : RowIndex n => j.val < partitionRows p i
  have hbound : μ.colLen j.val ≤ n := by
    rw [YoungDiagram.colLen_eq_card]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (YoungDiagram.card_ofPartition p)
  have hmap : S.map Fin.valEmbedding = Finset.range (μ.colLen j.val) := by
    ext i
    rw [Finset.mem_map, Finset.mem_range]
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr
        (Finset.mem_filter.mp hk).2)
    · intro hi
      exact ⟨⟨i, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)⟩, rfl⟩
  change S.card = _
  rw [← Finset.card_map Fin.valEmbedding, hmap, Finset.card_range]

theorem partition_diagonal_hook_sum {n : ℕ} (p : Nat.Partition n) :
    ∑ i ∈ diagonalRows (partitionRows p),
      (rowArm (partitionRows p) i + rowLeg (partitionRows p) i) = n := by
  classical
  let μ := YoungDiagram.ofPartition p
  let S := diagonalRows (partitionRows p)
  have hdiag : S.map Fin.valEmbedding =
      (μ.cells.filter fun c => c.1 = c.2).image Prod.fst := by
    ext i
    rw [Finset.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(j.val,j.val), Finset.mem_filter.mpr
        ⟨YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp hj).2, rfl⟩, rfl⟩
    · rintro ⟨⟨a,b⟩, hab, rfl⟩
      obtain ⟨hc, he⟩ := Finset.mem_filter.mp hab
      change a = b at he
      subst b
      have hr := YoungDiagram.mem_iff_lt_rowLen.mp (show (a,a) ∈ μ from hc)
      have hn : a < n + 1 := by
        by_contra h
        have hz := partition_rowLen_zero_of_le p (i := a) (by omega)
        change a < (YoungDiagram.ofPartition p).rowLen a at hr
        omega
      exact ⟨⟨a, hn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, rfl⟩
  calc
    _ = ∑ i ∈ S, ((μ.rowLen i.val - i.val) + (μ.colLen i.val - (i.val+1))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [rowArm, rowLeg, partitionColumnHeight_eq]
      rfl
    _ = ∑ i ∈ S.map Fin.valEmbedding, ((μ.rowLen i - i) + (μ.colLen i - (i+1))) :=
      (Finset.sum_map S Fin.valEmbedding (fun i => (μ.rowLen i - i) + (μ.colLen i - (i+1)))).symm
    _ = μ.card := by rw [hdiag, ← diagram_card_eq_sum_diagonal_hooks]
    _ = n := YoungDiagram.card_ofPartition p

theorem partition_arm_pos {n : ℕ} (p : Nat.Partition n)
    {i : RowIndex n} (hi : i ∈ diagonalRows (partitionRows p)) :
    0 < rowArm (partitionRows p) i := by
  exact Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2

theorem partition_arm_strictAntiOn {n : ℕ} (p : Nat.Partition n) :
    StrictAntiOn (rowArm (partitionRows p)) (diagonalRows (partitionRows p) : Set (RowIndex n)) := by
  intro i hi j hj hij
  have hj' : j.val < partitionRows p j := (Finset.mem_filter.mp hj).2
  have hle := partitionRows_antitone p hij.le
  change i.val < j.val at hij
  unfold rowArm
  omega

theorem partition_leg_strictAntiOn {n : ℕ} (p : Nat.Partition n) :
    StrictAntiOn (rowLeg (partitionRows p)) (diagonalRows (partitionRows p) : Set (RowIndex n)) := by
  intro i hi j hj hij
  have hc : j.val < (YoungDiagram.ofPartition p).colLen j.val :=
    YoungDiagram.mem_iff_lt_colLen.mp
      (YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp hj).2)
  change i.val < j.val at hij
  have hle := (YoungDiagram.ofPartition p).colLen_anti _ _ hij.le
  unfold rowLeg
  rw [partitionColumnHeight_eq, partitionColumnHeight_eq]
  omega

end A1C9.VirtualCharacter
