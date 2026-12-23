import RowScalar
import Mathlib.Order.Interval.Finset.Fin
import PartitionCoordinates

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

private theorem colHeight_lt_iff {d : ℕ} (rows : RowIndex d → ℕ) (hr : Antitone rows)
    (i j : RowIndex d) : i.val < columnHeight rows j ↔ j.val < rows i := by
  classical
  let S := Finset.univ.filter fun b : RowIndex d => j.val < rows b
  by_cases hi : j.val < rows i
  · have hsub : (Finset.univ.filter fun b : RowIndex d => b ≤ i) ⊆ S := by
      intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans_le
        (hr (Finset.mem_filter.mp hb).2)⟩
    have hc := Finset.card_le_card hsub
    have he : (Finset.univ.filter fun b : RowIndex d => b ≤ i) = Finset.Iic i := by
      ext b
      simp
    rw [he, Fin.card_Iic] at hc
    exact iff_of_true (by exact hc) hi
  · have hsub : S ⊆ (Finset.univ.filter fun b : RowIndex d => b < i) := by
      intro b hb
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hb'
      exact hi ((Finset.mem_filter.mp hb).2.trans_le (hr (le_of_not_gt hb')))
    have hc := Finset.card_le_card hsub
    have he : (Finset.univ.filter fun b : RowIndex d => b < i) = Finset.Iio i := by
      ext b
      simp
    rw [he, Fin.card_Iio] at hc
    exact iff_of_false (not_lt_of_ge hc) hi

private theorem rowPole_strictAnti {d : ℕ} (rows : RowIndex d → ℕ) (hr : Antitone rows) :
    StrictAnti (rowPole rows) := by
  intro i j hij
  have h := hr hij.le
  have hv : i.val < j.val := hij
  simp only [rowPole]
  omega

private def unusedRowIndices {d : ℕ} (rows : RowIndex d → ℕ) : Finset (RowIndex d) :=
  Finset.univ.filter fun i => rows i ≤ i.val

private def canceledValue {d : ℕ} (rows : RowIndex d → ℕ) (i : RowIndex d) : ℕ :=
  i.val - rows i

/-- The nonpositive row poles give the canceled range factors. Its complement
is exactly the leg sizes, by disjointness and cardinality. -/
theorem frobenius_leg_complement {d : ℕ} (rows : RowIndex d → ℕ) (hr : Antitone rows) :
    Finset.range (d + 1) \ (unusedRowIndices rows).image (canceledValue rows) =
      (diagonalRows rows).image (rowLeg rows) := by
  classical
  let P := diagonalRows rows
  let Z := unusedRowIndices rows
  let N := Z.image (canceledValue rows)
  let L := P.image (rowLeg rows)
  let R := Finset.range (d + 1)
  have hN : N ⊆ R := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (lt_of_le_of_lt (Nat.sub_le _ _) i.isLt)
  have hheight (i : RowIndex d) : columnHeight rows i ≤ d + 1 := by
    unfold columnHeight
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have hP (i : RowIndex d) (hi : i ∈ P) : i.val < columnHeight rows i :=
    (colHeight_lt_iff rows hr i i).mpr (Finset.mem_filter.mp hi).2
  have hL : L ⊆ R := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hh := hheight i
    simp only [rowLeg, R, Finset.mem_range]
    omega
  have hdisj : Disjoint L N := by
    apply Finset.disjoint_left.mpr
    intro x hxL hxN
    obtain ⟨j, hj, heL⟩ := Finset.mem_image.mp hxL
    obtain ⟨i, hi, heN⟩ := Finset.mem_image.mp hxN
    have hj' := hP j hj
    have hi' : rows i ≤ i.val := (Finset.mem_filter.mp hi).2
    by_cases h : i.val < columnHeight rows j
    · have hrow := (colHeight_lt_iff rows hr i j).mp h
      simp only [rowLeg] at heL
      simp only [canceledValue] at heN
      omega
    · have hrow : rows i ≤ j.val := Nat.le_of_not_gt (fun hh =>
        h ((colHeight_lt_iff rows hr i j).mpr hh))
      simp only [rowLeg] at heL
      simp only [canceledValue] at heN
      omega
  have hncard : N.card = Z.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    apply (rowPole_strictAnti rows hr).injective
    have h₁ : rows i ≤ i.val := (Finset.mem_filter.mp hi).2
    have h₂ : rows j ≤ j.val := (Finset.mem_filter.mp hj).2
    simp only [canceledValue] at he
    simp only [rowPole]
    omega
  have hlcard : L.card = P.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    have hm : Antitone (columnHeight rows) := by
      intro a b hab
      apply Finset.card_le_card
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (show a.val ≤ b.val from hab).trans_lt (Finset.mem_filter.mp hx).2⟩
    have hi' := hP i hi
    have hj' := hP j hj
    simp only [rowLeg] at he
    rcases lt_trichotomy i j with hij | h | hji
    · have hh := hm hij.le
      change i.val < j.val at hij
      omega
    · exact h
    · have hh := hm hji.le
      change j.val < i.val at hji
      omega
  have hcount : P.card + Z.card = d + 1 := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (RowIndex d))) (fun i => i.val < rows i)
    simpa [P, Z, diagonalRows, unusedRowIndices, not_lt] using h
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    exact Finset.mem_sdiff.mpr ⟨hL hx, fun hy => (Finset.disjoint_left.mp hdisj) hx hy⟩
  · rw [Finset.card_sdiff_of_subset hN, hncard, hlcard]
    simp only [R, Finset.card_range]
    omega


private theorem rowNode_sub_eq_pole_sub {d : ℕ} (rows : RowIndex d → ℕ)
    (i j : RowIndex d) :
    (rowNode rows i : ℚ) - (rowNode rows j : ℚ) =
      (rowPole rows i : ℚ) - (rowPole rows j : ℚ) := by
  have hi : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  have hj : j.val ≤ d := Nat.le_of_lt_succ j.isLt
  simp only [rowNode, rowPole, Nat.cast_add, Nat.cast_sub hi, Nat.cast_sub hj, Int.cast_sub,
    Int.cast_natCast]
  ring

private theorem rowArm_mul_falling_eq_prod {d : ℕ} (rows : RowIndex d → ℕ)
    (i : RowIndex d) (hi : i ∈ diagonalRows rows) :
    (rowArm rows i : ℚ) * ((rowNode rows i).descFactorial d : ℚ) =
      ∏ k ∈ Finset.range (d + 1), ((rowArm rows i : ℚ) + k) := by
  have hrow := (Finset.mem_filter.mp hi).2
  have hival : i.val ≤ d := Nat.le_of_lt_succ i.isLt
  have hnode : rowNode rows i = rowArm rows i + d := by
    simp only [rowNode, rowArm]
    omega
  rw [hnode, Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  conv_rhs => rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]

  congr 1
  refine Finset.prod_bij (fun k _ => d - 1 - k) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega)
  · intro k hk l hl he
    have hk' := Finset.mem_range.mp hk
    have hl' := Finset.mem_range.mp hl
    omega
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    exact ⟨d - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    have hk' := Finset.mem_range.mp hk
    -- Index k on the left corresponds to d-1-k on the right, before its successor.
    have h : rowArm rows i + d - k = rowArm rows i + (d - 1 - k + 1) := by omega
    rw [h, Nat.cast_add]

/-- Positive-pole residue in the checker normalization. -/
theorem rowWeight_mul_arm_eq_frobenius {d : ℕ} (rows : RowIndex d → ℕ)
    (hr : Antitone rows) (i : RowIndex d) (hi : i ∈ diagonalRows rows) :
    rowDividedWeight rows i * (rowArm rows i : ℚ) =
      (∏ j ∈ diagonalRows rows, ((rowArm rows i : ℚ) + (rowLeg rows j : ℚ))) /
        ∏ j ∈ (diagonalRows rows).erase i,
          ((rowArm rows i : ℚ) - (rowArm rows j : ℚ)) := by
  classical
  let P := diagonalRows rows
  let Z := unusedRowIndices rows
  let N := Z.image (canceledValue rows)
  let R := Finset.range (d + 1)
  let p : ℚ := rowArm rows i
  have hp : 0 < p := by
    change (0 : ℚ) < (rows i - i.val : ℕ)
    exact_mod_cast Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2
  have hP (j : RowIndex d) (hj : j ∈ P) : (rowPole rows j : ℚ) = (rowArm rows j : ℚ) := by
    simp only [rowPole, rowArm, Int.cast_sub, Int.cast_natCast]
    rw [Nat.cast_sub (Nat.le_of_lt (Finset.mem_filter.mp hj).2)]
  have hZ (j : RowIndex d) (hj : j ∈ Z) : (rowPole rows j : ℚ) = -(canceledValue rows j : ℚ) := by
    simp only [rowPole, canceledValue, Int.cast_sub, Int.cast_natCast]
    rw [Nat.cast_sub ((Finset.mem_filter.mp hj).2)]
    ring
  have hNinj : Set.InjOn (canceledValue rows) Z := by
    intro j hj k hk he
    apply (rowPole_strictAnti rows hr).injective
    have h₁ : rows j ≤ j.val := (Finset.mem_filter.mp hj).2
    have h₂ : rows k ≤ k.val := (Finset.mem_filter.mp hk).2
    simp only [canceledValue] at he
    simp only [rowPole]
    omega
  have hLinj : Set.InjOn (rowLeg rows) P := by
    intro j hj k hk he
    have hh (x : RowIndex d) (hx : x ∈ P) : x.val < columnHeight rows x :=
      (colHeight_lt_iff rows hr x x).mpr (Finset.mem_filter.mp hx).2
    have hm : Antitone (columnHeight rows) := by
      intro x y hxy
      apply Finset.card_le_card
      intro l hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (show x.val ≤ y.val from hxy).trans_lt (Finset.mem_filter.mp hl).2⟩
    have hj' := hh j hj
    have hk' := hh k hk
    simp only [rowLeg] at he
    rcases lt_trichotomy j k with hjk | hjk | hkj
    · have h := hm hjk.le
      change j.val < k.val at hjk
      omega
    · exact hjk
    · have h := hm hkj.le
      change k.val < j.val at hkj
      omega
  have hdisj : Disjoint (P.erase i) Z := by
    apply Finset.disjoint_left.mpr
    intro j hj hz
    exact (Nat.not_le_of_gt (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2)
      (Finset.mem_filter.mp hz).2
  have hunion : (P.erase i) ∪ Z = (Finset.univ : Finset (RowIndex d)).erase i := by
    ext j
    by_cases h : j.val < rows j
    · simp [P, Z, diagonalRows, unusedRowIndices, h, Nat.not_le_of_gt h]
    · have hj : j ≠ i := by rintro rfl; exact h (Finset.mem_filter.mp hi).2
      simp [P, Z, diagonalRows, unusedRowIndices, h, Nat.le_of_not_gt h, hj]
  have hd :
      (∏ j ∈ (Finset.univ : Finset (RowIndex d)).erase i,
        ((rowNode rows i : ℚ) - (rowNode rows j : ℚ))) =
      (∏ j ∈ P.erase i, (p - (rowArm rows j : ℚ))) * ∏ k ∈ N, (p + k) := by
    rw [← hunion, Finset.prod_union hdisj, Finset.prod_image hNinj]
    congr 1
    · apply Finset.prod_congr rfl
      intro j hj
      rw [rowNode_sub_eq_pole_sub, hP i hi, hP j (Finset.mem_of_mem_erase hj)]
    · apply Finset.prod_congr rfl
      intro j hj
      rw [rowNode_sub_eq_pole_sub, hP i hi, hZ j hj, sub_neg_eq_add]
  have hN : N ⊆ R := by
    intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr ((Nat.sub_le _ _).trans_lt j.isLt)
  have hc : (∏ k ∈ R, (p + k)) =
      (∏ j ∈ P, (p + (rowLeg rows j : ℚ))) * ∏ k ∈ N, (p + k) := by
    calc
      _ = (∏ k ∈ R \ N, (p + k)) * ∏ k ∈ N, (p + k) := (Finset.prod_sdiff hN).symm
      _ = _ := by rw [frobenius_leg_complement rows hr, Finset.prod_image hLinj]
  have hne : (∏ k ∈ N, (p + (k : ℚ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => ne_of_gt (add_pos_of_pos_of_nonneg hp (by positivity))
  unfold rowDividedWeight
  rw [div_mul_eq_mul_div, mul_comm _ (rowArm rows i : ℚ),
    rowArm_mul_falling_eq_prod rows i hi, hc, hd, mul_div_mul_right _ _ hne]

theorem fallingDetScalar_eq_frobeniusScalar {d : ℕ} (rows : RowIndex d → ℕ)
    (hr : Antitone rows) :
    fallingDetScalar rows = frobeniusScalar rows := by
  classical
  rw [fallingDetScalar_eq_diagonalSum rows hr]
  unfold frobeniusScalar
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hp : 0 < rowArm rows i := Nat.sub_pos_of_lt (Finset.mem_filter.mp hi).2
  have hp' : rowArm rows i - 1 + 1 = rowArm rows i := Nat.sub_add_cancel (by omega)
  have h := photonPolynomial_succ_eq_moment (∑ j, rows j) (rowArm rows i - 1)
  rw [hp'] at h
  rw [h, ← rowWeight_mul_arm_eq_frobenius rows hr i hi]
  ring

theorem partitionScalar_eq_frobeniusScalar {n : ℕ} (p : Nat.Partition n) :
    fallingDetScalar (partitionRows p) = frobeniusScalar (partitionRows p) :=
  fallingDetScalar_eq_frobeniusScalar _ (partitionRows_antitone p)

end A1C9.VirtualCharacter
