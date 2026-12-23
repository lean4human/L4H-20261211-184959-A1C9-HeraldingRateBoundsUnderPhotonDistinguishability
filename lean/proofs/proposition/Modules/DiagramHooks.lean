import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

open scoped BigOperators

namespace A1C9.VirtualCharacter

private theorem diagramFiber_eq (μ : YoungDiagram) (k : ℕ) :
    (μ.cells.filter fun c => min c.1 c.2 = k) =
      ({k} ×ˢ Finset.Ico k (μ.rowLen k)) ∪
        (Finset.Ico (k+1) (μ.colLen k) ×ˢ {k}) := by
  ext ⟨i,j⟩
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_Ico, YoungDiagram.mem_cells]
  constructor
  · rintro ⟨hc, hmin⟩
    by_cases h : i ≤ j
    · rw [min_eq_left h] at hmin
      subst i
      exact Or.inl ⟨rfl, h, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩
    · have h' := Nat.lt_of_not_ge h
      rw [min_eq_right h'.le] at hmin
      subst j
      exact Or.inr ⟨⟨h', YoungDiagram.mem_iff_lt_colLen.mp hc⟩, rfl⟩
  · rintro (⟨rfl, hi, hj⟩ | ⟨⟨hi,hj⟩, rfl⟩)
    · exact ⟨YoungDiagram.mem_iff_lt_rowLen.mpr hj, min_eq_left hi⟩
    · exact ⟨YoungDiagram.mem_iff_lt_colLen.mpr hj, min_eq_right (by omega)⟩

/-- Each diagram cell belongs to exactly one diagonal hook, indexed by the
smaller of its two coordinates. The row summand includes the diagonal cell. -/
theorem diagram_card_eq_sum_diagonal_hooks (μ : YoungDiagram) :
    μ.card = ∑ k ∈ (μ.cells.filter fun c => c.1 = c.2).image Prod.fst,
      ((μ.rowLen k - k) + (μ.colLen k - (k+1))) := by
  classical
  rw [show μ.card = μ.cells.card from rfl]
  refine (Finset.card_eq_sum_card_fiberwise (f := fun c : ℕ × ℕ => min c.1 c.2)
    (t := (μ.cells.filter fun c => c.1 = c.2).image Prod.fst) ?_).trans ?_
  · intro ⟨i,j⟩ h
    refine Finset.mem_image.mpr ⟨(min i j, min i j), ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨μ.up_left_mem (min_le_left _ _) (min_le_right _ _) h, rfl⟩
  · apply Finset.sum_congr rfl
    intro k _
    have hd : Disjoint ({k} ×ˢ Finset.Ico k (μ.rowLen k))
        (Finset.Ico (k+1) (μ.colLen k) ×ˢ {k}) := by
      rw [Finset.disjoint_left]
      intro ⟨i,j⟩ h1 h2
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at h1 h2
      omega
    rw [diagramFiber_eq, Finset.card_union_of_disjoint hd]
    simp

end A1C9.VirtualCharacter
