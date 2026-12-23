import Mathlib.Data.List.Range
import Mathlib.Tactic

namespace A1C9.VirtualCharacter

/-- Enumerate decreasing lists with prescribed length and sum. The cap is
exclusive. Arms use minimum 1 and legs use minimum 0. -/
def strictCoordinateLists (minimum : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, total => if total = 0 then [[]] else []
  | len + 1, cap, total =>
      ((List.range (min cap (total + 1))).filter (fun x => decide (minimum ≤ x))).flatMap
        fun x => (strictCoordinateLists minimum len x (total - x)).map (List.cons x)

theorem mem_strictCoordinateLists {minimum cap : ℕ} {l : List ℕ}
    (hdesc : l.Pairwise (· > ·)) (hlo : ∀ x ∈ l, minimum ≤ x)
    (hhi : ∀ x ∈ l, x < cap) :
    l ∈ strictCoordinateLists minimum l.length cap l.sum := by
  induction l generalizing cap with
  | nil => simp [strictCoordinateLists]
  | cons a l ih =>
      obtain ⟨halt, hlt⟩ := List.pairwise_cons.mp hdesc
      have hcap := hhi a (by simp)
      have hmin := hlo a (by simp)
      have hrest := ih hlt (fun x hx => hlo x (by simp [hx])) halt
      simp only [List.length_cons, List.sum_cons, strictCoordinateLists]
      apply List.mem_flatMap.mpr
      refine ⟨a, ?_, ?_⟩
      · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        exact ⟨lt_min hcap (by omega), hmin⟩
      · apply List.mem_map.mpr
        exact ⟨l, by simpa only [Nat.add_sub_cancel_left] using hrest, rfl⟩

end A1C9.VirtualCharacter
