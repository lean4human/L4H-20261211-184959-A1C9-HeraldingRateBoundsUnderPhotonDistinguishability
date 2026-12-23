import LowDiagonalComplete
import FinitePilot
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- Elementary coefficients of the monic polynomial whose factors are x+b. -/
def legElementary : List ℕ → ℕ → ℕ
  | [], j => if j = 0 then 1 else 0
  | _ :: _, 0 => 1
  | b :: l, j+1 => legElementary l (j+1) + b*legElementary l j

theorem legElementary_zero (l : List ℕ) : legElementary l 0 = 1 := by
  cases l <;> simp [legElementary]

theorem legElementary_one (l : List ℕ) : legElementary l 1 = l.sum := by
  induction l with
  | nil => decide
  | cons b l ih => simp [legElementary, ih, legElementary_zero, add_comm]

theorem legElementary_gt_length (l : List ℕ) {j : ℕ} (hj : l.length < j) :
    legElementary l j = 0 := by
  induction l generalizing j with
  | nil => simp [legElementary, show j ≠ 0 by simpa using hj.ne']
  | cons b l ih =>
    cases j with
    | zero => simp at hj
    | succ j =>
      have h : l.length < j := by simp only [List.length_cons] at hj; omega
      simp [legElementary, ih h, ih (h.trans (Nat.lt_succ_self j))]

theorem legProduct_eq (l : List ℕ) (x : ℤ) :
    (List.map (fun b : ℕ => x+(b:ℤ)) l).prod =
      ∑ j ∈ Finset.range (l.length+1), (legElementary l j:ℤ)*x^(l.length-j) := by
  induction l with
  | nil => simp [legElementary]
  | cons b l ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rw [ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    rw [Finset.sum_range_succ' (f := fun j => (legElementary (b :: l) j : ℤ)*x^(l.length+1-j)),
      Finset.sum_range_succ (f := fun j => x*((legElementary l j:ℤ)*x^(l.length-j)))]
    have htop : legElementary l (l.length+1) = 0 :=
      legElementary_gt_length l (Nat.lt_succ_self _)
    have hsum : (∑ j ∈ Finset.range l.length, x*((legElementary l j:ℤ)*x^(l.length-j))) +
          x*((legElementary l l.length:ℤ)*x^(l.length-l.length)) =
        ∑ j ∈ Finset.range (l.length+1), x*((legElementary l j:ℤ)*x^(l.length-j)) :=
      (Finset.sum_range_succ _ _).symm
    -- Shift the x-weighted sum by one index, retaining its leading coefficient.
    have hxsum :
        (∑ j ∈ Finset.range (l.length+1), x*((legElementary l j:ℤ)*x^(l.length-j))) =
          (∑ j ∈ Finset.range (l.length+1),
            (legElementary l (j+1):ℤ)*x^(l.length-j)) + x^(l.length+1) := by
      rw [Finset.sum_range_succ' (f := fun j => x*((legElementary l j:ℤ)*x^(l.length-j)))]
      simp only [legElementary_zero, Nat.cast_one, Nat.sub_zero, one_mul]
      rw [show x*x^l.length = x^(l.length+1) by rw [pow_succ, mul_comm]]
      congr 1
      rw [Finset.sum_range_succ]
      simp only [htop, Nat.cast_zero, zero_mul, add_zero]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show l.length-j = (l.length-(j+1))+1 by omega, pow_succ]
      ring
    rw [hsum, hxsum]
    simp only [legElementary, Nat.cast_one, one_mul, Nat.sub_zero, Nat.add_sub_add_right]
    rw [show ((∑ j ∈ Finset.range (l.length+1), (legElementary l (j+1):ℤ)*x^(l.length-j)) +
          x^(l.length+1)) +
          (∑ j ∈ Finset.range (l.length+1), (b:ℤ)*((legElementary l j:ℤ)*x^(l.length-j))) =
        ((∑ j ∈ Finset.range (l.length+1), (legElementary l (j+1):ℤ)*x^(l.length-j)) +
          (∑ j ∈ Finset.range (l.length+1), (b:ℤ)*((legElementary l j:ℤ)*x^(l.length-j)))) +
          x^(l.length+1) by abel]
    rw [← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    push_cast
    ring

/-- A finite recurrence table for upper bounds on elementary coefficients.
The induction is valid for arbitrary ordered or unordered leg lists. -/
theorem legElementary_le_of_table
    (U : ℕ → ℕ → ℕ → ℕ) {H M : ℕ}
    (h0 : ∀ h ≤ H, ∀ m ≤ M, 1 ≤ U h m 0)
    (hstep : ∀ h < H, ∀ m ≤ M, ∀ b ≤ m, ∀ j < H,
      U h (m-b) (j+1) + b*U h (m-b) j ≤ U (h+1) m (j+1))
    (l : List ℕ) (hl : l.length ≤ H) (hm : l.sum ≤ M) (j : ℕ) (hj : j ≤ H) :
    legElementary l j ≤ U l.length l.sum j := by
  induction l generalizing j with
  | nil =>
    cases j with
    | zero => exact h0 0 (by omega) 0 (by omega)
    | succ j => simp [legElementary]
  | cons b l ih =>
    cases j with
    | zero => exact h0 _ hl _ hm
    | succ j =>
      have hlen : l.length < H := by simp only [List.length_cons] at hl; omega
      have hsum : l.sum ≤ M := by simp only [List.sum_cons] at hm; omega
      have h := hstep l.length hlen (b+l.sum) hm b (by omega) j (by omega)
      rw [show b+l.sum-b = l.sum by omega] at h
      exact (add_le_add (ih hlen.le hsum (j+1) hj)
        (Nat.mul_le_mul_left b (ih hlen.le hsum j (by omega)))).trans h

end A1C9.VirtualCharacter
