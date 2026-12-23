import LiteralArmPrefix

namespace A1C9.VirtualCharacter

/-- Exact sum bounds for a strictly decreasing tail in [minimum,cap).
The lower bound uses the minimum staircase and the upper bound the cap
staircase. Either failed bound proves the tail is empty. -/
def strictTailFeasible (minimum len cap total : ℕ) : Bool :=
  decide (len*minimum+len*(len-1)/2 ≤ total ∧
    total+len*(len+1)/2 ≤ len*cap)

/-- Generate the same qualifying lists, using the arithmetic bound at each level. -/
def prunedStrictCoordinateLists (minimum : ℕ) : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, total => if total = 0 then [[]] else []
  | k+1, cap, total =>
      if strictTailFeasible minimum (k+1) cap total then
        ((List.range (min cap (total+1))).filter fun x => decide (minimum ≤ x)).flatMap
          fun x => (prunedStrictCoordinateLists minimum k x (total-x)).map (List.cons x)
      else []

private theorem coordinateStairs_succ (k : ℕ) :
    (k+1)*k/2 = k*(k-1)/2+k := by
  have he : (k+1)*k = k*(k-1)+2*k := by
    cases k with
    | zero => decide
    | succ k => simp only [Nat.add_sub_cancel]; ring
  rw [he, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]

theorem strictTail_bounds {l : List ℕ} {minimum cap : ℕ}
    (hdesc : l.Pairwise (· > ·)) (hlo : ∀ x ∈ l, minimum ≤ x)
    (hhi : ∀ x ∈ l, x < cap) :
    l.length*minimum+l.length*(l.length-1)/2 ≤ l.sum ∧
      l.sum+l.length*(l.length+1)/2 ≤ l.length*cap := by
  induction l generalizing cap with
  | nil => simp
  | cons x l ih =>
    obtain ⟨hlt,hpair⟩ := List.pairwise_cons.mp hdesc
    have hlo' (y : ℕ) (hy : y ∈ l) := hlo y (List.mem_cons_of_mem _ hy)
    obtain ⟨hmin,hmax⟩ := ih hpair hlo' hlt
    have hx : x < cap := hhi x (List.mem_cons_self ..)
    have hx0 : minimum ≤ x := hlo x (List.mem_cons_self ..)
    let k := l.length
    have hk : k*minimum+k*(k-1)/2 ≤ l.sum := hmin
    have hj : l.sum+k*(k+1)/2 ≤ k*x := hmax
    have hxk : minimum+k ≤ x := by
      have hl (z : List ℕ) (hp : z.Pairwise (· > ·)) (hb : ∀ y ∈ z, minimum ≤ y) :
          ∀ cap : ℕ, (∀ y ∈ z, y < cap) → minimum+z.length ≤ cap ∨ z = [] := by
        induction z with
        | nil => intro _ _; exact Or.inr rfl
        | cons z zs ih' =>
          intro cap hc
          obtain ⟨hz, hp'⟩ := List.pairwise_cons.mp hp
          have hb' : ∀ y ∈ zs, minimum ≤ y := fun y hy => hb y (List.mem_cons_of_mem _ hy)
          have hzc : z < cap := hc z (List.mem_cons_self ..)
          rcases ih' hp' hb' z hz with hgood | hempty
          · exact Or.inl (by simp only [List.length_cons]; omega)
          · subst zs
            have hzm := hb z (List.mem_cons_self ..)
            exact Or.inl (by simp; omega)
      rcases hl l hpair hlo' x hlt with h | h
      · exact h
      · simp [k,h,hx0]
    constructor
    · change (k+1)*minimum+(k+1)*(k+1-1)/2 ≤ x+l.sum
      rw [Nat.add_sub_cancel, coordinateStairs_succ, add_mul]
      omega
    · change x+l.sum+(k+1)*(k+1+1)/2 ≤ (k+1)*cap
      have hst : (k+1)*(k+1+1)/2 = k*(k+1)/2 + (k+1) := by
        rw [mul_comm (k+1), coordinateStairs_succ (k+1), Nat.add_sub_cancel, mul_comm k]
      rw [hst]
      have hmult := Nat.mul_le_mul_left (k+1) (show x+1 ≤ cap by omega)
      rw [mul_add, add_mul, mul_one, one_mul] at hmult
      omega

theorem mem_prunedStrictCoordinateLists {minimum cap : ℕ} {l : List ℕ}
    (hdesc : l.Pairwise (· > ·)) (hlo : ∀ x ∈ l, minimum ≤ x)
    (hhi : ∀ x ∈ l, x < cap) :
    l ∈ prunedStrictCoordinateLists minimum l.length cap l.sum := by
  induction l generalizing cap with
  | nil => simp [prunedStrictCoordinateLists]
  | cons x l ih =>
    have hb := strictTail_bounds hdesc hlo hhi
    have hf : strictTailFeasible minimum (l.length+1) cap (x::l).sum = true := by
      exact decide_eq_true (by simpa only [List.length_cons] using hb)
    obtain ⟨hlt,hpair⟩ := List.pairwise_cons.mp hdesc
    have hx := hhi x (List.mem_cons_self ..)
    have hmin := hlo x (List.mem_cons_self ..)
    have htail := ih hpair (fun y hy => hlo y (List.mem_cons_of_mem _ hy)) hlt
    simp only [List.length_cons, prunedStrictCoordinateLists, ite_eq_left hf]
    apply List.mem_flatMap.mpr
    refine ⟨x, ?_, ?_⟩
    · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨lt_min hx (by simp), hmin⟩
    · apply List.mem_map.mpr
      exact ⟨l, by simpa only [List.sum_cons, Nat.add_sub_cancel_left] using htail, rfl⟩

end A1C9.VirtualCharacter
