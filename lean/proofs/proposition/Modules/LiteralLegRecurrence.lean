import SmallCachedSound

namespace A1C9.VirtualCharacter

/-- An entry is an upper bound only after the local induction conditions have
been proved. The checker can validate any nonnegative literal table. -/
def literalLegEntry (T : Array (Array (Array ℕ))) (h m j : ℕ) : ℕ :=
  ((T[h]!)[m]!)[j]!

def literalLegZeroCheck (T : Array (Array (Array ℕ))) (H M : ℕ) : Bool :=
  (List.range (H+1)).all fun h =>
    (List.range (M+1)).all fun m => decide (1 ≤ literalLegEntry T h m 0)

def literalLegStepRow (T : Array (Array (Array ℕ))) (h m H : ℕ) : Bool :=
  (List.range (m+1)).all fun b =>
    (List.range H).all fun j =>
      decide (literalLegEntry T h (m-b) (j+1) + b*literalLegEntry T h (m-b) j ≤
        literalLegEntry T (h+1) m (j+1))

def literalLegStepBlock (T : Array (Array (Array ℕ))) (h H lo len : ℕ) : Bool :=
  (List.range len).all fun k => literalLegStepRow T h (lo+k) H

theorem literalLegZeroCheck_sound (T : Array (Array (Array ℕ))) {H M : ℕ}
    (hc : literalLegZeroCheck T H M = true) {h m : ℕ} (hh : h ≤ H) (hm : m ≤ M) :
    1 ≤ literalLegEntry T h m 0 := by
  unfold literalLegZeroCheck at hc
  have hd := List.all_eq_true.mp hc h (List.mem_range.mpr (by omega))
  have he := List.all_eq_true.mp hd m (List.mem_range.mpr (by omega))
  exact of_decide_eq_true he

theorem literalLegStepRow_sound (T : Array (Array (Array ℕ))) {h m H : ℕ}
    (hc : literalLegStepRow T h m H = true) {b j : ℕ} (hb : b ≤ m) (hj : j < H) :
    literalLegEntry T h (m-b) (j+1) + b*literalLegEntry T h (m-b) j ≤
      literalLegEntry T (h+1) m (j+1) := by
  unfold literalLegStepRow at hc
  have hd := List.all_eq_true.mp hc b (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp hd j (List.mem_range.mpr hj))

theorem literalLegStepBlock_sound (T : Array (Array (Array ℕ))) {h H lo len m : ℕ}
    (hc : literalLegStepBlock T h H lo len = true) (hlo : lo ≤ m) (hhi : m < lo+len) :
    literalLegStepRow T h m H = true := by
  unfold literalLegStepBlock at hc
  have hd := List.all_eq_true.mp hc (m-lo) (List.mem_range.mpr (by omega))
  rwa [show lo+(m-lo) = m by omega] at hd

theorem legElementary_le_of_literalLegChecks
    (T : Array (Array (Array ℕ))) {H M : ℕ}
    (hzeros : literalLegZeroCheck T H M = true)
    (hrows : ∀ h < H, ∀ m ≤ M, literalLegStepRow T h m H = true)
    (legs : List ℕ) (hl : legs.length ≤ H) (hm : legs.sum ≤ M)
    {j : ℕ} (hj : j ≤ H) :
    legElementary legs j ≤ literalLegEntry T legs.length legs.sum j :=
  legElementary_le_of_table (literalLegEntry T)
    (fun _ hh _ hm' => literalLegZeroCheck_sound T hzeros hh hm')
    (fun h hh m hm' _ hb _ hj' => literalLegStepRow_sound T (hrows h hh m hm') hb hj')
    legs hl hm j hj

end A1C9.VirtualCharacter
