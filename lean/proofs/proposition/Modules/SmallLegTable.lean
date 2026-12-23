import SmallCertificateCore

namespace A1C9.VirtualCharacter

/-- A polynomial-size table with a proved recurrence, replacing a traversal of
every admissible leg list. -/
def legTableNext (M H : ℕ) (prev : Array (Array ℕ)) : Array (Array ℕ) :=
  Array.ofFn (fun m : Fin (M+1) =>
    Array.ofFn (fun j : Fin (H+1) =>
      if j.val = 0 then 1 else
        ((List.range (m.val+1)).map fun b => (prev[m.val-b]!)[j.val]! +
          b*(prev[m.val-b]!)[j.val-1]!).foldl max 0))

def legTable (M H : ℕ) : ℕ → Array (Array ℕ)
  | 0 => Array.ofFn (fun _ : Fin (M+1) =>
      Array.ofFn (fun j : Fin (H+1) => if j.val = 0 then 1 else 0))
  | h+1 => legTableNext M H (legTable M H h)

def legTableUpper (M H h m j : ℕ) : ℕ := ((legTable M H h)[m]!)[j]!

private theorem array_get_ofFn {α : Type*} [Inhabited α] {d : ℕ} {f : Fin d → α}
    {i : ℕ} (hi : i < d) :
    (Array.ofFn f)[i]! = f ⟨i,hi⟩ := by
  rw [getElem!_pos]
  · exact Array.getElem_ofFn _
  · simpa using hi

private theorem le_foldl_max (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons b l ih => exact (le_max_left a b).trans (ih _)

private theorem le_foldl_max_of_mem {x : ℕ} {l : List ℕ} (hx : x ∈ l) (a : ℕ) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hx
  | cons b l ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | he
    · exact (le_max_right a x).trans (le_foldl_max l _)
    · exact ih he _

theorem legTableUpper_zero (M H h m : ℕ) (hm : m ≤ M) :
    legTableUpper M H h m 0 = 1 := by
  cases h <;>
    simp [legTableUpper, legTable, legTableNext, array_get_ofFn (Nat.lt_succ_of_le hm)]

theorem legTableUpper_step (M H h m b j : ℕ) (hm : m ≤ M) (hb : b ≤ m) (hj : j < H) :
    legTableUpper M H h (m-b) (j+1) + b*legTableUpper M H h (m-b) j ≤
      legTableUpper M H (h+1) m (j+1) := by
  rw [show legTableUpper M H (h+1) m (j+1) =
      ((List.range (m+1)).map fun k => legTableUpper M H h (m-k) (j+1) +
          k*legTableUpper M H h (m-k) j).foldl max 0 by
    unfold legTableUpper
    rw [legTable, legTableNext, array_get_ofFn (Nat.lt_succ_of_le hm),
      array_get_ofFn (by omega : j+1 < H+1)]
    simp]
  apply le_foldl_max_of_mem _ 0
  exact List.mem_map.mpr ⟨b,List.mem_range.mpr (by omega),rfl⟩

theorem legElementary_le_legTableUpper (M H : ℕ) (l : List ℕ)
    (hl : l.length ≤ H) (hm : l.sum ≤ M) (j : ℕ) (hj : j ≤ H) :
    legElementary l j ≤ legTableUpper M H l.length l.sum j :=
  legElementary_le_of_table (legTableUpper M H)
    (fun _ _ m h => (legTableUpper_zero M H _ m h).ge)
    (fun h _ m hm' b hb j hj' => legTableUpper_step M H h m b j hm' hb hj')
    l hl hm j hj

end A1C9.VirtualCharacter
