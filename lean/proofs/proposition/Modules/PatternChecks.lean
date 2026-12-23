import CompactRate

namespace A1C9.VirtualCharacter

/-- Every member of a finite list passes this closed rational comparison. -/
def patternBatch (n : ℕ) (T : Fin n → Fin n → Fin n) (D : ℚ)
    (ps : List (List ℕ)) : Bool :=
  ps.all fun p =>
    let a := patternWord p
    decide (compactOrbitSum a T ≤ (compactStabilizer a T : ℚ)*D)

theorem rate_le_of_batch {n : ℕ} [AddCommGroup (Fin n)] (D : ℚ)
    (h : patternBatch n A1C9.addTranslate D (sitePatterns n) = true) (a : Fin n → ℕ) :
    A1C9.symmetrizedRate A1C9.addTranslate a ≤ D := by
  obtain ⟨p, hp, he⟩ := exists_equal_pattern n a
  rw [← symmetrizedRate_of_same_pattern A1C9.addTranslate (patternWord p) a he]
  have H := List.all_eq_true.mp h p hp
  have H' : compactOrbitSum (patternWord p) A1C9.addTranslate ≤
      (compactStabilizer (patternWord p) A1C9.addTranslate : ℚ)*D := of_decide_eq_true H
  rw [compactOrbitSum_eq, compactStabilizer_eq] at H'
  unfold A1C9.symmetrizedRate
  have hpos : 0 < (A1C9.stabilizerSize A1C9.addTranslate (patternWord p : Fin n → ℕ) : ℚ) := by
    exact_mod_cast A1C9.stabilizerSize_pos (patternWord p : Fin n → ℕ)
  exact (div_le_iff₀ hpos).2 (by simpa only [mul_comm] using H')

def batches : ℕ → List α → List (List α)
  | 0, xs => [xs]
  | k+1, xs => if xs.isEmpty then [] else xs.take (k+1) :: batches (k+1) (xs.drop (k+1))
  termination_by _k xs => xs.length
  decreasing_by
    simp_wf
    have hlen : 0 < xs.length := by cases xs <;> simp_all
    simp
    omega

theorem batches_flatten (k : ℕ) (xs : List α) : (batches k xs).flatten = xs := by
  induction k, xs using batches.induct with
  | case1 xs => simp [batches]
  | case2 k xs h => simp [batches, List.isEmpty_iff.mp h]
  | case3 k xs h ih =>
    rw [batches, ite_eq_right h, List.flatten_cons, ih, List.take_append_drop]

theorem patternBatch_append (n : ℕ) (T : Fin n → Fin n → Fin n) (D : ℚ)
    (a b : List (List ℕ)) :
    patternBatch n T D (a++b) = (patternBatch n T D a && patternBatch n T D b) :=
  List.all_append

theorem patternBatch_of_parts (n : ℕ) (T : Fin n → Fin n → Fin n) (D : ℚ)
    (parts : List (List (List ℕ))) (h : ∀ p ∈ parts, patternBatch n T D p = true) :
    patternBatch n T D parts.flatten = true := by
  induction parts with
  | nil => rfl
  | cons a as ih =>
    rw [List.flatten_cons, patternBatch_append, h a (List.mem_cons_self), Bool.true_and]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

end A1C9.VirtualCharacter
