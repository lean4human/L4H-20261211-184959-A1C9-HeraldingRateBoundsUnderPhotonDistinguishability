import FrozenLargeUpper
import FrozenCompleteLower

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- Append either a previously used representative or this site's own index. -/
def sitePatterns : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => (sitePatterns n).flatMap fun p =>
      (n :: p.eraseDups).map fun j => p ++ [j]

def firstSitePattern (a : List ℕ) : List ℕ := a.map fun j => a.idxOf j

theorem firstSitePattern_length (a : List ℕ) :
    (firstSitePattern a).length = a.length := by simp [firstSitePattern]

theorem firstSitePattern_mem (a : List ℕ) : firstSitePattern a ∈ sitePatterns a.length := by
  induction a using List.reverseRecOn with
  | nil => simp [firstSitePattern, sitePatterns]
  | append_singleton a j ih =>
      have hpre (x : ℕ) (hx : x ∈ a) : (a ++ [j]).idxOf x = a.idxOf x :=
        ((List.prefix_append a [j]).idxOf_eq_of_mem hx).symm
      have hp : firstSitePattern (a ++ [j]) =
          firstSitePattern a ++ [(a ++ [j]).idxOf j] := by
        unfold firstSitePattern
        rw [List.map_append, List.map_cons, List.map_nil]
        congr 1
        exact List.map_congr_left hpre
      rw [hp, List.length_append]
      change _ ∈ sitePatterns (a.length+1)
      rw [sitePatterns]
      apply List.mem_flatMap.mpr
      refine ⟨_, ih, List.mem_map.mpr ⟨(a ++ [j]).idxOf j, ?_, rfl⟩⟩
      by_cases hj : j ∈ a
      · rw [hpre j hj]
        exact List.mem_cons_of_mem _ (List.mem_eraseDups.mpr (List.mem_map_of_mem hj))
      · rw [List.idxOf_append_of_notMem hj]
        simp

def patternWord (p : List ℕ) {n : ℕ} (i : Fin n) : ℕ := p[i.val]?.getD 0

theorem exists_equal_pattern (n : ℕ) (a : Fin n → ℕ) :
    ∃ p ∈ sitePatterns n, ∀ i j, patternWord p i = patternWord p j ↔ a i = a j := by
  let L := List.ofFn a
  let p := firstSitePattern L
  refine ⟨p, ?_, ?_⟩
  · simpa only [L, p, List.length_ofFn] using firstSitePattern_mem L
  · intro i j
    have h (i : Fin n) : patternWord p i = L.idxOf (a i) := by
      unfold patternWord p firstSitePattern L
      simp
    rw [h, h]
    exact List.idxOf_inj (List.mem_ofFn.mpr ⟨i, rfl⟩)

open A1C9

/-- Equality patterns suffice for all compatible permutations and stabilizers. -/
theorem symmetrizedRate_of_same_pattern {I : Type} [Fintype I]
    (T : I → I → I) (a b : I → ℕ) (h : ∀ i j, a i = a j ↔ b i = b j) :
    symmetrizedRate T a = symmetrizedRate T b := by
  classical
  have hk (g : I) : kernel a (translated T g a) = kernel b (translated T g b) := by
    unfold kernel translated
    simp_rw [h]
  have hs : stabilizerSize T a = stabilizerSize T b := by
    unfold stabilizerSize stabilizers translated
    simp_rw [funext_iff, h]
  simp only [symmetrizedRate, orbitSum, hk, hs]

end A1C9.VirtualCharacter
