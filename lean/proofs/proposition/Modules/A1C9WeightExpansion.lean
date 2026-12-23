import FrozenKernel
import Mathlib.GroupTheory.Perm.Support

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The coefficient counts each complement once for every removed position. -/
def subgroupCoefficient (n m : ℕ) : ℚ :=
  (-1 : ℚ) ^ (m - 1) * (m : ℚ) / (n : ℚ)^m

theorem coefficient_as_erasure_count (n m : ℕ) (hm : m ≠ 0) :
    subgroupCoefficient n m =
      (m : ℚ) * A1C9.inverseSize (Fin n) * (-A1C9.inverseSize (Fin n))^(m-1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  unfold subgroupCoefficient A1C9.inverseSize
  simp only [Fintype.card_fin, Nat.succ_sub_one, pow_succ]
  rw [show -(1 / (n : ℚ)) = (-1 : ℚ) * (1 / (n : ℚ)) by ring, mul_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, one_mul]
  ring

/-- Permutations supported in the specified finite set. -/
def supportedPermutations (s : Finset I) : Subgroup (Equiv.Perm I) where
  carrier := {σ | ∀ i, i ∉ s → σ i = i}
  one_mem' := by intro i _; rfl
  mul_mem' := by
    intro a b ha hb i hi
    change a (b i) = i
    rw [hb i hi, ha i hi]
  inv_mem' := by
    intro a ha i hi
    apply a.injective
    simpa using (ha i hi).symm

private theorem prod_fixedIndicators (σ : Equiv.Perm I) (t : Finset I) :
    (∏ i ∈ t, (if i = σ i then (1 : ℚ) else 0)) =
      if ∀ i ∈ t, σ i = i then 1 else 0 := by
  classical
  by_cases h : ∀ i ∈ t, σ i = i
  · rw [ite_eq_left h]
    calc
      _ = ∏ _ ∈ t, (1 : ℚ) := Finset.prod_congr rfl fun i hi => by simp [h i hi]
      _ = 1 := Finset.prod_const_one
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    exact Finset.prod_eq_zero hi (ite_eq_right (Ne.symm hne))

private theorem sum_eraseProducts_at (σ : Equiv.Perm I) (e : I) :
    (∏ i ∈ (Finset.univ : Finset I).erase e,
      ((if i = σ i then (1 : ℚ) else 0) - A1C9.inverseSize I)) =
      ∑ s ∈ ((Finset.univ : Finset I).powerset.filter fun s => e ∈ s),
        if σ ∈ supportedPermutations s then (-A1C9.inverseSize I)^(s.card - 1)
        else 0 := by
  classical
  calc
    _ = ∏ i ∈ (Finset.univ : Finset I).erase e,
          (-A1C9.inverseSize I + if i = σ i then (1 : ℚ) else 0) :=
      Finset.prod_congr rfl fun _ _ => by ring
    _ = _ := by
      rw [Finset.prod_add]
      refine Finset.sum_bij' (fun t _ => insert e t) (fun s _ => s.erase e) ?_ ?_ ?_ ?_ ?_
      · intro t _
        simp
      · intro s _
        apply Finset.mem_powerset.mpr
        intro i hi
        exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hi, Finset.mem_univ _⟩
      · intro t ht
        exact Finset.erase_insert (Finset.notMem_of_mem_powerset_of_notMem ht (by simp))
      · intro s hs
        exact Finset.insert_erase ((Finset.mem_filter.mp hs).2)
      · intro t ht
        have hne : e ∉ t :=
          Finset.notMem_of_mem_powerset_of_notMem ht (by simp)
        have hcomplement : ((Finset.univ : Finset I).erase e) \ t =
            Finset.univ \ insert e t := by
          ext i
          simp
        have hcard : (insert e t).card - 1 = t.card := by
          simp [Finset.card_insert_of_notMem hne]
        rw [Finset.prod_const, hcomplement, prod_fixedIndicators, hcard]
        have hfix : (∀ i ∈ (Finset.univ : Finset I) \ insert e t, σ i = i) ↔
            σ ∈ supportedPermutations (insert e t) := by
          change _ ↔ (∀ i, i ∉ insert e t → σ i = i)
          simp
        by_cases h : σ ∈ supportedPermutations (insert e t)
        · rw [ite_eq_left h, ite_eq_left (hfix.mpr h), mul_one]
        · rw [ite_eq_right h, ite_eq_right (fun hh => h (hfix.mp hh)), mul_zero]

omit [DecidableEq I] in
private theorem erase_count_coefficient (s : Finset I) :
    A1C9.inverseSize I * ((s.card : ℚ) *
      (-A1C9.inverseSize I)^(s.card - 1)) =
      subgroupCoefficient (Fintype.card I) s.card := by
  by_cases h : s.card = 0
  · simp [h, subgroupCoefficient]
  · have hi : A1C9.inverseSize (Fin (Fintype.card I)) = A1C9.inverseSize I := by
      simp [A1C9.inverseSize]
    rw [coefficient_as_erasure_count _ _ h, hi]
    ring

/-- Exact expansion of the unchanged permutation weight in supported subgroups. -/
theorem permutationWeight_eq_supported_sum (σ : Equiv.Perm I) :
    A1C9.permutationWeight σ = ∑ s ∈ (Finset.univ : Finset I).powerset,
      if σ ∈ supportedPermutations s then subgroupCoefficient (Fintype.card I) s.card
      else 0 := by
  classical
  unfold A1C9.permutationWeight
  simp_rw [sum_eraseProducts_at, Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : σ ∈ supportedPermutations s
  · simp only [h, ite_true, ← Finset.sum_filter]
    rw [show (Finset.univ.filter fun e => e ∈ s) = s by ext e; simp]
    rw [Finset.sum_const, nsmul_eq_mul, erase_count_coefficient]
  · simp [h]

end A1C9.VirtualCharacter
