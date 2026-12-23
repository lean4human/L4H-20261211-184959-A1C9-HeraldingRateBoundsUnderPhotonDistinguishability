import A1C9CentralTrace
import A1C9WeightExpansion

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {I : Type} [Fintype I] [DecidableEq I]
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

noncomputable def supportTrace (ρ : Representation ℂ (Equiv.Perm I) V) (s : Finset I) : ℂ :=
  ∑ σ : supportedPermutations s, ρ.character σ.val

noncomputable def subgroupTraceSum (ρ : Representation ℂ (Equiv.Perm I) V) : ℂ :=
  ∑ s ∈ (Finset.univ : Finset I).powerset,
    (subgroupCoefficient (Fintype.card I) s.card : ℂ) * supportTrace ρ s

omit [FiniteDimensional ℂ V] in
/-- Exact arithmetic once equal-size subgroup traces are identified. -/
theorem subgroupTraceSum_eq_sizeSum
    (ρ : Representation ℂ (Equiv.Perm I) V) (t : ℕ → ℂ)
    (h : ∀ s : Finset I, supportTrace ρ s = t s.card) :
    subgroupTraceSum ρ =
      ∑ m ∈ Finset.range (Fintype.card I + 1),
        (Nat.choose (Fintype.card I) m : ℂ) *
          (subgroupCoefficient (Fintype.card I) m : ℂ) * t m := by
  classical
  unfold subgroupTraceSum
  simp_rw [h]
  have hm : ∀ s ∈ (Finset.univ : Finset I).powerset,
      s.card ∈ Finset.range (Fintype.card I + 1) :=
    fun s _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ s))
  rw [← Finset.sum_fiberwise_of_maps_to' hm
    (fun m => (subgroupCoefficient (Fintype.card I) m : ℂ) * t m)]
  apply Finset.sum_congr rfl
  intro m _
  have he : ((Finset.univ : Finset I).powerset.filter fun s => s.card = m) =
      (Finset.univ : Finset I).powersetCard m := by
    ext s
    simp [Finset.mem_powersetCard]
  rw [he, Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, Finset.card_univ]
  ring

/-- Trace expansion on arbitrary functions, so signed virtual traces need no
irreducible decomposition at this stage. -/
theorem weightedTrace_eq_supportTrace (f : Equiv.Perm I → ℂ) :
    (∑ σ : Equiv.Perm I, (A1C9.permutationWeight σ : ℂ) * f σ) =
      ∑ s ∈ (Finset.univ : Finset I).powerset,
        (subgroupCoefficient (Fintype.card I) s.card : ℂ) *
          ∑ σ : supportedPermutations s, f σ.val := by
  classical
  simp_rw [permutationWeight_eq_supported_sum, Rat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  simp only [apply_ite (fun x : ℚ => (x : ℂ)), Rat.cast_zero, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  let g (σ : Equiv.Perm I) :=
    (subgroupCoefficient (Fintype.card I) s.card : ℂ) * f σ
  have he : (∑ σ ∈ Finset.univ.filter (fun σ => σ ∈ supportedPermutations s), g σ) =
      ∑ σ : supportedPermutations s, g σ.val :=
    Finset.sum_subtype _ (fun σ => Finset.mem_filter_univ σ) g
  rw [Finset.mul_sum]
  exact he

theorem frozenCentral_trace_eq_subgroupTraceSum
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Equiv.Perm I) V) :
    LinearMap.trace ℂ V (frozenCentral ρ) = subgroupTraceSum ρ := by
  rw [frozenCentral_trace]
  exact weightedTrace_eq_supportTrace ρ.character


end A1C9.VirtualCharacter
