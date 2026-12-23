import PatternChecks

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

open A1C9

theorem kernel_site_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (a b : J → ℕ) :
    kernel (fun i => a (e i)) (fun i => b (e i)) = kernel a b := by
  classical
  unfold kernel
  apply Fintype.sum_equiv e.permCongr
  intro s
  have h : (∀ i, a (e i) = b (e (s i))) ↔ (∀ j, a j = b ((e.permCongr s) j)) := by
    constructor
    · intro h j
      simpa only [Equiv.permCongr_apply, Equiv.apply_symm_apply] using h (e.symm j)
    · intro h i
      simpa only [Equiv.permCongr_apply, Equiv.symm_apply_apply] using h (e i)
  by_cases hs : ∀ i, a (e i) = b (e (s i))
  · rw [ite_eq_left hs, ite_eq_left (h.mp hs), permutationWeight_siteEquiv]
  · rw [ite_eq_right hs, ite_eq_right (mt h.mpr hs)]

theorem rate_site_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J)
    (T : I → I → I) (U : J → J → J) (h : ∀ g i, e (T g i) = U (e g) (e i)) (a : J → ℕ) :
    symmetrizedRate T (fun i => a (e i)) = symmetrizedRate U a := by
  classical
  unfold symmetrizedRate
  have hk (g : I) : kernel (fun i => a (e i)) (translated T g (fun i => a (e i))) =
      kernel a (translated U (e g) a) := by
    have he : translated T g (fun i => a (e i)) =
        fun i => translated U (e g) a (e i) := by
      funext i
      change a (e (T g i)) = a (U (e g) (e i))
      rw [h]
    rw [he]
    exact kernel_site_reindex e a (translated U (e g) a)
  have hsum : orbitSum T (fun i => a (e i)) = orbitSum U a := by
    unfold orbitSum
    exact Fintype.sum_equiv e _ _ hk
  have hf (g : I) : (translated T g (fun i => a (e i)) = fun i => a (e i)) ↔
      translated U (e g) a = a := by
    simp only [funext_iff, translated, h]
    exact ⟨fun ht j => by simpa using ht (e.symm j), fun ht i => ht (e i)⟩
  have hstab : stabilizerSize T (fun i => a (e i)) = stabilizerSize U a := by
    unfold stabilizerSize stabilizers
    let P (g : I) := translated T g (fun i => a (e i)) = fun i => a (e i)
    let Q (g : J) := translated U g a = a
    have E : ↥((Finset.univ : Finset I).filter P) ≃ ↥((Finset.univ : Finset J).filter Q) :=
      e.subtypeEquiv (fun g => by simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, Q, hf])
    simpa only [Fintype.card_coe] using Fintype.card_congr E
  rw [hsum, hstab]

/-- The small binary vector group on integer-indexed sites. -/
abbrev bitGroup (d : ℕ) : AddCommGroup (Fin (2^d)) :=
  Equiv.addCommGroup (finFunctionFinEquiv (m := 2) (n := d)).symm

def bitTranslate (d : ℕ) (g i : Fin (2^d)) : Fin (2^d) :=
  finFunctionFinEquiv ((finFunctionFinEquiv.symm i : Fin d → Fin 2) + finFunctionFinEquiv.symm g)

theorem rate_bit_reindex (d : ℕ) (a : (Fin d → Fin 2) → ℕ) :
    symmetrizedRate addTranslate a =
      symmetrizedRate (bitTranslate d) (fun i => a (finFunctionFinEquiv.symm i)) := by
  let e : Fin (2^d) ≃ (Fin d → Fin 2) := finFunctionFinEquiv.symm
  exact (rate_site_reindex e (bitTranslate d) addTranslate
    (fun g i => finFunctionFinEquiv.symm_apply_apply _) a).symm

end A1C9.VirtualCharacter
