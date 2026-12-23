import SubgroupWordOrbit
import CentralScalar
import SubgroupDeterminant
import Mathlib.RingTheory.PowerSeries.Basic

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Orbit–stabilizer on a single content class, in a division-free form. -/
theorem card_contentWord_mul_factorials {k : ℕ} (b : C → ℕ) (hb : ∑ c, b c = k) :
    Fintype.card (ContentWord k b) * (∏ c, (b c).factorial) = k.factorial := by
  classical
  obtain ⟨w, hw⟩ := exists_word_of_content b hb
  let u : ContentWord k b := ⟨w, congrFun hw⟩
  have hu (v : ContentWord k b) : v ∈ MulAction.orbit (Equiv.Perm (Fin k)) u := by
    have hcontent : wordContent v.val = wordContent w := by
      funext c
      rw [hw, v.property c]
    obtain ⟨σ, hσ⟩ := exists_perm_of_wordContent_eq v.val w hcontent
    refine MulAction.mem_orbit_iff.mpr ⟨σ⁻¹, Subtype.ext ?_⟩
    change w ∘ (σ⁻¹ : Equiv.Perm (Fin k)).symm = v.val
    exact hσ
  let E : MulAction.orbit (Equiv.Perm (Fin k)) u ≃ ContentWord k b :=
    { toFun := Subtype.val
      invFun := fun v => ⟨v, hu v⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let S : MulAction.stabilizer (Equiv.Perm (Fin k)) u ≃
      {σ : Equiv.Perm (Fin k) // w ∘ σ = w} :=
    (Equiv.inv _).subtypeEquiv fun σ => by
      change σ • u = u ↔ w ∘ σ.symm = w
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hS : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin k)) u) =
      ∏ c, (b c).factorial := by
    rw [Fintype.card_congr S, DomMulAct.stabilizer_card]
    exact Finset.prod_congr rfl fun c _ => by rw [← wordContent_eq_fiberCard, hw]
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
    (G := Equiv.Perm (Fin k)) u
  simpa only [Fintype.card_congr E, hS, Fintype.card_perm, Fintype.card_fin] using h

theorem card_contentWord_eq_factorial_mul_inv {k : ℕ} (b : C → ℕ)
    (hb : ∑ c, b c = k) :
    (Fintype.card (ContentWord k b) : ℚ) =
      (k.factorial : ℚ) * ∏ c, ((b c).factorial : ℚ)⁻¹ := by
  classical
  have h : (Fintype.card (ContentWord k b) : ℚ) * (∏ c, ((b c).factorial : ℚ)) =
      (k.factorial : ℚ) := by exact_mod_cast card_contentWord_mul_factorials b hb
  have hne : (∏ c, ((b c).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun c _ => by positivity
  have hinv : (∏ c, ((b c).factorial : ℚ)⁻¹) = (∏ c, ((b c).factorial : ℚ))⁻¹ :=
    (map_prod (invMonoidWithZeroHom : ℚ →*₀ ℚ) _ _).symm
  rw [hinv, ← div_eq_mul_inv]
  exact (eq_div_iff hne).mpr h

private theorem residualContentFiber_card {k : ℕ} (a : C → ℕ) (b : C →₀ ℕ) :
    (Finset.univ.filter (fun w : ResidualWord k a =>
      Finsupp.equivFunOnFinite.symm (wordContent w.val) = b)).card =
      if ∀ c, b c ≤ a c then Fintype.card (ContentWord k (fun c => b c)) else 0 := by
  classical
  by_cases hb : ∀ c, b c ≤ a c
  · rw [ite_eq_left hb, ← Fintype.card_subtype]
    apply Fintype.card_congr
    exact
      { toFun := fun w => ⟨w.val.val, fun c =>
          congrArg (fun v : C →₀ ℕ => v c) w.property⟩
        invFun := fun w => ⟨⟨w.val, fun c => (w.property c).le.trans (hb c)⟩,
          Finsupp.ext fun c => w.property c⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · rw [ite_eq_right hb]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    have h := (Finset.mem_filter.mp hw).2
    apply hb
    intro c
    rw [← h]
    exact w.property c

/-- Residual-word count is the degree-k coefficient of the product of the
original reciprocal-factorial prefix polynomials, multiplied by k!. -/
theorem card_residualWord_eq_prefix_coeff (k : ℕ) (a : C → ℕ) :
    (Fintype.card (ResidualWord k a) : ℚ) =
      (k.factorial : ℚ) * (∏ c, factorialPrefix (a c : ℤ)).coeff k := by
  classical
  let b (w : ResidualWord k a) : C →₀ ℕ :=
    Finsupp.equivFunOnFinite.symm (wordContent w.val)
  have hb : Set.MapsTo b ↑(Finset.univ : Finset (ResidualWord k a))
      ↑(Finset.finsuppAntidiag (Finset.univ : Finset C) k) := by
    intro w _
    exact Finset.mem_finsuppAntidiag.mpr ⟨sum_wordContent w.val, Finset.subset_univ _⟩
  have h := Finset.card_eq_sum_card_fiberwise hb
  have hpoly :
      (∏ c, factorialPrefix (a c : ℤ)).coeff k =
        ∑ l ∈ Finset.finsuppAntidiag (Finset.univ : Finset C) k,
          ∏ c, (factorialPrefix (a c : ℤ)).coeff (l c) := by
    rw [← Polynomial.coeff_coe]
    change PowerSeries.coeff k
      (Polynomial.coeToPowerSeries.ringHom (∏ c, factorialPrefix (a c : ℤ))) = _
    rw [map_prod, PowerSeries.coeff_prod]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
  rw [hpoly, Finset.mul_sum]
  change ((Finset.univ : Finset (ResidualWord k a)).card : ℚ) = _
  rw [h, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro l hl
  change ((Finset.univ.filter (fun w : ResidualWord k a =>
    Finsupp.equivFunOnFinite.symm (wordContent w.val) = l)).card : ℚ) = _
  rw [residualContentFiber_card]
  by_cases he : ∀ c, l c ≤ a c
  · rw [ite_eq_left he, card_contentWord_eq_factorial_mul_inv _ (Finset.mem_finsuppAntidiag.mp hl).1]
    congr 1
    exact Finset.prod_congr rfl fun c _ => by
      rw [coeff_factorialPrefix, ite_eq_left (by exact_mod_cast he c)]
  · rw [ite_eq_right he, Nat.cast_zero]
    push Not at he
    obtain ⟨c, hc⟩ := he
    have hzero : (factorialPrefix (a c : ℤ)).coeff (l c) = 0 := by
      rw [coeff_factorialPrefix, ite_eq_right (by exact_mod_cast not_le_of_gt hc)]
    rw [Finset.prod_eq_zero (Finset.mem_univ c) hzero, mul_zero]

end A1C9.VirtualCharacter
