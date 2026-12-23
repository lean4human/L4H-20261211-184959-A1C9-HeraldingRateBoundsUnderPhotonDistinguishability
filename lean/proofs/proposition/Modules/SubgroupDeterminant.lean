import FrobeniusCoordinates
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

open scoped BigOperators
open Polynomial Matrix

namespace A1C9.VirtualCharacter

noncomputable section

/-- Reciprocal factorial with the convention used in the character determinant. -/
def invFact (a : ℤ) : ℚ := if 0 ≤ a then (a.toNat.factorial : ℚ)⁻¹ else 0

def factorialPrefix (a : ℤ) : ℚ[X] :=
  if 0 ≤ a then ∑ j ∈ Finset.range (a.toNat + 1),
    monomial j ((j.factorial : ℚ)⁻¹) else 0

def factorialTerm (a : ℤ) : ℚ[X] := monomial a.toNat (invFact a)

theorem factorialPrefix_step (a : ℤ) :
    factorialPrefix (a + 1) = factorialTerm (a + 1) + factorialPrefix a := by
  by_cases ha : 0 ≤ a
  · have hb : 0 ≤ a + 1 := by omega
    have hc : (a + 1).toNat = a.toNat + 1 := by omega
    simp only [factorialPrefix, factorialTerm, invFact, ha, hb, ite_true, hc]
    rw [Finset.sum_range_succ]
    exact add_comm _ _
  · by_cases hb : 0 ≤ a + 1
    · have hc : a + 1 = 0 := by omega
      simp [hc, factorialPrefix, factorialTerm, invFact, ha]
    · simp [factorialPrefix, factorialTerm, invFact, ha, hb]

theorem coeff_factorialPrefix (a : ℤ) (j : ℕ) :
    (factorialPrefix a).coeff j = if (j : ℤ) ≤ a then ((j.factorial : ℚ)⁻¹) else 0 := by
  by_cases ha : 0 ≤ a
  · have he : j < a.toNat + 1 ↔ (j : ℤ) ≤ a := by omega
    simp only [factorialPrefix, ha, ite_true, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range, he]
  · have hn : ¬ (j : ℤ) ≤ a := by omega
    simp [factorialPrefix, ha, hn]

/-- Signed coefficient index, including an index below zero after shifting. -/
def signedCoeff (p : ℚ[X]) (a : ℤ) : ℚ :=
  if 0 ≤ a then p.coeff a.toNat else 0

theorem signedCoeff_factorialPrefix (a t : ℤ) (ht : t ≤ a) :
    signedCoeff (factorialPrefix a) t = invFact t := by
  by_cases h : 0 ≤ t
  · simp [signedCoeff, invFact, h, coeff_factorialPrefix, ht]
  · simp [signedCoeff, invFact, h]

theorem signedCoeff_mul_monomial (p : ℚ[X]) (e : ℕ) (c : ℚ) (t : ℤ) :
    signedCoeff (p * monomial e c) (t + e) = signedCoeff p t * c := by
  by_cases ht : 0 ≤ t
  · have hs : 0 ≤ t + (e : ℤ) := by omega
    have he : (t + (e : ℤ)).toNat = t.toNat + e := by omega
    simp only [signedCoeff, ht, hs, ite_true, he, Polynomial.coeff_mul_monomial]
  · by_cases hs : 0 ≤ t + (e : ℤ)
    · have he : (t + (e : ℤ)).toNat < e := by omega
      simp only [signedCoeff, ht, hs, ite_true, ite_false, zero_mul]
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← mul_assoc,
        Polynomial.coeff_mul_X_pow', ite_eq_right (Nat.not_le_of_lt he)]
    · simp [signedCoeff, ht, hs]

private theorem prod_monomial_univ {ι : Type*} [Fintype ι] (e : ι → ℕ) (c : ι → ℚ) :
    (∏ i, monomial (e i) (c i)) = monomial (∑ i, e i) (∏ i, c i) := by
  classical
  have h (s : Finset ι) :
      (∏ i ∈ s, monomial (e i) (c i)) = monomial (∑ i ∈ s, e i) (∏ i ∈ s, c i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.prod_insert ha, Finset.sum_insert ha, ih, Polynomial.monomial_mul_monomial]
  exact h Finset.univ


def hookIndex {d : ℕ} (rows : RowIndex d → ℕ) (i j : RowIndex d) : ℤ :=
  (rows i : ℤ) - (i.val : ℤ) + (j.val : ℤ)

def prefixMatrix {d : ℕ} (rows : RowIndex d → ℕ) : Matrix (RowIndex d) (RowIndex d) ℚ[X] :=
  fun i j => factorialPrefix (hookIndex rows i j)

def telescopedMatrix {d : ℕ} (rows : RowIndex d → ℕ) : Matrix (RowIndex d) (RowIndex d) ℚ[X] :=
  fun i j => Fin.cases (factorialPrefix (hookIndex rows i 0))
    (fun k => factorialTerm (hookIndex rows i k.succ)) j

def shiftedMatrix {d : ℕ} (rows : RowIndex d → ℕ) (m : ℕ) :
    Matrix (RowIndex d) (RowIndex d) ℚ :=
  fun i j => Fin.cases (invFact (hookIndex rows i 0 - (m : ℤ)))
    (fun k => invFact (hookIndex rows i k.succ)) j

theorem prefix_det_eq_telescoped {d : ℕ} (rows : RowIndex d → ℕ) :
    (prefixMatrix rows).det = (telescopedMatrix rows).det := by
  apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun _ => 1)
  · intro i
    rfl
  · intro i j
    have h : hookIndex rows i j.succ = hookIndex rows i j.castSucc + 1 := by
      simp [hookIndex, add_assoc]
    change factorialPrefix (hookIndex rows i j.succ) =
      factorialTerm (hookIndex rows i j.succ) + 1 * factorialPrefix (hookIndex rows i j.castSucc)
    rw [one_mul, h, factorialPrefix_step]

private theorem sum_hookIndex {d : ℕ} (rows : RowIndex d → ℕ) (σ : Equiv.Perm (RowIndex d)) :
    (∑ j, hookIndex rows (σ j) j) = ((∑ i, rows i : ℕ) : ℤ) := by
  simp only [hookIndex, Finset.sum_add_distrib, Finset.sum_sub_distrib, Nat.cast_sum]
  rw [Equiv.sum_comp σ (fun i => (rows i : ℤ)), Equiv.sum_comp σ (fun i => (i.val : ℤ))]
  ring

private theorem coeff_telescoped_term {d : ℕ} (rows : RowIndex d → ℕ) (m : ℕ)
    (hm : m ≤ ∑ i, rows i) (σ : Equiv.Perm (RowIndex d)) :
    (∏ j, telescopedMatrix rows (σ j) j).coeff ((∑ i, rows i) - m) =
      ∏ j, shiftedMatrix rows m (σ j) j := by
  classical
  let e := fun j : Fin d => hookIndex rows (σ j.succ) j.succ
  let first := hookIndex rows (σ 0) 0
  let n := ∑ i, rows i
  have hsum : first + ∑ j, e j = (n : ℤ) := by
    conv_rhs => rw [← sum_hookIndex rows σ]
    rw [Fin.sum_univ_succ] 
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  change (factorialPrefix first * ∏ j : Fin d, factorialTerm (e j)).coeff (n - m) =
    invFact (first - (m : ℤ)) * ∏ j : Fin d, invFact (e j)
  by_cases h : ∀ j, 0 ≤ e j
  · have he : ((∑ j : Fin d, (e j).toNat : ℕ) : ℤ) = ∑ j, e j := by
      push_cast
      exact Finset.sum_congr rfl fun j _ => Int.toNat_of_nonneg (h j)
    have ht : first - (m : ℤ) + ((∑ j : Fin d, (e j).toNat : ℕ) : ℤ) =
        ((n - m : ℕ) : ℤ) := by
      rw [he, Nat.cast_sub hm]
      omega
    rw [show (∏ j : Fin d, factorialTerm (e j)) =
      monomial (∑ j : Fin d, (e j).toNat) (∏ j : Fin d, invFact (e j)) from
        prod_monomial_univ (fun j => (e j).toNat) (fun j => invFact (e j))]
    have hcoeff := signedCoeff_mul_monomial (factorialPrefix first)
      (∑ j : Fin d, (e j).toNat) (∏ j : Fin d, invFact (e j)) (first - (m : ℤ))
    rw [ht, signedCoeff_factorialPrefix _ _ (by omega)] at hcoeff
    simpa [signedCoeff] using hcoeff
  · push Not at h
    obtain ⟨j, hj⟩ := h
    have hz : invFact (e j) = 0 := by simp [invFact, not_le_of_gt hj]
    have h₁ : (∏ i : Fin d, factorialTerm (e i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [factorialTerm, hz])
    have h₂ : (∏ i : Fin d, invFact (e i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hz
    simp [h₁, h₂]

/-- Exact coefficient for the virtual character on subgroup invariants. -/
theorem prefix_det_coeff_eq_shifted_det {d : ℕ} (rows : RowIndex d → ℕ)
    (m : ℕ) (hm : m ≤ ∑ i, rows i) :
    (prefixMatrix rows).det.coeff ((∑ i, rows i) - m) = (shiftedMatrix rows m).det := by
  classical
  rw [prefix_det_eq_telescoped, Matrix.det_apply' (telescopedMatrix rows),
    Matrix.det_apply' (shiftedMatrix rows m)]
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Polynomial.C_eq_intCast]
  rw [Polynomial.coeff_C_mul]
  rw [coeff_telescoped_term rows m hm σ]

end

end A1C9.VirtualCharacter
