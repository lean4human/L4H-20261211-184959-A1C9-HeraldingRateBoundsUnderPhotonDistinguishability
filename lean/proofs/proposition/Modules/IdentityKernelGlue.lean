import IdentityKernelNormalize
import FrozenUniformUpper

open scoped BigOperators Polynomial Classical
open Polynomial

namespace A1C9.VirtualCharacter

private theorem normalize_product_term {L : Type} [Fintype L] [DecidableEq L]
    (m : L → ℕ) (l : L) (hm : 0 < m l) (n : ℕ) (ht : ∑ i, m i = n)
    (q z v : ℚ) (hv : v = 1-q) (hqz : q = v*z) :
    q * (m l : ℚ) * factorialMoment q 1 (m l-1) *
        (∏ i ∈ (Finset.univ : Finset L).erase l, factorialMoment q 0 (m i)) =
      q * v^(n-1) *
        (((m l : ℚ) * (identityFactor (m l)).eval z -
            (1+z)*(identityFactor (m l)).derivative.eval z) *
          (∏ i ∈ (Finset.univ : Finset L).erase l, (identityFactor (m i)).eval z)) := by
  have he : (m l : ℚ)*factorialMoment q 1 (m l-1) =
      v^(m l-1) * ((m l : ℚ)*(identityFactor (m l)).eval z -
         (1+z)*(identityFactor (m l)).derivative.eval z) := by
    have h := normalize_derivative_block q z v hv hqz (m l-1)
    rw [← Nat.cast_succ, show (m l-1).succ = m l by omega, Nat.sub_add_cancel hm] at h
    exact h
  rw [mul_assoc q (m l : ℚ), he]
  simp_rw [normalize_base q z v hv hqz]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum := Finset.sum_erase_add Finset.univ m (Finset.mem_univ l)
  rw [ht] at hsum
  have he' : m l-1 + ∑ i ∈ (Finset.univ : Finset L).erase l, m i = n-1 := by omega
  rw [← he', pow_add]
  ring

private theorem normalize_product_sum {L : Type} [Fintype L] [DecidableEq L]
    (m : L → ℕ) (q z v : ℚ) (n : ℕ) (ht : ∑ i, m i = n)
    (hpos : ∀ i, 0 < m i) (hv : v = 1-q) (hqz : q = v*z)
    (hq : q*(n : ℚ) = 1) (hq' : q*(1+z) = z) :
    let P := ∏ i, identityFactor (m i)
    (∑ l, q * (m l : ℚ) * factorialMoment q 1 (m l-1) *
      (∏ i ∈ (Finset.univ : Finset L).erase l, factorialMoment q 0 (m i))) =
        v^(n-1) * (P.eval z - z*P.derivative.eval z) := by
  dsimp only
  simp_rw [normalize_product_term m _ (hpos _) n ht q z v hv hqz]
  rw [← Finset.mul_sum]
  have hp (l : L) : (identityFactor (m l)).eval z *
      (∏ i ∈ (Finset.univ : Finset L).erase l, (identityFactor (m i)).eval z) =
        ∏ i, (identityFactor (m i)).eval z :=
    Finset.mul_prod_erase _ (fun i => (identityFactor (m i)).eval z) (Finset.mem_univ l)
  simp_rw [sub_mul, mul_assoc (↑(m _) : ℚ), hp]
  simp_rw [mul_assoc (1+z)]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Nat.cast_sum, ht]
  simp only [derivative_prod_finset, eval_finsetSum, eval_mul, eval_prod]
  rw [show q * v^(n-1) * ((n : ℚ) * (∏ i, (identityFactor (m i)).eval z) -
      (1+z)*∑ l, (identityFactor (m l)).derivative.eval z *
        ∏ w ∈ (Finset.univ : Finset L).erase l, (identityFactor (m w)).eval z) =
      v^(n-1) * ((q*(n : ℚ)) * (∏ i, (identityFactor (m i)).eval z) -
        (q*(1+z))*∑ l, (identityFactor (m l)).derivative.eval z *
        ∏ w ∈ (Finset.univ : Finset L).erase l, (identityFactor (m w)).eval z) by ring]
  rw [hq, hq', one_mul]
  congr 3
  apply Finset.sum_congr rfl
  intro l _
  exact mul_comm _ _

open A1C9

variable {I : Type} [Fintype I] [AddCommGroup I]

omit [AddCommGroup I] in
private theorem multiplicity_pos (a : I → ℕ) (l : ↥(usedLabels a)) :
    0 < labelMultiplicity a l := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp l.property
  unfold labelMultiplicity labelSites
  apply Finset.card_pos.mpr
  refine ⟨i, ?_⟩
  rw [@Finset.mem_filter I (fun t => usedWord a t = l) (fun _ => Classical.propDecidable _)]
  exact ⟨Finset.mem_univ _, Subtype.ext hi⟩

theorem frozen_identity_kernel_eq_normalized (a : I → ℕ) (hn : 9 ≤ Fintype.card I) :
    let n := Fintype.card I
    let z : ℚ := 1 / ((n : ℚ)-1)
    let P := ∏ l, identityFactor (labelMultiplicity a l)
    kernel a a = upperIdentityValue n * (P.eval z - z*P.derivative.eval z) := by
  classical
  dsimp only
  let n := Fintype.card I
  let q : ℚ := 1 / n
  let z : ℚ := 1 / ((n : ℚ)-1)
  let v := 1-q
  have hnq : (9 : ℚ) ≤ n := by exact_mod_cast hn
  have h0 : (n : ℚ) ≠ 0 := by linarith
  have h1 : (n : ℚ)-1 ≠ 0 := by linarith
  have hqz : q = v*z := by dsimp [q,v,z]; field_simp
  have hq : q*(n : ℚ) = 1 := by dsimp [q]; field_simp
  have hq' : q*(1+z) = z := by dsimp [q,z]; field_simp; ring
  rw [frozen_identity_kernel_eq_moments]
  exact normalize_product_sum (labelMultiplicity a) q z v n
    (labelMultiplicity_sum a) (multiplicity_pos a) rfl hqz hq hq'

end A1C9.VirtualCharacter
