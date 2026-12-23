import TwoDiagonalReduction
import LowDiagonalCentral

open scoped BigOperators

namespace A1C9.VirtualCharacter

theorem ordinateMean_cap_of_hooks {n m : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (h : ∀ j ∈ diagonalRows (partitionRows p),
      rowArm (partitionRows p) j + m ≤ n ∧ rowLeg (partitionRows p) j + m ≤ n) :
    ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-(m:ℝ)/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hg (r : ℕ) (hr : r+m ≤ n) : (r:ℝ)/n ≤ 1-(m:ℝ)/(n:ℝ) := by
    apply (div_le_iff₀ hn').mpr
    rw [show (1-(m:ℝ)/(n:ℝ))*(n:ℝ) = n-m by field_simp]
    have hr' : (r:ℝ)+m ≤ n := by exact_mod_cast hr
    linarith
  intro i hi
  cases i with
  | inl j =>
    exact hg _ (h j (Finset.inl_mem_disjSum.mp hi)).2
  | inr j =>
    exact hg _ (h j (Finset.inr_mem_disjSum.mp hi)).1

theorem ordinateMean_cap_two {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hd : (diagonalRows (partitionRows p)).card = 2) :
    ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-2/(n:ℝ) := by
  classical
  apply ordinateMean_cap_of_hooks (m := 2) hn p
  let s := diagonalRows (partitionRows p)
  let a := fun i : Fin s.card => rowArm (partitionRows p) (partitionDiagonalIndex p i)
  let l := fun i : Fin s.card => rowLeg (partitionRows p) (partitionDiagonalIndex p i)
  have Ha : StrictAnti a := fun i j hij =>
    partition_arm_strictAntiOn p (partitionDiagonalIndex p i).property
      (partitionDiagonalIndex p j).property ((partitionDiagonalIndex p).strictMono hij)
  have Hl : StrictAnti l := fun i j hij =>
    partition_leg_strictAntiOn p (partitionDiagonalIndex p i).property
      (partitionDiagonalIndex p j).property ((partitionDiagonalIndex p).strictMono hij)
  have Hpos (i : Fin s.card) : 1 ≤ a i :=
    partition_arm_pos p (partitionDiagonalIndex p i).property
  have Hsum : (∑ i, a i) + (∑ i, l i) = n := by
    simpa only [partitionArmList, partitionLegList, List.sum_ofFn] using partition_coordinateLists_sum p
  have bound (m : ℕ) (hm : m = 2) (a l : Fin m → ℕ)
      (Ha : StrictAnti a) (Hl : StrictAnti l) (Hp : ∀ i, 1 ≤ a i)
      (Hsum : (∑ i, a i)+(∑ i, l i) = n) (j : Fin m) :
      a j+2 ≤ n ∧ l j+2 ≤ n := by
    subst m
    have a01 : a 1 < a 0 := Ha (by decide : (0:Fin 2) < 1)
    have l01 : l 1 < l 0 := Hl (by decide : (0:Fin 2) < 1)
    have ha1 := Hp 1
    have ham : a j ≤ a 0 := Ha.antitone (Fin.zero_le j)
    have hlm : l j ≤ l 0 := Hl.antitone (Fin.zero_le j)
    simp only [Fin.sum_univ_two] at Hsum
    omega
  intro j hj
  let k := (partitionDiagonalIndex p).symm ⟨j,hj⟩
  have h := bound _ hd a l Ha Hl Hpos Hsum k
  dsimp only [a,l,k] at h
  rwa [(partitionDiagonalIndex p).apply_symm_apply] at h

theorem partition_one_eq_or_ordinate_cap {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hd : (diagonalRows (partitionRows p)).card = 1) :
    frobeniusScalar (partitionRows p) = photonPolynomial n n ∨
      ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-1/(n:ℝ) := by
  classical
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hd
  have hH := partition_diagonal_hook_sum p
  rw [hj, Finset.sum_singleton] at hH
  have hp := partition_arm_pos p (show j ∈ diagonalRows (partitionRows p) by rw [hj]; simp)
  by_cases h : rowArm (partitionRows p) j = n
  · left
    unfold frobeniusScalar
    rw [partitionRows_sum, hj]
    dsimp only
    rw [Finset.sum_singleton, Finset.prod_singleton]
    have hleg : rowLeg (partitionRows p) j = 0 := by omega
    rw [h, hleg]
    simp only [Finset.erase_singleton, Finset.prod_empty, div_one, Nat.cast_zero, add_zero]
    rw [lowDiagonalG_at_size hn, lowDiagonalG]
    ring
  · right
    suffices hc : ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-(↑(1:ℕ):ℝ)/(n:ℝ) by simpa only [Nat.cast_one] using hc
    apply ordinateMean_cap_of_hooks (m := 1) hn p
    intro i hi
    have he : i = j := Finset.mem_singleton.mp (hj ▸ hi)
    subst i
    omega

end A1C9.VirtualCharacter
