import ThreeDiagonalComplete

open scoped BigOperators

namespace A1C9.VirtualCharacter

private theorem eraseZeroTwo : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
private theorem eraseOneTwo : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide

theorem coordinateScalar_two_of_gap {n : ℕ} (hn : 0 < n)
    (arm leg : Fin 2 → ℕ) (hab : arm 1 < arm 0)
    (hsum : arm 0+arm 1+leg 0+leg 1 = n)
    (hgap : ((arm 1:ℚ)+leg 0)*((arm 1:ℚ)+leg 1)*
        (lowDiagonalG n (arm 1)-lowDiagonalG n (arm 0)) ≤
      (n:ℚ)*((arm 0:ℚ)-arm 1)*(lowDiagonalG n (arm 0)-lowDiagonalG n n)) :
    photonPolynomial n n ≤ coordinateScalar n arm leg := by
  have hab' : (arm 1:ℚ) < arm 0 := by exact_mod_cast hab
  have hs' : (arm 0:ℚ)+arm 1+leg 0+leg 1 = n := by exact_mod_cast hsum
  have he :
      coordinateScalar n arm leg =
        ((arm 0:ℚ)+leg 0)*((arm 0:ℚ)+leg 1)*lowDiagonalG n (arm 0)/((arm 0:ℚ)-arm 1) +
        ((arm 1:ℚ)+leg 0)*((arm 1:ℚ)+leg 1)*lowDiagonalG n (arm 1)/((arm 1:ℚ)-arm 0) := by
    simp only [coordinateScalar, Fin.sum_univ_two, Fin.prod_univ_two,
      eraseZeroTwo, eraseOneTwo, Finset.prod_singleton, lowDiagonalG]
    ring
  rw [lowDiagonalG_at_size hn, he, twoPole_residues hab' hs']
  have hgap' :
      ((arm 1:ℚ)+leg 0)*((arm 1:ℚ)+leg 1)*
        ((lowDiagonalG n (arm 1)-lowDiagonalG n (arm 0))/((arm 0:ℚ)-arm 1)) ≤
      (n:ℚ)*(lowDiagonalG n (arm 0)-lowDiagonalG n n) := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (sub_pos.mpr hab')).mpr
    linarith only [hgap]
  linarith only [hgap']

theorem coordinateScalar_one_eq {n : ℕ} (a l : Fin 1 → ℕ)
    (hsum : a 0+l 0 = n) :
    coordinateScalar n a l = (n:ℚ)*lowDiagonalG n (a 0) := by
  have he : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
  have hs' : (a 0:ℚ)+l 0 = n := by exact_mod_cast hsum
  simp only [coordinateScalar, Fin.sum_univ_one, Fin.prod_univ_one, he,
    Finset.prod_empty, div_one, hs', lowDiagonalG]
  ring

theorem partition_diagonal_card_pos {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    0 < (diagonalRows (partitionRows p)).card := by
  by_contra! h
  have he : diagonalRows (partitionRows p) = ∅ := Finset.card_eq_zero.mp (by omega)
  have hs := partition_diagonal_hook_sum p
  rw [he, Finset.sum_empty] at hs
  omega

theorem partition_lower_two_of_gap {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hd : (diagonalRows (partitionRows p)).card = 2)
    (hgap : ∀ a b c d : ℕ, 1 ≤ b → b < a → d < c → a+b+c+d = n →
      ((b:ℚ)+c)*((b:ℚ)+d)*(lowDiagonalG n b-lowDiagonalG n a) ≤
        (n:ℚ)*((a:ℚ)-b)*(lowDiagonalG n a-lowDiagonalG n n)) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  classical
  have H := partition_coordinateScalar_eq p
  have Ha : StrictAnti (fun i => rowArm (partitionRows p) (partitionDiagonalIndex p i)) :=
    fun i j hij => partition_arm_strictAntiOn p (partitionDiagonalIndex p i).property
      (partitionDiagonalIndex p j).property ((partitionDiagonalIndex p).strictMono hij)
  have Hl : StrictAnti (fun i => rowLeg (partitionRows p) (partitionDiagonalIndex p i)) :=
    fun i j hij => partition_leg_strictAntiOn p (partitionDiagonalIndex p i).property
      (partitionDiagonalIndex p j).property ((partitionDiagonalIndex p).strictMono hij)
  have Hpos (i : Fin (diagonalRows (partitionRows p)).card) :
      1 ≤ rowArm (partitionRows p) (partitionDiagonalIndex p i) :=
    partition_arm_pos p (partitionDiagonalIndex p i).property
  have Hsum :
      (∑ i, rowArm (partitionRows p) (partitionDiagonalIndex p i)) +
      (∑ i, rowLeg (partitionRows p) (partitionDiagonalIndex p i)) = n := by
    simpa only [partitionArmList, partitionLegList, List.sum_ofFn] using
      partition_coordinateLists_sum p
  have applyGap (m : ℕ) (a l : Fin m → ℕ) (hm : m = 2)
      (ha : StrictAnti a) (hl : StrictAnti l) (hp : ∀ i, 1 ≤ a i)
      (hs : (∑ i, a i)+(∑ i, l i) = n) :
      photonPolynomial n n ≤ coordinateScalar n a l := by
    subst m
    have hab : a 1 < a 0 := ha (by decide : (0:Fin 2) < 1)
    have hcd : l 1 < l 0 := hl (by decide : (0:Fin 2) < 1)
    simp only [Fin.sum_univ_two] at hs
    have hsum : a 0+a 1+l 0+l 1 = n := by omega
    exact coordinateScalar_two_of_gap hn a l hab hsum
      (hgap _ _ _ _ (hp 1) hab hcd hsum)
  rw [← H]
  exact applyGap _ _ _ hd Ha Hl Hpos Hsum

theorem partition_lower_one_of_G {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hd : (diagonalRows (partitionRows p)).card = 1)
    (hG : ∀ a, 1 ≤ a → a ≤ n → lowDiagonalG n n ≤ lowDiagonalG n a) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  classical
  have H := partition_coordinateScalar_eq p
  have Hpos (i : Fin (diagonalRows (partitionRows p)).card) :
      1 ≤ rowArm (partitionRows p) (partitionDiagonalIndex p i) :=
    partition_arm_pos p (partitionDiagonalIndex p i).property
  have Hsum :
      (∑ i, rowArm (partitionRows p) (partitionDiagonalIndex p i)) +
      (∑ i, rowLeg (partitionRows p) (partitionDiagonalIndex p i)) = n := by
    simpa only [partitionArmList, partitionLegList, List.sum_ofFn] using
      partition_coordinateLists_sum p
  have applyGap (m : ℕ) (a l : Fin m → ℕ) (hm : m = 1)
      (hp : ∀ i, 1 ≤ a i) (hs : (∑ i, a i)+(∑ i, l i) = n) :
      photonPolynomial n n ≤ coordinateScalar n a l := by
    subst m
    simp only [Fin.sum_univ_one] at hs
    rw [coordinateScalar_one_eq a l hs, lowDiagonalG_at_size hn]
    exact mul_le_mul_of_nonneg_left (hG _ (hp 0) (by omega)) (by positivity)
  rw [← H]
  exact applyGap _ _ _ hd Hpos Hsum

end A1C9.VirtualCharacter
