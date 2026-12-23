import PartitionCoordinates
import StrictLists
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.OfFn

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

/-- The same residue evaluation, with a computable finite index type. -/
def coordinateScalar (n : ℕ) {h : ℕ} (arm leg : Fin h → ℕ) : ℚ :=
  (∑ i, ((∏ j, ((arm i : ℚ) + (leg j : ℚ))) /
    ∏ j ∈ Finset.univ.erase i, ((arm i : ℚ) - (arm j : ℚ))) *
      photonMoment n (arm i - 1)) / (n : ℚ)

noncomputable def partitionDiagonalIndex {n : ℕ} (p : Nat.Partition n) :
    Fin (diagonalRows (partitionRows p)).card ≃o (diagonalRows (partitionRows p)) :=
  (diagonalRows (partitionRows p)).orderIsoOfFin rfl

private theorem sum_diagonal_index {n : ℕ} (p : Nat.Partition n)
    {M : Type*} [AddCommMonoid M] (f : RowIndex n → M) :
    (∑ i, f (partitionDiagonalIndex p i)) = ∑ i ∈ diagonalRows (partitionRows p), f i := by
  classical
  rw [← Finset.sum_coe_sort (diagonalRows (partitionRows p)) f]
  exact (partitionDiagonalIndex p).toEquiv.sum_comp (fun i => f i)

private theorem prod_diagonal_index {n : ℕ} (p : Nat.Partition n)
    {M : Type*} [CommMonoid M] (f : RowIndex n → M) :
    (∏ i, f (partitionDiagonalIndex p i)) = ∏ i ∈ diagonalRows (partitionRows p), f i := by
  classical
  rw [← Finset.prod_coe_sort (diagonalRows (partitionRows p)) f]
  exact (partitionDiagonalIndex p).toEquiv.prod_comp (fun i => f i)

theorem partition_coordinateScalar_eq {n : ℕ} (p : Nat.Partition n) :
    coordinateScalar n (fun i => rowArm (partitionRows p) (partitionDiagonalIndex p i))
      (fun i => rowLeg (partitionRows p) (partitionDiagonalIndex p i)) =
      frobeniusScalar (partitionRows p) := by
  classical
  let e := partitionDiagonalIndex p
  let S := diagonalRows (partitionRows p)
  let f := fun i : RowIndex n =>
    ((∏ j ∈ S, ((rowArm (partitionRows p) i : ℚ) + (rowLeg (partitionRows p) j : ℚ))) /
      ∏ j ∈ S.erase i, ((rowArm (partitionRows p) i : ℚ) - (rowArm (partitionRows p) j : ℚ))) *
    photonMoment n (rowArm (partitionRows p) i - 1)
  unfold coordinateScalar frobeniusScalar
  dsimp only
  rw [partitionRows_sum, ← sum_diagonal_index p f]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he (j : Fin S.card) :
      (e j : RowIndex n) = (e i : RowIndex n) ↔ j = i :=
    ⟨fun hh => e.injective (Subtype.ext hh), fun hh => by rw [hh]⟩
  unfold f
  rw [prod_diagonal_index p (fun j => (rowArm (partitionRows p) (e i) : ℚ) + (rowLeg (partitionRows p) j : ℚ))]
  congr 2
  let g := fun j : RowIndex n =>
    (rowArm (partitionRows p) (e i) : ℚ) - (rowArm (partitionRows p) j : ℚ)
  calc
    (∏ j ∈ Finset.univ.erase i, g (e j)) =
      ∏ j : Fin S.card, if j ≠ i then g (e j) else 1 := by
        rw [← Finset.prod_filter]
        congr 1
        ext j
        simp
    _ = ∏ j : Fin S.card, if (e j : RowIndex n) ≠ (e i : RowIndex n) then g (e j) else 1 := by
      congr 1
      funext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj]
    _ = ∏ j ∈ S, if j ≠ (e i : RowIndex n) then g j else 1 :=
      prod_diagonal_index p (fun j => if j ≠ (e i : RowIndex n) then g j else 1)
    _ = ∏ j ∈ S.erase (e i : RowIndex n), g j := by
      rw [← Finset.prod_filter]
      congr 1
      ext j
      simp [and_comm]

noncomputable def partitionArmList {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  List.ofFn (fun i => rowArm (partitionRows p) (partitionDiagonalIndex p i))

noncomputable def partitionLegList {n : ℕ} (p : Nat.Partition n) : List ℕ :=
  List.ofFn (fun i => rowLeg (partitionRows p) (partitionDiagonalIndex p i))

theorem partition_coordinateLists_sum {n : ℕ} (p : Nat.Partition n) :
    (partitionArmList p).sum + (partitionLegList p).sum = n := by
  simp only [partitionArmList, partitionLegList, List.sum_ofFn, sum_diagonal_index, ← Finset.sum_add_distrib]
  exact partition_diagonal_hook_sum p


theorem partition_armList_mem {n : ℕ} (p : Nat.Partition n) :
    partitionArmList p ∈ strictCoordinateLists 1
      (diagonalRows (partitionRows p)).card ((partitionArmList p).sum + 1)
      (partitionArmList p).sum := by
  have h (i : Fin (diagonalRows (partitionRows p)).card) :=
    partition_arm_pos p (partitionDiagonalIndex p i).property
  have hdesc : (partitionArmList p).Pairwise (· > ·) := by
    rw [partitionArmList, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact partition_arm_strictAntiOn p (partitionDiagonalIndex p ⟨i, by simpa using hi⟩).property
      (partitionDiagonalIndex p ⟨j, by simpa using hj⟩).property
      ((partitionDiagonalIndex p).strictMono hij)
  have hm (x : ℕ) (hx : x ∈ partitionArmList p) : 1 ≤ x := by
    rw [partitionArmList, List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact h i
  have hcap (x : ℕ) (hx : x ∈ partitionArmList p) : x < (partitionArmList p).sum + 1 :=
    Nat.lt_succ_of_le (List.le_sum_of_mem hx)
  have hc := mem_strictCoordinateLists hdesc hm hcap
  rwa [show (partitionArmList p).length = (diagonalRows (partitionRows p)).card by
    simp [partitionArmList]] at hc

theorem partition_legList_mem {n : ℕ} (p : Nat.Partition n) :
    partitionLegList p ∈ strictCoordinateLists 0
      (diagonalRows (partitionRows p)).card ((partitionLegList p).sum + 1)
      (partitionLegList p).sum := by
  have hdesc : (partitionLegList p).Pairwise (· > ·) := by
    rw [partitionLegList, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact partition_leg_strictAntiOn p (partitionDiagonalIndex p ⟨i, by simpa using hi⟩).property
      (partitionDiagonalIndex p ⟨j, by simpa using hj⟩).property
      ((partitionDiagonalIndex p).strictMono hij)
  have hcap (x : ℕ) (hx : x ∈ partitionLegList p) : x < (partitionLegList p).sum + 1 :=
    Nat.lt_succ_of_le (List.le_sum_of_mem hx)
  have hc := mem_strictCoordinateLists hdesc (fun x _ => Nat.zero_le x) hcap
  rwa [show (partitionLegList p).length = (diagonalRows (partitionRows p)).card by
    simp [partitionLegList]] at hc

/-- The residual finite check can be stated over computable lists, and every
partition gives one of those inputs with the exact rational scalar. -/
theorem partition_lower_of_coordinate_lists {n : ℕ}
    (hCheck : ∀ h a b : ℕ, a + b = n →
      ∀ as ∈ strictCoordinateLists 1 h (a+1) a,
      ∀ bs ∈ strictCoordinateLists 0 h (b+1) b,
      photonPolynomial n n ≤ coordinateScalar n
        (fun i : Fin h => as[i.val]?.getD 0) (fun i : Fin h => bs[i.val]?.getD 0))
    (p : Nat.Partition n) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  have h := hCheck _ _ _ (partition_coordinateLists_sum p)
    _ (partition_armList_mem p) _ (partition_legList_mem p)
  rw [← partition_coordinateScalar_eq p]
  simpa [partitionArmList, partitionLegList] using h

end A1C9.VirtualCharacter
