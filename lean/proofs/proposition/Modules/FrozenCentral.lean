import CentralOrdinate
import FrozenOrdinate

open scoped BigOperators

namespace A1C9.VirtualCharacter

private theorem exists_balanced_subsum {ι : Type*} (s : Finset ι) (a : ι → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε3 : 3*ε ≤ 1)
    (_hnonneg : ∀ i ∈ s, 0 ≤ a i)
    (hcap : ∀ i ∈ s, a i ≤ 1-ε)
    (hs : (∑ i ∈ s, a i) = 1) :
    ∃ t ⊆ s, ε ≤ (∑ i ∈ t, a i) ∧ (∑ i ∈ t, a i) ≤ 1-ε := by
  classical
  by_cases hsingle : ∃ i ∈ s, ε ≤ a i
  · obtain ⟨i,hi,hli⟩ := hsingle
    exact ⟨{i}, Finset.singleton_subset_iff.mpr hi, by simpa using hli, by simpa using hcap i hi⟩
  · have hsmall (i : ι) (hi : i ∈ s) : a i < ε := lt_of_not_ge (fun h => hsingle ⟨i,hi,h⟩)
    have H (u : Finset ι) (hus : u ⊆ s) (hu : ε ≤ ∑ i ∈ u, a i) :
        ∃ t ⊆ u, ε ≤ (∑ i ∈ t, a i) ∧ (∑ i ∈ t, a i) ≤ 2*ε := by
      induction u using Finset.induction_on with
      | empty =>
        refine ⟨∅, (fun _ h => h), hu, ?_⟩
        simpa using mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hε
      | insert i u hi ih =>
        by_cases hup : ε ≤ ∑ j ∈ u, a j
        · obtain ⟨t,ht,hlt,hut⟩ := ih (fun j hj => hus (Finset.mem_insert_of_mem hj)) hup
          exact ⟨t, ht.trans (Finset.subset_insert _ _), hlt, hut⟩
        · refine ⟨insert i u, (fun _ h => h), hu, ?_⟩
          have hh := hsmall i (hus (Finset.mem_insert_self _ _))
          rw [Finset.sum_insert hi]
          linarith [lt_of_not_ge hup]
    obtain ⟨t,ht,hlo,hhi⟩ := H s (fun _ h => h) (by linarith)
    exact ⟨t,ht,hlo,hhi.trans (by linarith)⟩

private theorem four_diagonal_corner {n : ℕ} (p : Nat.Partition n)
    (hn : 4 ≤ (diagonalRows (partitionRows p)).card) :
    (3,3) ∈ YoungDiagram.ofPartition p := by
  let s := diagonalRows (partitionRows p)
  let μ := YoungDiagram.ofPartition p
  by_contra h
  have hsub : s.map Fin.valEmbedding ⊆ Finset.range 3 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
    have hc : (i.val,i.val) ∈ μ :=
      YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_filter.mp hi).2
    apply Finset.mem_range.mpr
    exact lt_of_not_ge (fun h' => h (μ.up_left_mem h' h' hc))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_range] at hc
  change 4 ≤ s.card at hn
  omega

private theorem ordinateMean_cap {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hd : 4 ≤ (diagonalRows (partitionRows p)).card) :
    ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-12/(n:ℝ) := by
  let s := diagonalRows (partitionRows p)
  let μ := YoungDiagram.ofPartition p
  have hcorner := four_diagonal_corner p hd
  have hsize : 16 ≤ n := by
    have ht := diagonal_card_sq_le p
    nlinarith
  let i0 : RowIndex n := ⟨0, by omega⟩
  let i1 : RowIndex n := ⟨1, by omega⟩
  let i2 : RowIndex n := ⟨2, by omega⟩
  let i3 : RowIndex n := ⟨3, by omega⟩
  have arm_bound (i : RowIndex n) (hi : i.val ≤ 3) :
      4-i.val ≤ rowArm (partitionRows p) i := by
    have h := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem hi le_rfl hcorner)
    change 3 < (YoungDiagram.ofPartition p).rowLen i.val at h
    unfold rowArm partitionRows
    omega
  have leg_bound (i : RowIndex n) (hi : i.val ≤ 3) :
      3-i.val ≤ rowLeg (partitionRows p) i := by
    have h := YoungDiagram.mem_iff_lt_colLen.mp (μ.up_left_mem le_rfl hi hcorner)
    unfold rowLeg
    rw [partitionColumnHeight_eq]
    change 3 < (YoungDiagram.ofPartition p).colLen i.val at h
    omega
  let t : Finset (RowIndex n) := {i0,i1,i2,i3}
  have n01 : i0 ≠ i1 := fun h => by have hh := congrArg Fin.val h; change 0 = 1 at hh; omega
  have n02 : i0 ≠ i2 := fun h => by have hh := congrArg Fin.val h; change 0 = 2 at hh; omega
  have n03 : i0 ≠ i3 := fun h => by have hh := congrArg Fin.val h; change 0 = 3 at hh; omega
  have n12 : i1 ≠ i2 := fun h => by have hh := congrArg Fin.val h; change 1 = 2 at hh; omega
  have n13 : i1 ≠ i3 := fun h => by have hh := congrArg Fin.val h; change 1 = 3 at hh; omega
  have n23 : i2 ≠ i3 := fun h => by have hh := congrArg Fin.val h; change 2 = 3 at hh; omega
  have hAv0 : 4 ≤ rowArm (partitionRows p) i0 := arm_bound i0 (by change 0 ≤ 3; decide)
  have hAv1 : 3 ≤ rowArm (partitionRows p) i1 := arm_bound i1 (by change 1 ≤ 3; decide)
  have hAv2 : 2 ≤ rowArm (partitionRows p) i2 := arm_bound i2 (by change 2 ≤ 3; decide)
  have hAv3 : 1 ≤ rowArm (partitionRows p) i3 := arm_bound i3 (by change 3 ≤ 3; decide)
  have hLv0 : 3 ≤ rowLeg (partitionRows p) i0 := leg_bound i0 (by change 0 ≤ 3; decide)
  have hLv1 : 2 ≤ rowLeg (partitionRows p) i1 := leg_bound i1 (by change 1 ≤ 3; decide)
  have hLv2 : 1 ≤ rowLeg (partitionRows p) i2 := leg_bound i2 (by change 2 ≤ 3; decide)
  have hts : t ⊆ s := by
    intro i hi
    have hiv : i.val ≤ 3 := by simp only [t, Finset.mem_insert, Finset.mem_singleton] at hi
                               rcases hi with h|h|h|h
                               · subst i; change 0 ≤ 3; decide
                               · subst i; change 1 ≤ 3; decide
                               · subst i; change 2 ≤ 3; decide
                               · subst i; change 3 ≤ 3; decide
    have hh := YoungDiagram.mem_iff_lt_rowLen.mp (μ.up_left_mem hiv le_rfl hcorner)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiv.trans_lt hh⟩
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hall := partition_diagonal_hook_sum p
  have hactive (i : RowIndex n) (hi : i ∈ s) : i0 ∈ s ∧ i0 ≤ i :=
    ⟨hts (by simp [t]), by exact Nat.zero_le _⟩
  intro j hj
  cases j with
  | inl i =>
    have hi : i ∈ s := Finset.inl_mem_disjSum.mp hj
    have hmax : rowLeg (partitionRows p) i ≤ rowLeg (partitionRows p) i0 := by
      rcases eq_or_lt_of_le (hactive i hi).2 with he | hlt
      · simp [he]
      · exact (partition_leg_strictAntiOn p (hactive i hi).1 hi hlt).le
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hts
      (f := fun i => rowArm (partitionRows p) i+rowLeg (partitionRows p) i)
      (fun _ _ _ => Nat.zero_le _)
    rw [hall] at hsum
    have hh : rowLeg (partitionRows p) i0 + 12 ≤ n := by
      simp [t, n01, n02, n03, n12, n13, n23, Finset.sum_insert, Finset.mem_insert,
        Finset.mem_singleton] at hsum
      have h0 := arm_bound i0 (by change 0 ≤ 3; decide)
      have h1 := arm_bound i1 (by change 1 ≤ 3; decide)
      have h2 := arm_bound i2 (by change 2 ≤ 3; decide)
      have h3 := arm_bound i3 (by change 3 ≤ 3; decide)
      have h4 := leg_bound i1 (by change 1 ≤ 3; decide)
      have h5 := leg_bound i2 (by change 2 ≤ 3; decide)
      omega
    change (rowLeg (partitionRows p) i : ℝ)/n ≤ _
    have hN : (rowLeg (partitionRows p) i : ℝ)+12 ≤ n := by exact_mod_cast (show _ + 12 ≤ n by omega)
    apply (div_le_iff₀ hn').mpr
    have he : (1-12/(n:ℝ))*(n:ℝ) = (n:ℝ)-12 := by field_simp
    rw [he]
    linarith
  | inr i =>
    have hi : i ∈ s := Finset.inr_mem_disjSum.mp hj
    have hmax : rowArm (partitionRows p) i ≤ rowArm (partitionRows p) i0 := by
      rcases eq_or_lt_of_le (hactive i hi).2 with he | hlt
      · simp [he]
      · exact (partition_arm_strictAntiOn p (hactive i hi).1 hi hlt).le
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hts
      (f := fun i => rowArm (partitionRows p) i+rowLeg (partitionRows p) i)
      (fun _ _ _ => Nat.zero_le _)
    rw [hall] at hsum
    have hh : rowArm (partitionRows p) i0 + 12 ≤ n := by
      simp [t, n01, n02, n03, n12, n13, n23, Finset.sum_insert, Finset.mem_insert,
        Finset.mem_singleton] at hsum
      have h1 := arm_bound i1 (by change 1 ≤ 3; decide)
      have h2 := arm_bound i2 (by change 2 ≤ 3; decide)
      have h3 := arm_bound i3 (by change 3 ≤ 3; decide)
      have h4 := leg_bound i0 (by change 0 ≤ 3; decide)
      have h5 := leg_bound i1 (by change 1 ≤ 3; decide)
      have h6 := leg_bound i2 (by change 2 ≤ 3; decide)
      omega
    change (rowArm (partitionRows p) i : ℝ)/n ≤ _
    have hN : (rowArm (partitionRows p) i : ℝ)+12 ≤ n := by exact_mod_cast (show _ + 12 ≤ n by omega)
    apply (div_le_iff₀ hn').mpr
    have he : (1-12/(n:ℝ))*(n:ℝ) = (n:ℝ)-12 := by field_simp
    rw [he]
    linarith

theorem forwardGap_central_four_diagonal {n : ℕ} (hn : 64 ≤ n) (p : Nat.Partition n)
    (hd : 4 ≤ (diagonalRows (partitionRows p)).card)
    {y : ℝ} (hy : 3/4 ≤ y) (hyt : y ≤ 5/4) :
    (6/(5*(n:ℝ)))*(1-12/(n:ℝ)) ≤ forwardGap p y := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hn64 : (64:ℝ) ≤ n := by exact_mod_cast hn
  let ε : ℝ := 12/(n:ℝ)
  have hε : 0 ≤ ε := by positivity
  have hεmax : ε ≤ 3/16 := (div_le_iff₀ hn').mpr (by linarith)
  have hε3 : 3*ε ≤ 1 := by linarith
  obtain ⟨t,ht,hA,hB⟩ := exists_balanced_subsum (ordinateSet p) (ordinateMean p) hε hε3
    (fun i _ => ordinateMean_nonneg p i) (ordinateMean_cap hn0 p hd) (ordinateMean_sum hn0 p)
  have he : (6/(5*(n:ℝ)))*(1-12/(n:ℝ)) = ε*(1-ε)/10 := by
    dsimp [ε]
    ring
  rw [he]
  apply forwardGap_of_derivative hn0 p (by linarith)
  intro z hz
  have hz0 : 3/4 ≤ z := hy.trans hz.1
  have hstep : (1:ℝ)/n ≤ 1/64 := (div_le_iff₀ hn').mpr (by linarith)
  have hz1 : z ≤ 81/64 := by linarith [hz.2]
  exact ⟨partitionOrdinateDerivative p z, partitionFrobeniusAt_hasDerivAt hn0 p (by linarith),
    ordinate_derivative_central_of_split (ordinateSet p) (ordinateLegs p) t (ordinateMean p)
      (ordinateLegs_subset p) ht (fun i _ => ordinateMean_nonneg p i) (ordinateMean_sum hn0 p)
      hz0 hz1 hε hεmax hA hB⟩

end A1C9.VirtualCharacter
