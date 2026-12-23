import FlexiblePoissonGain
import FiniteComparison

open scoped BigOperators

namespace A1C9.VirtualCharacter

theorem exists_balanced_subsum {ι : Type*} (s : Finset ι) (a : ι → ℝ) {ε : ℝ}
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


/-- The central derivative and forward-gap gain available whenever no
Frobenius ordinate carries all but fewer than ε of the hook budget. -/
theorem forwardGap_central_of_ordinate_cap {n : ℕ} (hn : 64 ≤ n) (p : Nat.Partition n)
    {ε : ℝ} (hε : 0 ≤ ε) (hεmax : ε ≤ 3/16)
    (hcap : ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-ε)
    {y : ℝ} (hy : 3/4 ≤ y) (hyt : y ≤ 5/4) :
    ε*(1-ε)/10 ≤ forwardGap p y := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hn64 : (64:ℝ) ≤ n := by exact_mod_cast hn
  have hε3 : 3*ε ≤ 1 := by linarith
  obtain ⟨t,ht,hA,hB⟩ := exists_balanced_subsum (ordinateSet p) (ordinateMean p) hε hε3
    (fun i _ => ordinateMean_nonneg p i) hcap (ordinateMean_sum hn0 p)
  apply forwardGap_of_derivative hn0 p (by linarith)
  intro z hz
  have hz0 : 3/4 ≤ z := hy.trans hz.1
  have hstep : (1:ℝ)/n ≤ 1/64 := (div_le_iff₀ hn').mpr (by linarith)
  have hz1 : z ≤ 81/64 := by linarith [hz.2]
  exact ⟨partitionOrdinateDerivative p z, partitionFrobeniusAt_hasDerivAt hn0 p (by linarith),
    ordinate_derivative_central_of_split (ordinateSet p) (ordinateLegs p) t (ordinateMean p)
      (ordinateLegs_subset p) ht (fun i _ => ordinateMean_nonneg p i) (ordinateMean_sum hn0 p)
      hz0 hz1 hε hεmax hA hB⟩

/-- Three strict arms/legs leave six integral units outside any single ordinate. -/
theorem ordinateMean_cap_three {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hd : (diagonalRows (partitionRows p)).card = 3) :
    ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-6/(n:ℝ) := by
  classical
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
  have bound (m : ℕ) (hm : m = 3) (a l : Fin m → ℕ)
      (Ha : StrictAnti a) (Hl : StrictAnti l) (Hp : ∀ i, 1 ≤ a i)
      (Hsum : (∑ i, a i)+(∑ i, l i) = n) (j : Fin m) :
      a j+6 ≤ n ∧ l j+6 ≤ n := by
    subst m
    have a01 : a 1 < a 0 := Ha (by decide : (0:Fin 3) < 1)
    have a12 : a 2 < a 1 := Ha (by decide : (1:Fin 3) < 2)
    have l01 : l 1 < l 0 := Hl (by decide : (0:Fin 3) < 1)
    have l12 : l 2 < l 1 := Hl (by decide : (1:Fin 3) < 2)
    have h2 := Hp 2
    simp only [Fin.sum_univ_three] at Hsum
    have ham : ∀ i : Fin 3, a i ≤ a 0 := fun i => Ha.antitone (Fin.zero_le i)
    have hlm : ∀ i : Fin 3, l i ≤ l 0 := fun i => Hl.antitone (Fin.zero_le i)
    have ha := ham j
    have hl := hlm j
    omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have convertBound (r : ℕ) (hr : r+6 ≤ n) : (r:ℝ)/n ≤ 1-6/(n:ℝ) := by
    have he : (1-6/(n:ℝ))*(n:ℝ) = n-6 := by field_simp
    have hr' : (r:ℝ)+6 ≤ n := by exact_mod_cast hr
    apply (div_le_iff₀ hn').mpr
    rw [he]
    linarith
  intro j hj
  cases j with
  | inl j =>
    have hj' : j ∈ s := Finset.inl_mem_disjSum.mp hj
    let k := (partitionDiagonalIndex p).symm ⟨j,hj'⟩
    have h := (bound _ hd a l Ha Hl Hpos Hsum k).2
    have heq : l k = rowLeg (partitionRows p) j := by
      dsimp only [l,k]
      rw [(partitionDiagonalIndex p).apply_symm_apply]
    rw [heq] at h
    exact convertBound _ h
  | inr j =>
    have hj' : j ∈ s := Finset.inr_mem_disjSum.mp hj
    let k := (partitionDiagonalIndex p).symm ⟨j,hj'⟩
    have h := (bound _ hd a l Ha Hl Hpos Hsum k).1
    have heq : a k = rowArm (partitionRows p) j := by
      dsimp only [a,k]
      rw [(partitionDiagonalIndex p).apply_symm_apply]
    rw [heq] at h
    exact convertBound _ h

end A1C9.VirtualCharacter
