import GroupProduct

open scoped BigOperators

namespace A1C9.VirtualCharacter


private theorem coordinate_stair_step (h : ℕ) :
    (h+1)*h/2 = h*(h-1)/2+h := by
  have hh : (h+1)*h = h*(h-1)+2*h := by
    cases h with
    | zero => decide
    | succ h => simp only [Nat.add_sub_cancel]; ring
  rw [hh, Nat.add_mul_div_left _ _ (by decide : 0 < 2), add_comm]

private theorem coordinate_stair_even (h : ℕ) : h*(h-1) % 2 = 0 := by
  cases h with
  | zero => decide
  | succ h =>
    simp only [Nat.succ_sub_one]
    rcases Nat.even_or_odd h with ⟨k,hk⟩ | ⟨k,hk⟩
    · rw [hk,mul_add]; omega
    · have hk' : h+1 = (k+1)+(k+1) := by omega
      rw [hk',add_mul]; omega

private theorem coordinate_erase_budget (a l : List ℕ) {h n : ℕ}
    (ha : a.length = h) (hl : l.length = h)
    (hpa : a.Pairwise (· > ·)) (hpl : l.Pairwise (· > ·))
    (hapos : ∀ x ∈ a, 1 ≤ x) (hs : a.sum+l.sum = n) :
    ∀ x ∈ a ++ l, x+h*(h-1) ≤ n := by
  have hm (z : List ℕ) (minimum : ℕ) (hp : z.Pairwise (· > ·))
      (hm : ∀ x ∈ z, minimum ≤ x) :
      z.length*minimum+z.length*(z.length-1)/2 ≤ z.sum :=
    (strictTail_bounds (cap := z.sum+1) hp hm
      (fun x hx => Nat.lt_succ_of_le (List.le_sum_of_mem hx))).1
  have ha' := hm a 1 hpa hapos
  have hl' := hm l 0 hpl (fun _ _ => Nat.zero_le _)
  rw [ha,Nat.mul_one] at ha'
  rw [hl,Nat.mul_zero,zero_add] at hl'
  have hh := coordinate_stair_even h
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · cases a with
    | nil => simp at hx
    | cons y ys =>
      obtain ⟨hy,hp⟩ := List.pairwise_cons.mp hpa
      have htail := hm ys 1 hp (fun z hz => hapos z (List.mem_cons_of_mem _ hz))
      have hxy : x ≤ y := by
        rcases List.mem_cons.mp hx with he|he
        · simp [he]
        · exact (hy x he).le
      have he : h = ys.length+1 := ha.symm
      rw [he, Nat.add_sub_cancel] at hl'
      rw [he, Nat.add_sub_cancel] at hh ⊢
      have hst := coordinate_stair_step ys.length
      rw [hst] at hl'
      simp only [Nat.mul_one] at htail
      simp only [List.sum_cons] at hs
      omega
  · cases l with
    | nil => simp at hx
    | cons y ys =>
      obtain ⟨hy,hp⟩ := List.pairwise_cons.mp hpl
      have htail := hm ys 0 hp (fun _ _ => Nat.zero_le _)
      have hxy : x ≤ y := by
        rcases List.mem_cons.mp hx with he|he
        · simp [he]
        · exact (hy x he).le
      have he : h = ys.length+1 := hl.symm
      rw [he, Nat.add_sub_cancel] at ha'
      rw [he, Nat.add_sub_cancel] at hh ⊢
      have hst := coordinate_stair_step ys.length
      rw [hst] at ha'
      simp only [Nat.mul_zero,zero_add] at htail
      simp only [List.sum_cons] at hs
      omega

theorem ordinateMean_cap_of_diagonal_count {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) (h4 : 4 ≤ (diagonalRows (partitionRows p)).card) :
    ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-12/(n:ℝ) := by
  let s := diagonalRows (partitionRows p)
  let arms := partitionArmList p
  let legs := partitionLegList p
  have ha : arms.Pairwise (· > ·) := by
    change (partitionArmList p).Pairwise (· > ·)
    rw [partitionArmList,List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact partition_arm_strictAntiOn p (partitionDiagonalIndex p ⟨i,by simpa using hi⟩).property
      (partitionDiagonalIndex p ⟨j,by simpa using hj⟩).property
      ((partitionDiagonalIndex p).strictMono hij)
  have hl : legs.Pairwise (· > ·) := by
    change (partitionLegList p).Pairwise (· > ·)
    rw [partitionLegList,List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact partition_leg_strictAntiOn p (partitionDiagonalIndex p ⟨i,by simpa using hi⟩).property
      (partitionDiagonalIndex p ⟨j,by simpa using hj⟩).property
      ((partitionDiagonalIndex p).strictMono hij)
  have hm (x : ℕ) (hx : x ∈ arms) : 1 ≤ x := by
    change x ∈ partitionArmList p at hx
    rw [partitionArmList,List.mem_ofFn] at hx
    obtain ⟨i,rfl⟩ := hx
    exact partition_arm_pos p (partitionDiagonalIndex p i).property
  have hs : 12 ≤ s.card*(s.card-1) :=
    Nat.mul_le_mul h4 (by change 4 ≤ s.card at h4; omega : 3 ≤ s.card-1)
  have hb := coordinate_erase_budget arms legs (h := s.card)
    (by simp [s,arms,partitionArmList]) (by simp [s,legs,partitionLegList])
    ha hl hm (partition_coordinateLists_sum p)
  suffices h : ∀ i ∈ ordinateSet p, ordinateMean p i ≤ 1-(↑(12:ℕ):ℝ)/n by
    simpa only [Nat.cast_ofNat] using h
  apply ordinateMean_cap_of_hooks (m := 12) hn p
  intro j hj
  let k := (partitionDiagonalIndex p).symm ⟨j,hj⟩
  have ha' : rowArm (partitionRows p) j ∈ arms := by
    change _ ∈ partitionArmList p
    rw [partitionArmList,List.mem_ofFn]
    exact ⟨k, by dsimp [k]; rw [(partitionDiagonalIndex p).apply_symm_apply]⟩
  have hl' : rowLeg (partitionRows p) j ∈ legs := by
    change _ ∈ partitionLegList p
    rw [partitionLegList,List.mem_ofFn]
    exact ⟨k, by dsimp [k]; rw [(partitionDiagonalIndex p).apply_symm_apply]⟩
  exact ⟨(Nat.add_le_add_left hs _).trans (hb _ (List.mem_append_left _ ha')),
    (Nat.add_le_add_left hs _).trans (hb _ (List.mem_append_right _ hl'))⟩

/-- A slightly shorter right endpoint retains the derivative window at
every size at least 32. -/
theorem forwardGap_ge_groupCentral {n : ℕ} (hn : 32 ≤ n) (hn63 : n ≤ 63)
    (p : Nat.Partition n) (hd : 4 ≤ (diagonalRows (partitionRows p)).card)
    {y : ℝ} (hy : 3/4 ≤ y) (hyt : y ≤ 79/64) : (3/200:ℝ) ≤ forwardGap p y := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by positivity
  have hn32 : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hn63' : (n:ℝ) ≤ 63 := by exact_mod_cast hn63
  have hcap (i) (hi : i ∈ ordinateSet p) : ordinateMean p i ≤ 1-3/16 := by
    have ht := ordinateMean_cap_of_diagonal_count hn0 p hd i hi
    have he : (3/16:ℝ) ≤ 12/n := (le_div_iff₀ hn').mpr (by linarith)
    linarith only [ht,he]
  obtain ⟨t,ht,hA,hB⟩ := exists_balanced_subsum (ordinateSet p) (ordinateMean p)
    (ε := 3/16) (by norm_num) (by norm_num) (fun i _ => ordinateMean_nonneg p i)
    hcap (ordinateMean_sum hn0 p)
  apply forwardGap_of_derivative hn0 p (by linarith)
  intro z hz
  have hz0 : 3/4 ≤ z := hy.trans hz.1
  have hx : 1/(n:ℝ) ≤ 1/32 := (div_le_iff₀ hn').mpr (by linarith)
  have hz1 : z ≤ 81/64 := by linarith [hz.2]
  have hg := ordinate_derivative_central_of_split (ordinateSet p) (ordinateLegs p) t
    (ordinateMean p) (ordinateLegs_subset p) ht (fun i _ => ordinateMean_nonneg p i)
    (ordinateMean_sum hn0 p) hz0 hz1 (by norm_num : (0:ℝ) ≤ 3/16) le_rfl hA hB
  refine ⟨partitionOrdinateDerivative p z,partitionFrobeniusAt_hasDerivAt hn0 p (by linarith),?_⟩
  change ((1+z)^2)⁻¹+(3/16)*(1-3/16)/10 ≤ partitionOrdinateDerivative p z at hg
  linarith only [hg]

end A1C9.VirtualCharacter
