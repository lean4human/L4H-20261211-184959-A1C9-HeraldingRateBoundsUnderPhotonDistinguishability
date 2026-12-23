import ProductLoss
import Mathlib.Data.Finset.Sort

open scoped BigOperators

namespace A1C9.VirtualCharacter
theorem strictly_distinct_positive_product_ge_factorial {ι : Type*}
    (t : Finset ι) (a : ι → ℕ)
    (ha : ∀ i ∈ t, 0 < a i) (hinj : Set.InjOn a t) :
    (t.card.factorial:ℝ) ≤ ∏ i ∈ t, (a i:ℝ) := by
  classical
  let s := t.image a
  have hcard : s.card = t.card := Finset.card_image_of_injOn hinj
  let e := s.orderIsoOfFin rfl
  let f (i : Fin s.card) := (e i : ℕ)
  have hmono : StrictMono f := e.strictMono
  have hpos (i : Fin s.card) : 0 < f i := by
    obtain ⟨j,hj,h⟩ := Finset.mem_image.mp (e i).property
    change a j = f i at h
    rw [← h]
    exact ha j hj
  have hge (k : ℕ) (hk : k < s.card) : k+1 ≤ f ⟨k,hk⟩ := by
    induction k with
    | zero => exact hpos _
    | succ k ih =>
      have h := ih (by omega)
      have h' := hmono (show (⟨k,by omega⟩ : Fin s.card) < ⟨k+1,hk⟩ from Nat.lt_succ_self k)
      omega
  have hcast (i : Fin s.card) : ((i.val+1:ℕ):ℝ) ≤ f i := by exact_mod_cast hge i.val i.isLt
  have hprod := Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin s.card)))
      (f := fun i => ((i.val+1:ℕ):ℝ)) (g := fun i => (f i:ℝ))
      (fun _ _ => by positivity) (fun i _ => hcast i)
  have heq : (∏ i : Fin s.card, (f i:ℝ)) = ∏ i ∈ t, (a i:ℝ) := by
    calc
      _ = ∏ i ∈ s, (i:ℝ) := by
        rw [← Finset.prod_coe_sort s (fun i => (i:ℝ))]
        exact e.toEquiv.prod_comp (fun i => (i.val:ℝ))
      _ = _ := Finset.prod_image hinj
  rw [heq] at hprod
  have hfactorial : (∏ i : Fin s.card, ((i.val+1:ℕ):ℝ)) = (s.card.factorial:ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => ((j+1:ℕ):ℝ))]
    exact_mod_cast (Nat.factorial_eq_prod_range_add_one s.card).symm
  rwa [hfactorial,hcard] at hprod

private theorem global_arm_exp_bound {n : ℕ} (hn : 0 < n) (d : ℕ) (hd : 0 < (d:ℝ)) :
    ((n:ℝ)/(d:ℝ))^d / (d.factorial:ℝ) ≤ Real.exp (2*Real.sqrt (n:ℝ)) := by
  have hs : 0 ≤ Real.sqrt (n:ℝ) := Real.sqrt_nonneg _
  let x := Real.sqrt (n:ℝ)
  have h2 : x*x = (n:ℝ) := by dsimp [x]; exact Real.mul_self_sqrt (by positivity)
  have h1 := Real.pow_div_factorial_le_exp (x:=x) hs d
  have hlt : Real.log ((x/(d:ℝ))^d) = ((d:ℝ)*Real.log (x/(d:ℝ))) := by
    exact Real.log_pow _ _
  have hx : 0 < x := by dsimp [x]; positivity
  have hlog : (d:ℝ)*Real.log (x/(d:ℝ)) ≤ x := by
    have h := Real.log_le_sub_one_of_pos (div_pos hx hd)
    have hh := mul_le_mul_of_nonneg_left h hd.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ hd.ne'] at hh
    linarith
  have hpow : (x/(d:ℝ))^d ≤ Real.exp x := by
    apply (Real.log_le_log_iff (pow_pos (div_pos hx hd) _) (Real.exp_pos x)).mp
    rw [hlt, Real.log_exp]
    exact hlog
  have h := mul_le_mul h1 hpow (pow_nonneg (div_nonneg hs hd.le) _) (Real.exp_pos _).le
  rw [← Real.exp_add] at h
  calc
    _ = (x^d/(d.factorial:ℝ))*((x/(d:ℝ))^d) := by rw [← h2, mul_div_assoc, mul_pow]; ring
    _ ≤ _ := by convert h using 1; dsimp [x]; ring


/-- The signed Frobenius product is bounded at every nonnegative ordinate, including
zero. The all-partition hook budget supplies the square-root exponent. -/
theorem partitionFrobeniusAt_abs_le_exp {n : ℕ} (hn : 0 < n)
    (p : Nat.Partition n) {y : ℝ} (hy : 0 ≤ y) :
    |partitionFrobeniusAt p y| ≤ Real.exp (2*Real.sqrt (n:ℝ)) := by
  classical
  let s := diagonalRows (partitionRows p)
  let t := s.filter fun i => (rowArm (partitionRows p) i : ℝ) < rowLeg (partitionRows p) i
  let d := t.card
  have ht : t ⊆ s := Finset.filter_subset _ _
  let A (i : RowIndex n) := (rowArm (partitionRows p) i:ℝ)
  let B (i : RowIndex n) := (rowLeg (partitionRows p) i:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf (i : RowIndex n) (hi : i ∈ s) :
    |(y-B i/n)/(y+A i/n)| ≤ if i ∈ t then B i/A i else 1 := by
    have hA : 0 < A i := by dsimp [A]; exact_mod_cast partition_arm_pos p hi
    have hB : 0 ≤ B i := by dsimp [B]; positivity
    have hd : 0 < y+A i/n := add_pos_of_nonneg_of_pos hy (div_pos hA hn')
    have hBn := div_nonneg hB hn'.le
    have hAn := div_pos hA hn'
    rw [abs_div, abs_of_pos hd]
    by_cases hit : i ∈ t
    · rw [ite_eq_left hit]
      have hBA : A i ≤ B i := (Finset.mem_filter.mp hit).2.le
      apply (div_le_iff₀ hd).mpr
      apply abs_le.mpr
      have h1 : 1 ≤ B i/A i := (one_le_div₀ hA).mpr hBA
      have h2 := mul_le_mul_of_nonneg_right h1 hy
      have he : B i/A i*(y+A i/n) = B i/A i*y+B i/n := by field_simp
      rw [he]
      constructor <;> linarith
    · rw [ite_eq_right hit, div_le_one hd]
      apply abs_le.mpr
      have hBA : B i ≤ A i := le_of_not_gt (fun h => hit (Finset.mem_filter.mpr ⟨hi,h⟩))
      constructor <;> linarith [div_le_div_of_nonneg_right hBA hn'.le]
  rw [partitionFrobeniusAt_eq_prod hn p, Finset.abs_prod]
  have hprod := Finset.prod_le_prod₀ (fun i hi => abs_nonneg ((y-B i/n)/(y+A i/n))) hf
  rw [← Finset.prod_filter] at hprod
  have hfilt : (s.filter fun i => i ∈ t) = t := by
    ext i
    exact ⟨fun hi => (Finset.mem_filter.mp hi).2, fun hi => Finset.mem_filter.mpr ⟨ht hi,hi⟩⟩
  rw [hfilt] at hprod
  refine hprod.trans ?_
  by_cases ht0 : t.Nonempty
  · have hpos : 0 < (d:ℝ) := by exact_mod_cast ht0.card_pos
    have hsum : (∑ i ∈ t, B i) ≤ n := by
      have h := (Finset.sum_le_sum_of_subset_of_nonneg ht (f := fun i => rowLeg (partitionRows p) i)
        (fun _ _ _ => Nat.zero_le _))
      have htotal := partition_diagonal_hook_sum p
      rw [Finset.sum_add_distrib] at htotal
      change (∑ i ∈ t, (rowLeg (partitionRows p) i:ℝ)) ≤ (n:ℝ)
      change (∑ i ∈ t, rowLeg (partitionRows p) i) ≤ ∑ i ∈ diagonalRows (partitionRows p), rowLeg (partitionRows p) i at h
      exact_mod_cast (show (∑ i ∈ t, rowLeg (partitionRows p) i) ≤ n by omega)
    have hnume : (∏ i ∈ t, B i) ≤ ((n:ℝ)/(d:ℝ))^d :=
      (prod_le_average_pow t B ht0 (fun _ _ => by dsimp [B]; positivity)).trans
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hsum hpos.le) d)
    have hden : ((d.factorial:ℕ):ℝ) ≤ ∏ i ∈ t, A i := by
      exact strictly_distinct_positive_product_ge_factorial t (rowArm (partitionRows p))
        (fun i hi => partition_arm_pos p (ht hi))
        (fun i hi j hj hij => (partition_arm_strictAntiOn p).injOn (ht hi) (ht hj) hij)
    have hF : 0 < (d.factorial:ℝ) := by positivity
    rw [Finset.prod_div_distrib]
    refine (div_le_div₀ (by positivity) hnume hF hden).trans ?_
    exact global_arm_exp_bound hn d hpos
  · have he : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht0
    rw [he, Finset.prod_empty]
    exact Real.one_le_exp (by positivity)

end A1C9.VirtualCharacter
