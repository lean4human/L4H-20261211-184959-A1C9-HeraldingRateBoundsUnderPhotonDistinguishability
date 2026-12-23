import TwoDiagonalReduction

namespace A1C9.VirtualCharacter

private theorem wide_lookup (n k : ℕ) (hk : k ≤ n) :
    (Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i))[k]! =
      lowDiagonalWide n k := by
  rw [getElem!_pos]
  · exact Array.getElem_ofFn _
  · simpa using Nat.lt_succ_of_le hk

/-- Exact factor of the two-pole budget at the most balanced distinct legs. -/
def twoBalancedFactor (b m : ℕ) : ℤ :=
  let d : ℕ := (m-1)/2
  let c : ℕ := m-d
  ((b:ℤ)+c)*((b:ℤ)+d)

theorem twoBalancedFactor_ge {b c d m : ℕ} (hdc : d < c) (hs : c+d = m) :
    ((b:ℚ)+c)*((b:ℚ)+d) ≤ (twoBalancedFactor b m:ℚ) := by
  let v := (m-1)/2
  let u := m-v
  have hv : d ≤ v := by dsimp [v]; omega
  have hu : c+d = u+v := by dsimp [u,v]; omega
  have hv' : (d:ℚ) ≤ v := by exact_mod_cast hv
  have hu' : (u:ℚ)+v = (c:ℚ)+d := by exact_mod_cast hu.symm
  have h := mul_nonneg (sub_nonneg.mpr hv') (show 0 ≤ (u:ℚ)-d by
    have h' : d ≤ u := by dsimp [u,v]; omega
    exact sub_nonneg.mpr (by exact_mod_cast h'))
  change 0 ≤ ((v:ℚ)-d)*((u:ℚ)-d) at h
  have hform : (twoBalancedFactor b m:ℚ) = ((b:ℚ)+u)*((b:ℚ)+v) := by
    simp only [twoBalancedFactor, u, v, Int.cast_mul, Int.cast_add, Int.cast_natCast]
  rw [hform]
  have eq : ((b:ℚ)+u)*((b:ℚ)+v)-((b:ℚ)+c)*((b:ℚ)+d) =
      ((v:ℚ)-d)*((u:ℚ)-d) := by
    rw [show (c:ℚ) = (u:ℚ)+v-d by linarith only [hu']]
    ring
  linarith only [eq,h]

/-- At each size the integer G gaps certify the hook and provide the monotone
gap sign to maximize the two-leg coefficient at the most balanced pair. -/
def twoBoundaryMonotone (n : ℕ) : Bool :=
  let vals := Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i)
  (List.range n).all fun k =>
    if 1 ≤ k then decide (vals[k+1]! ≤ vals[k]!) else true

def twoBoundaryRows (n : ℕ) : Bool :=
  let vals := Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i)
  (List.range n).all fun a =>
    (List.range a).all fun b =>
      if 1 ≤ b ∧ a+b+1 ≤ n then
        decide (twoBalancedFactor b (n-a-b)*(vals[b]! - vals[a]!) ≤
          (n:ℤ)*((a:ℤ)-b)*(vals[a]! - vals[n]!))
      else true

theorem lowDiagonalG_adjacent_of_twoBoundaryMonotone {n : ℕ}
    (h : twoBoundaryMonotone n = true) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    lowDiagonalG n (k+1) ≤ lowDiagonalG n k := by
  have hn : 0 < n := by omega
  have hp : 0 < (n:ℚ)^n := by positivity
  unfold twoBoundaryMonotone at h
  have he := List.all_eq_true.mp h k (List.mem_range.mpr hkn)
  simp only [ite_eq_left hk, decide_eq_true_eq, wide_lookup n (k+1) (by omega : k+1 ≤ n),
    wide_lookup n k hkn.le] at he
  have hc : (lowDiagonalWide n (k+1):ℚ) ≤ lowDiagonalWide n k := by exact_mod_cast he
  rw [lowDiagonalWide_eq (by omega : 1 ≤ k+1) (by omega : k+1 ≤ n),
    lowDiagonalWide_eq hk hkn.le] at hc
  exact le_of_mul_le_mul_left hc hp

theorem twoGap_of_boundaryRows {n a b c d : ℕ}
    (hM : twoBoundaryMonotone n = true) (hR : twoBoundaryRows n = true)
    (hb : 1 ≤ b) (hba : b < a) (hdc : d < c) (hsum : a+b+c+d = n) :
    ((b:ℚ)+c)*((b:ℚ)+d)*(lowDiagonalG n b-lowDiagonalG n a) ≤
      (n:ℚ)*((a:ℚ)-b)*(lowDiagonalG n a-lowDiagonalG n n) := by
  have ha : a < n := by omega
  have hbN : b ≤ n := by omega
  have hn : 0 < n := by omega
  have hp : 0 < (n:ℚ)^n := by positivity
  have hab : a+b+1 ≤ n := by omega
  have hG := lowG_nonneg_gap_of_adjacent (n := n) hba.le
    (fun _ hk hk' => lowDiagonalG_adjacent_of_twoBoundaryMonotone hM (by omega) (by omega))
  unfold twoBoundaryRows at hR
  have hra := List.all_eq_true.mp hR a (List.mem_range.mpr ha)
  have hrb := List.all_eq_true.mp hra b (List.mem_range.mpr hba)
  simp only [ite_eq_left (And.intro hb hab), decide_eq_true_eq, wide_lookup n b hbN,
    wide_lookup n a ha.le, wide_lookup n n le_rfl] at hrb
  have hq : (twoBalancedFactor b (n-a-b):ℚ)*((lowDiagonalWide n b:ℚ)-lowDiagonalWide n a) ≤
      (n:ℚ)*((a:ℚ)-b)*((lowDiagonalWide n a:ℚ)-lowDiagonalWide n n) := by exact_mod_cast hrb
  rw [lowDiagonalWide_eq hb hbN, lowDiagonalWide_eq (by omega : 1 ≤ a) ha.le,
    lowDiagonalWide_eq (by omega : 1 ≤ n) le_rfl, ← mul_sub, ← mul_sub] at hq
  have hg' : (twoBalancedFactor b (n-a-b):ℚ)*(lowDiagonalG n b-lowDiagonalG n a) ≤
      (n:ℚ)*((a:ℚ)-b)*(lowDiagonalG n a-lowDiagonalG n n) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hq]
  exact (mul_le_mul_of_nonneg_right (twoBalancedFactor_ge hdc (by omega)) hG).trans hg'

theorem partition_lower_at_most_two_of_boundary {n : ℕ} (hn : 0 < n)
    (hM : twoBoundaryMonotone n = true) (hR : twoBoundaryRows n = true)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card ≤ 2) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  have hd0 := partition_diagonal_card_pos hn p
  by_cases h₁ : (diagonalRows (partitionRows p)).card = 1
  · apply partition_lower_one_of_G hn p h₁
    intro a ha han
    have hg := lowG_nonneg_gap_of_adjacent (n := n) han
      (fun _ hk hk' => lowDiagonalG_adjacent_of_twoBoundaryMonotone hM (by omega) hk')
    linarith only [hg]
  · exact partition_lower_two_of_gap hn p (by omega)
      (fun _ _ _ _ => twoGap_of_boundaryRows hM hR)

end A1C9.VirtualCharacter
