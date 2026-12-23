import ThreeDiagonalPartition

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- Integer A and J multiplied by n^r.  No integer division is needed. -/
def lowDiagonalScaledPair (n : ℕ) : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | r+1 =>
    let p := lowDiagonalScaledPair n r
    let a := (n:ℤ)^(r+1) - (r+1:ℕ)*p.1
    (a, a-(r+1:ℕ)*p.2)

theorem lowDiagonal_scaledPair_eq {n : ℕ} (hn : 0 < n) (r : ℕ) :
    ((lowDiagonalScaledPair n r).1 : ℚ) = (n:ℚ)^r*unweightedMoment n r ∧
    ((lowDiagonalScaledPair n r).2 : ℚ) = (n:ℚ)^r*photonMoment n r := by
  have hn' : (n:ℚ) ≠ 0 := by positivity
  induction r with
  | zero => simp [lowDiagonalScaledPair, photonMoment]
  | succ r ih =>
    have h₁ : ((lowDiagonalScaledPair n (r+1)).1 : ℚ) =
        (n:ℚ)^(r+1)*unweightedMoment n (r+1) := by
      simp only [lowDiagonalScaledPair, Int.cast_sub, Int.cast_mul, Int.cast_pow,
        Int.cast_natCast, ih.1, unweightedMoment_succ, pow_succ]
      field_simp
    refine ⟨h₁, ?_⟩
    have h₂ : ((lowDiagonalScaledPair n (r+1)).2 : ℚ) =
        ((lowDiagonalScaledPair n (r+1)).1 : ℚ) -
          ((r+1:ℕ):ℚ)*((lowDiagonalScaledPair n r).2 : ℚ) := by
      simp only [lowDiagonalScaledPair, Int.cast_sub, Int.cast_mul, Int.cast_natCast]
    rw [h₂, h₁, ih.2, lowDiagonal_moment_succ hn]
    rw [pow_succ]
    field_simp

/-- Same common scaling for every pole: n^n G_n(k). -/
def lowDiagonalWide (n k : ℕ) : ℤ :=
  (n:ℤ)^(n-k) * (lowDiagonalScaledPair n (k-1)).2

theorem lowDiagonalWide_eq {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (lowDiagonalWide n k : ℚ) = (n:ℚ)^n * lowDiagonalG n k := by
  have hn : 0 < n := by omega
  have hn' : (n:ℚ) ≠ 0 := by positivity
  rw [lowDiagonalWide, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    (lowDiagonal_scaledPair_eq hn (k-1)).2, ← mul_assoc, ← pow_add, lowDiagonalG]
  have he : n-k+(k-1)+1 = n := by omega
  rw [show (n:ℚ)^n = (n:ℚ)^(n-k+(k-1))*n by rw [← pow_succ, he]]
  field_simp

def threeBudgetInt (n a b c : ℕ) : ℤ :=
  let h : ℤ := (n:ℤ)-a
  h^2+h*((b:ℤ)+c)+(b:ℤ)^2-(b:ℤ)*c+(c:ℤ)^2

theorem threeBudgetInt_eq (n a b c : ℕ) :
    (threeBudgetInt n a b c : ℚ) = threePoleB ((n:ℚ)-a) b c := by
  simp [threeBudgetInt, threePoleB]

theorem threePoleB_mono {h b c d : ℚ} (hb : b ≤ h) (hc : 0 ≤ c)
    (hcd : c ≤ d) : threePoleB h b c ≤ threePoleB h b d := by
  have h := mul_nonneg (sub_nonneg.mpr hcd) (show 0 ≤ h-b+c+d by linarith)
  unfold threePoleB
  nlinarith only [h]

/-- A shape-independent check of G monotonicity and convexity, using integer
scaled moments.  The lookup vector is constructed only once per check. -/
def threeBoundaryGCheck (n : ℕ) : Bool :=
  let vals := Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i)
  (List.range n).all (fun k =>
    if 1 ≤ k then decide (vals[k+1]! ≤ vals[k]!) else true) &&
  (List.range n).all (fun k =>
    if 1 ≤ k ∧ k+1 < n then
      decide (vals[k+1]! - vals[k+2]! ≤ vals[k]! - vals[k+1]!)
    else true)

/-- One row of the finite (n,a,b) budget comparison, taking the maximal
admissible third arm. -/
def threeBoundaryBudgetRow (n a : ℕ) : Bool :=
  let vals := Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i)
  (List.range a).all (fun b =>
    if 2 ≤ b ∧ a+b+4 ≤ n then
      let c := min (b-1) (n-a-b-3)
      decide (threeBudgetInt n a b c * (vals[b]! - vals[a]!) <
        3*(n:ℤ)*((a:ℤ)-b)*(vals[a]! - vals[n]!))
    else true)


private theorem wide_lookup (n k : ℕ) (hk : k ≤ n) :
    (Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i))[k]! =
      lowDiagonalWide n k := by
  rw [getElem!_pos]
  · exact Array.getElem_ofFn _
  · simpa using Nat.lt_succ_of_le hk

theorem lowDiagonal_mono_of_threeBoundaryGCheck {n : ℕ}
    (h : threeBoundaryGCheck n = true) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    lowDiagonalG n (k+1) ≤ lowDiagonalG n k := by
  have hn : 0 < n := by omega
  have hp : 0 < (n:ℚ)^n := by positivity
  have h₁ := (Bool.and_eq_true_iff.mp h).1
  change (List.range n).all _ = true at h₁
  have he := List.all_eq_true.mp h₁ k (List.mem_range.mpr hkn)
  simp only [ite_eq_left hk, decide_eq_true_eq, wide_lookup n (k+1) (by omega : k+1 ≤ n),
    wide_lookup n k hkn.le] at he
  have hc : (lowDiagonalWide n (k+1):ℚ) ≤ lowDiagonalWide n k := by exact_mod_cast he
  rw [lowDiagonalWide_eq (by omega : 1 ≤ k+1) (by omega : k+1 ≤ n),
    lowDiagonalWide_eq hk hkn.le] at hc
  exact le_of_mul_le_mul_left hc hp

theorem lowDiagonal_convex_of_threeBoundaryGCheck {n : ℕ}
    (h : threeBoundaryGCheck n = true) {k : ℕ} (hk : 1 ≤ k) (hkn : k+1 < n) :
    lowDiagonalG n (k+1)-lowDiagonalG n (k+2) ≤
      lowDiagonalG n k-lowDiagonalG n (k+1) := by
  have hn : 0 < n := by omega
  have hp : 0 < (n:ℚ)^n := by positivity
  have h₂ := (Bool.and_eq_true_iff.mp h).2
  change (List.range n).all _ = true at h₂
  have he := List.all_eq_true.mp h₂ k (List.mem_range.mpr (by omega : k < n))
  simp only [ite_eq_left (And.intro hk hkn), decide_eq_true_eq,
    wide_lookup n (k+1) (by omega : k+1 ≤ n),
    wide_lookup n (k+2) (by omega : k+2 ≤ n),
    wide_lookup n k (by omega : k ≤ n)] at he
  have hc : (lowDiagonalWide n (k+1):ℚ) - lowDiagonalWide n (k+2) ≤
      (lowDiagonalWide n k:ℚ)-lowDiagonalWide n (k+1) := by exact_mod_cast he
  rw [lowDiagonalWide_eq (by omega : 1 ≤ k+1) (by omega : k+1 ≤ n),
    lowDiagonalWide_eq (by omega : 1 ≤ k+2) (by omega : k+2 ≤ n),
    lowDiagonalWide_eq hk (by omega : k ≤ n), ← mul_sub, ← mul_sub] at hc
  exact le_of_mul_le_mul_left hc hp

theorem threeBudget_of_boundaryRow {n a b c : ℕ}
    (h : threeBoundaryBudgetRow n a = true)
    (hmono : lowDiagonalG n a ≤ lowDiagonalG n b)
    (hc : 1 ≤ c) (hcb : c < b) (hba : b < a) (hsum : a+b+c+3 ≤ n) :
    threePoleB ((n:ℚ)-a) b c*(lowDiagonalG n b-lowDiagonalG n a) <
      3*(n:ℚ)*((a:ℚ)-b)*(lowDiagonalG n a-lowDiagonalG n n) := by
  have hb₂ : 2 ≤ b := by omega
  have hab : a+b+4 ≤ n := by omega
  have hcn : c ≤ min (b-1) (n-a-b-3) := by omega
  let d := min (b-1) (n-a-b-3)
  have hd : c ≤ d := hcn
  have ha : a ≤ n := by omega
  have hb : b ≤ n := by omega
  have hn : 0 < n := by omega
  have hp : 0 < (n:ℚ)^n := by positivity
  unfold threeBoundaryBudgetRow at h
  have he := List.all_eq_true.mp h b (List.mem_range.mpr hba)
  simp only [ite_eq_left (And.intro hb₂ hab), decide_eq_true_eq,
    wide_lookup n b hb, wide_lookup n a ha, wide_lookup n n le_rfl] at he
  change threeBudgetInt n a b d * (lowDiagonalWide n b-lowDiagonalWide n a) <
    3*(n:ℤ)*((a:ℤ)-b)*(lowDiagonalWide n a-lowDiagonalWide n n) at he
  have he' : (threeBudgetInt n a b d:ℚ)*((lowDiagonalWide n b:ℚ)-lowDiagonalWide n a) <
    3*(n:ℚ)*((a:ℚ)-b)*((lowDiagonalWide n a:ℚ)-lowDiagonalWide n n) := by
    exact_mod_cast he
  rw [threeBudgetInt_eq, lowDiagonalWide_eq (by omega : 1 ≤ b) hb,
    lowDiagonalWide_eq (by omega : 1 ≤ a) ha,
    lowDiagonalWide_eq (by omega : 1 ≤ n) le_rfl, ← mul_sub, ← mul_sub] at he'
  have hm : threePoleB ((n:ℚ)-a) b d*(lowDiagonalG n b-lowDiagonalG n a) <
    3*(n:ℚ)*((a:ℚ)-b)*(lowDiagonalG n a-lowDiagonalG n n) := by
    apply lt_of_mul_lt_mul_left _ hp.le
    linarith only [he']
  apply lt_of_le_of_lt _ hm
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hmono)
  exact threePoleB_mono (by exact_mod_cast (show b ≤ n-a by omega)) (by positivity)
    (by exact_mod_cast hd)

theorem partition_three_of_boundaryChecks {n : ℕ} (hn : 0 < n)
    (hG : threeBoundaryGCheck n = true)
    (hrows : ∀ a, a < n → threeBoundaryBudgetRow n a = true)
    (p : Nat.Partition n) (hd : (diagonalRows (partitionRows p)).card = 3) :
    photonPolynomial n n < frobeniusScalar (partitionRows p) := by
  apply partition_three_of_budget hn p hd
    (fun _ hk hkn => lowDiagonal_mono_of_threeBoundaryGCheck hG hk hkn)
    (fun _ hk hkn => lowDiagonal_convex_of_threeBoundaryGCheck hG hk hkn)
  intro a b c hc hcb hba hsum
  apply threeBudget_of_boundaryRow (hrows a (by omega)) _ hc hcb hba hsum
  exact sub_nonneg.mp (lowG_nonneg_gap_of_adjacent hba.le
    (fun _ hk hkn => lowDiagonal_mono_of_threeBoundaryGCheck hG (by omega) (by omega)))

end A1C9.VirtualCharacter
