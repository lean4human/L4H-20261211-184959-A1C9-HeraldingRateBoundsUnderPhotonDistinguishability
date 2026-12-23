import PermutationCharacter

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

variable {n d : ℕ}

def shiftedRows (rows : Fin d → ℕ) (i : Fin d) : ℕ :=
  rows i + (d - 1 - i.val)

def virtualMargins (rows : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) (i : Fin d) : ℤ :=
  (shiftedRows rows i : ℤ) - (σ i).val

/-- Reversing the column labels restores the usual Jacobi–Trudi orientation.
The character with increasing powers differs by the sign of that reversal. -/
noncomputable def virtualCharacter (n : ℕ) (rows : Fin d → ℕ) :
    Equiv.Perm (Fin n) → ℂ :=
  ∑ σ : Equiv.Perm (Fin d), (((Equiv.Perm.sign σ : ℤ) : ℂ) •
    youngPermutationCharacter (n := n) (virtualMargins rows σ))

theorem shiftedRows_injective : Function.Injective (shiftedRows (d := d)) := by
  intro a b h
  funext i
  have hi := congrFun h i
  simp only [shiftedRows] at hi
  omega

theorem shiftedRows_strictAnti {rows : Fin d → ℕ} (h : Antitone rows) :
    StrictAnti (shiftedRows rows) := by
  intro i j hij
  have h₁ := h hij.le
  have h₂ : i.val < j.val := hij
  have hi := i.isLt
  have hj := j.isLt
  simp only [shiftedRows]
  omega

private theorem sum_virtualMargins (rows : Fin d → ℕ) (σ : Equiv.Perm (Fin d)) :
    (∑ i, virtualMargins rows σ i) = ((∑ i, rows i) : ℤ) := by
  have hrev (i : Fin d) : d - 1 - i.val = i.rev.val := by
    rw [Fin.val_rev]
    omega
  simp only [virtualMargins, shiftedRows, hrev, Nat.cast_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  rw [Equiv.sum_comp σ (fun i : Fin d => (i.val : ℤ))]
  rw [show (∑ i : Fin d, (i.rev.val : ℤ)) = ∑ i : Fin d, (i.val : ℤ) from
    Equiv.sum_comp Fin.revPerm (fun i : Fin d => (i.val : ℤ))]
  ring

private theorem charPair_smul_sum_smul_sum {H J K : Type*}
    [Group H] [Fintype H] [Fintype J] [Fintype K]
    (s : J → ℂ) (t : K → ℂ) (f : J → H → ℂ) (g : K → H → ℂ) :
    charPair (∑ i, s i • f i) (∑ j, t j • g j) =
      ∑ i, ∑ j, (s i * t j) * charPair (f i) (g j) := by
  classical
  simp only [charPair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ h : H, ∑ i : J, ∑ j : K,
        (Fintype.card H : ℂ)⁻¹ * (s i * f i h * (t j * g j h⁻¹)) := by
      apply Finset.sum_congr rfl
      intro h _
      exact Finset.sum_comm
    _ = ∑ i : J, ∑ h : H, ∑ j : K,
        (Fintype.card H : ℂ)⁻¹ * (s i * f i h * (t j * g j h⁻¹)) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro h _
      ring

private theorem virtual_pair_term {B : ℕ} (hBn : n ≤ B)
    (rows cols : Fin d → ℕ) (hn : ∑ i, rows i = n)
    (σ τ : Equiv.Perm (Fin d)) :
    charPair (youngPermutationCharacter (n := n) (virtualMargins rows σ))
      (youngPermutationCharacter (n := n) (virtualMargins cols τ)) =
    if bidegrees (fun i => staircase (σ i)) (fun j => staircase (τ j)) ≤
        bidegrees (shiftedRows rows) (shiftedRows cols) then
      ((geometricProduct B).coeff
        (bidegrees (shiftedRows rows) (shiftedRows cols) -
          bidegrees (fun i => staircase (σ i)) (fun j => staircase (τ j)))
        : ℂ)
    else 0 := by
  classical
  have hc :
      (bidegrees (fun i => staircase (σ i)) (fun j => staircase (τ j)) ≤
        bidegrees (shiftedRows rows) (shiftedRows cols)) ↔
      (∀ i, 0 ≤ virtualMargins rows σ i) ∧ (∀ j, 0 ≤ virtualMargins cols τ j) := by
    constructor
    · intro h
      constructor
      · intro i
        have hi := h (Sum.inl i)
        simp only [bidegrees_inl, staircase] at hi
        simp only [virtualMargins]; omega
      · intro j
        have hj := h (Sum.inr j)
        simp only [bidegrees_inr, staircase] at hj
        simp only [virtualMargins]; omega
    · rintro ⟨h, k⟩ v
      cases v with
      | inl i =>
        have hi := h i
        simp only [bidegrees_inl, staircase, virtualMargins] at hi ⊢
        omega
      | inr j =>
        have hj := k j
        simp only [bidegrees_inr, staircase, virtualMargins] at hj ⊢
        omega
  by_cases h₁ : ∀ i, 0 ≤ virtualMargins rows σ i
  · by_cases h₂ : ∀ j, 0 ≤ virtualMargins cols τ j
    · rw [ite_eq_left (hc.mpr ⟨h₁, h₂⟩)]
      rw [youngPermutationCharacter, ite_eq_left h₁, youngPermutationCharacter, ite_eq_left h₂]
      have hsum : ∑ i, (virtualMargins rows σ i).toNat = n := by
        have hZ : (∑ i, virtualMargins rows σ i) = ((∑ i, rows i : ℕ) : ℤ) :=
          by simpa only [Nat.cast_sum] using sum_virtualMargins rows σ
        rw [hn] at hZ
        exact_mod_cast (show ((∑ i, (virtualMargins rows σ i).toNat : ℕ) : ℤ) =
          (n : ℤ) from by
            push_cast
            simp only [Int.toNat_of_nonneg (h₁ _)]
            exact hZ)
      rw [charPair_content_eq_coefficient _ _ hsum hBn]
      congr 2
      ext v
      cases v <;> simp [virtualMargins, staircase]
    · rw [ite_eq_right (fun h => h₂ (hc.mp h).2)]
      simp [youngPermutationCharacter, h₂, charPair]
  · rw [ite_eq_right (fun h => h₁ (hc.mp h).1)]
    simp [youngPermutationCharacter, h₁, charPair]

/-- Orthogonality on the actual permutation-character pairing, before
converting the integer virtual characters to irreducible ones. -/
theorem virtualCharacter_pair {rows cols : Fin d → ℕ} (hrows : Antitone rows)
    (hcols : Antitone cols) (hrow : ∑ i, rows i = n) (hcol : ∑ i, cols i = n) :
    charPair (virtualCharacter n rows) (virtualCharacter n cols) =
      if rows = cols then 1 else 0 := by
  classical
  have ha (i : Fin d) : shiftedRows rows i ≤ n + d := by
    have h₁ : rows i ≤ n := by
      rw [← hrow]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (rows j)) (Finset.mem_univ i)
    simp only [shiftedRows]
    omega
  have hb (i : Fin d) : shiftedRows cols i ≤ n + d := by
    have h₁ : cols i ≤ n := by
      rw [← hcol]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (cols j)) (Finset.mem_univ i)
    simp only [shiftedRows]
    omega
  unfold virtualCharacter
  rw [charPair_smul_sum_smul_sum]
  simp_rw [virtual_pair_term (Nat.le_add_right n d) rows cols hrow,
    mul_ite, mul_zero, ← Int.cast_mul]
  have h := alternatingContingency_delta (B := n + d) (shiftedRows rows) (shiftedRows cols)
    ha hb (shiftedRows_strictAnti hrows) (shiftedRows_strictAnti hcols)
  have h' := congrArg (fun x : ℤ => (x : ℂ)) h
  simpa only [Int.cast_sum, Int.cast_ite, Int.cast_one, Int.cast_zero,
    shiftedRows_injective.eq_iff] using h'

end A1C9.VirtualCharacter
