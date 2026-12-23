import SupportedCharacter
import CharacterCompleteness

open scoped BigOperators Classical Matrix Polynomial

namespace A1C9.VirtualCharacter

/-- Jacobi–Trudi orientation, using increasing column offsets. -/
noncomputable def determinantCharacter (n : ℕ) {d : ℕ} (rows : RowIndex d → ℕ) :
    Equiv.Perm (Fin n) → ℂ :=
  ∑ σ : Equiv.Perm (RowIndex d), (((Equiv.Perm.sign σ : ℤ) : ℂ) •
    youngPermutationCharacter (n := n) (fun i => hookIndex rows i (σ i)))

theorem determinantCharacter_eq_signed_virtual (n : ℕ) {d : ℕ} (rows : RowIndex d → ℕ) :
    determinantCharacter n rows =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (RowIndex d)) : ℤ) : ℂ) •
        virtualCharacter n rows := by
  classical
  let r : Equiv.Perm (RowIndex d) := Fin.revPerm
  unfold determinantCharacter virtualCharacter
  rw [Finset.smul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft r)
  intro σ
  rw [smul_smul]
  have e : (fun i => hookIndex rows i (σ i)) = virtualMargins rows (r * σ) := by
    funext i
    have hi := i.isLt
    have hj := (σ i).isLt
    simp [hookIndex, virtualMargins, shiftedRows, r, Fin.val_rev]
    omega
  rw [e]
  congr 1
  have hsign :
      Equiv.Perm.sign r * Equiv.Perm.sign (r * σ) = Equiv.Perm.sign σ := by
    rw [Equiv.Perm.sign_mul, ← mul_assoc, Int.units_mul_self, one_mul]
  change ((Equiv.Perm.sign σ : ℤ) : ℂ) =
    ((Equiv.Perm.sign r : ℤ) : ℂ) * ((Equiv.Perm.sign (r * σ) : ℤ) : ℂ)
  simpa only [Units.val_mul, Int.cast_mul] using
    (congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ)) hsign).symm

theorem determinantCharacter_pair {n d : ℕ} {rows cols : RowIndex d → ℕ}
    (hrows : Antitone rows) (hcols : Antitone cols)
    (hn : ∑ i, rows i = n) (hc : ∑ i, cols i = n) :
    charPair (determinantCharacter n rows) (determinantCharacter n cols) =
      if rows = cols then 1 else 0 := by
  rw [determinantCharacter_eq_signed_virtual, determinantCharacter_eq_signed_virtual,
    charPair_smul_left, charPair_smul_right, ← mul_assoc]
  have h : (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (RowIndex d)) : ℤ) : ℂ) *
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (RowIndex d)) : ℤ) : ℂ)) = 1 := by
    simpa only [Units.val_mul, Int.cast_mul, Units.val_one, Int.cast_one] using
      congrArg (fun u : ℤˣ => ((u : ℤ) : ℂ))
        (Int.units_mul_self (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (RowIndex d))))
  rw [h, one_mul, virtualCharacter_pair hrows hcols hn hc]

private theorem sum_hookMargins {n d : ℕ} (rows : RowIndex d → ℕ)
    (hn : ∑ i, rows i = n) (σ : Equiv.Perm (RowIndex d)) :
    (∑ i, hookIndex rows i (σ i)) = (n : ℤ) := by
  simp only [hookIndex, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [Equiv.sum_comp σ (fun i : RowIndex d => (i.val : ℤ)), sub_add_cancel,
    ← Nat.cast_sum, hn]

private theorem det_prefix_coeff_row_expansion {d : ℕ} (rows : RowIndex d → ℕ) (k : ℕ) :
    ((prefixMatrix rows).det.coeff k : ℂ) =
      ∑ σ : Equiv.Perm (RowIndex d), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((∏ i, factorialPrefix (hookIndex rows i (σ i))).coeff k : ℂ) := by
  classical
  rw [← Matrix.det_transpose (prefixMatrix rows), Matrix.det_apply']
  simp only [Polynomial.finsetSum_coeff, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro σ _
  have he :
      (((Equiv.Perm.sign σ : ℤ) : ℚ[X]) *
          ∏ i, (prefixMatrix rows)ᵀ (σ i) i).coeff k =
      ((Equiv.Perm.sign σ : ℤ) : ℚ) *
        (∏ i, factorialPrefix (hookIndex rows i (σ i))).coeff k := by
    rw [← Polynomial.C_eq_intCast, Polynomial.coeff_C_mul]
    rfl
  simp only [he, Rat.cast_mul, Rat.cast_intCast]

/-- Concrete subgroup trace for the signed determinant character on any support. -/
theorem sum_supported_determinantCharacter {n d : ℕ} (rows : RowIndex d → ℕ)
    (hn : ∑ i, rows i = n) (s : Finset (Fin n)) :
    (∑ σ : supportedPermutations s, determinantCharacter n rows σ.val) =
      (s.card.factorial : ℂ) * ((n - s.card).factorial : ℂ) *
        ((prefixMatrix rows).det.coeff (n - s.card) : ℂ) := by
  classical
  unfold determinantCharacter
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm, det_prefix_coeff_row_expansion, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum, sum_supported_youngCharacter_eq _ (sum_hookMargins rows hn σ) s]
  ring

/-- Identity character value from the empty supported subgroup. -/
theorem determinantCharacter_one {n d : ℕ} (rows : RowIndex d → ℕ)
    (hn : ∑ i, rows i = n) :
    determinantCharacter n rows 1 =
      (n.factorial : ℂ) * ((prefixMatrix rows).det.coeff n : ℂ) := by
  classical
  have h1 (σ : supportedPermutations (∅ : Finset (Fin n))) : σ.val = 1 := by
    apply Equiv.ext
    intro i
    change σ.val i = i
    exact σ.property i (Finset.notMem_empty i)
  let _ : Unique (supportedPermutations (∅ : Finset (Fin n))) :=
    ⟨⟨1⟩, fun σ => Subtype.ext (h1 σ)⟩
  have h := sum_supported_determinantCharacter rows hn (∅ : Finset (Fin n))
  simpa only [Fintype.sum_unique, Finset.card_empty, Nat.factorial_zero, Nat.cast_one,
    one_mul, Nat.sub_zero, h1] using h

/-- The central weighted trace of this virtual character, normalized by its
identity value, is the exact scalar already used by the falling determinant. -/
theorem normalized_determinantCharacter_eq_fallingDetScalar {n d : ℕ}
    (rows : RowIndex d → ℕ) (hn : ∑ i, rows i = n) :
    ((∑ σ : Equiv.Perm (Fin n), (A1C9.permutationWeight σ : ℂ) *
        determinantCharacter n rows σ) / determinantCharacter n rows 1) =
      (fallingDetScalar rows : ℂ) := by
  classical
  rw [← subgroupTraceScalar_eq_fallingDetScalar, weightedTrace_eq_supportTrace,
    determinantCharacter_one rows hn]
  let t (m : ℕ) : ℂ := (m.factorial : ℂ) * ((n - m).factorial : ℂ) *
        ((prefixMatrix rows).det.coeff (n - m) : ℂ)
  simp_rw [sum_supported_determinantCharacter rows hn, Fintype.card_fin]
  change (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    (subgroupCoefficient n s.card : ℂ) * t s.card) / _ = _
  have hcard :
      (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        (subgroupCoefficient n s.card : ℂ) * t s.card) =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℂ) * ((subgroupCoefficient n m : ℂ) * t m) := by
    have h : ∀ s ∈ (Finset.univ : Finset (Fin n)).powerset,
        s.card ∈ Finset.range (n + 1) := fun s _ =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ s))
    rw [← Finset.sum_fiberwise_of_maps_to' h (fun m => (subgroupCoefficient n m : ℂ) * t m)]
    apply Finset.sum_congr rfl
    intro m _
    rw [Finset.sum_const, nsmul_eq_mul]
    have he : ((Finset.univ : Finset (Fin n)).powerset.filter fun s => s.card = m) =
        (Finset.univ : Finset (Fin n)).powersetCard m := by
      ext s
      simp [Finset.mem_powersetCard]
    rw [he, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hcard, Finset.sum_div]
  unfold subgroupTraceScalar
  simp only [hn, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro m _
  have hf : (n.descFactorial m : ℂ) = (m.factorial : ℂ) * (n.choose m : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n m
  simp only [subgroupCoefficient, t, Rat.cast_div, Rat.cast_pow, Rat.cast_mul,
    Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, hf]
  ring

end A1C9.VirtualCharacter
