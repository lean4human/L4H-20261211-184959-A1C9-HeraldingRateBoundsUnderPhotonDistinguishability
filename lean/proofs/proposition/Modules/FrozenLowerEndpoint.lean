import FrozenOrbitTransport
import GroupComplete

open scoped InnerProductSpace Classical ComplexConjugate

namespace A1C9.VirtualCharacter

open A1C9

/-- Exact remaining spectral identification, expressed on the real
eigenvalues of the self-adjoint frozen word operator. -/
def WordSpectralIdentification (I : Type) [Fintype I] : Prop :=
  ∀ q (lam : ℝ), (frozenCentral (wordRep (I := I) q)).HasEigenvalue (lam : ℂ) →
    ∃ p : Nat.Partition (Fintype.card I), lam = (frobeniusScalar (partitionRows p) : ℝ)

theorem lower_re_inner_of_eigenvalues
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (hT : T.IsSymmetric) (c : ℝ)
    (h : ∀ lam : ℝ, T.HasEigenvalue (lam : ℂ) → c ≤ lam) (x : V) :
    c * ‖x‖ ^ 2 ≤ (⟪x, T x⟫_ℂ).re := by
  classical
  let n := Module.finrank ℂ V
  let B := hT.eigenvectorBasis (n := n) rfl
  let lam := hT.eigenvalues (n := n) rfl
  have hdiag (i : Fin n) : ⟪B i, T x⟫_ℂ = (lam i : ℂ) * ⟪B i, x⟫_ℂ := by
    rw [← hT (B i) x]
    change ⟪T (B i), x⟫_ℂ = _
    rw [hT.apply_eigenvectorBasis rfl i, inner_smul_left]
    change conj (lam i : ℂ) * ⟪B i, x⟫_ℂ = _
    rw [Complex.conj_ofReal]
  have hpoint (i : Fin n) :
      (⟪x, B i⟫_ℂ * ⟪B i, T x⟫_ℂ).re = lam i * ‖⟪B i, x⟫_ℂ‖ ^ 2 := by
    rw [hdiag, ← inner_conj_symm x (B i)]
    change (conj ⟪B i, x⟫_ℂ * ((lam i : ℂ) * ⟪B i, x⟫_ℂ)).re = _
    rw [show conj ⟪B i, x⟫_ℂ * ((lam i : ℂ) * ⟪B i, x⟫_ℂ) =
      (lam i : ℂ) * (⟪B i, x⟫_ℂ * conj ⟪B i, x⟫_ℂ) by ring,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
  calc
    c * ‖x‖ ^ 2 = ∑ i, c * ‖⟪B i, x⟫_ℂ‖ ^ 2 := by
      rw [← B.sum_sq_norm_inner_right x, Finset.mul_sum]
    _ ≤ ∑ i, lam i * ‖⟪B i, x⟫_ℂ‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
        (h (lam i) (hT.hasEigenvalue_eigenvalues rfl i)) (sq_nonneg _)
    _ = (⟪x, T x⟫_ℂ).re := by
      rw [← B.sum_inner_mul_inner x (T x)]
      change _ = Complex.reCLM (∑ i, ⟪x, B i⟫_ℂ * ⟪B i, T x⟫_ℂ)
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => (hpoint i).symm

theorem frozen_pure_lower_of_spectrum {I : Type} [Fintype I] [AddCommGroup I]
    (hn : 2 < Fintype.card I) (hs : WordSpectralIdentification I)
    (a : I → ℕ) : idealRate (addTranslate : I → I → I) ≤ symmetrizedRate addTranslate a := by
  let c : ℚ := idealRate (addTranslate : I → I → I)
  have hc : c = photonPolynomial (Fintype.card I) (Fintype.card I) :=
    idealRate_eq_photonPolynomial
  have hspec (q : ℕ) (lam : ℝ)
      (hlam : (frozenCentral (wordRep (I := I) q)).HasEigenvalue (lam : ℂ)) :
      (c : ℝ) ≤ lam := by
    obtain ⟨p, hp⟩ := hs q lam hlam
    have hl : c ≤ frobeniusScalar (partitionRows p) := by
      rw [hc]
      exact partition_lower_complete (Fintype.card I) hn p
    rw [hp]
    exact Rat.cast_le.mpr hl
  exact le_literal_symmetrizedRate_of_word_bound a c (fun q x =>
    lower_re_inner_of_eigenvalues (frozenCentral (wordRep (I := I) q))
      (frozenCentral_wordRep_symmetric q) (c : ℝ) (hspec q) x)

end A1C9.VirtualCharacter
