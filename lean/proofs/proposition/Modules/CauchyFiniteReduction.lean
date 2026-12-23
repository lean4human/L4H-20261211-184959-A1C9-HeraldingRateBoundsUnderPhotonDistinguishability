import CauchyRowPolynomials
import GeometricDetCoefficient
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Localization.FractionRing

open scoped BigOperators
open Matrix

namespace A1C9.VirtualCharacter

/-- The product of formal geometric sums for all possible cell counts. -/
noncomputable def geometricProduct {d : ℕ} (B : ℕ) : BiPolynomial d :=
  ∏ i : Fin d, ∏ j : Fin d, geometricMatrix B i j

noncomputable def rowVars (d : ℕ) (i : Fin d) : BiPolynomial d :=
  MvPolynomial.X (.inl i)

noncomputable def colVars (d : ℕ) (j : Fin d) : BiPolynomial d :=
  MvPolynomial.X (.inr j)

/-- Vandermonde products with the increasing-column orientation. -/
noncomputable def doubleVandermonde (d : ℕ) : BiPolynomial d :=
  (Matrix.vandermonde (rowVars d)).det * (Matrix.vandermonde (colVars d)).det

theorem polynomial_rowCleared_det (d : ℕ) :
    (rowCleared (rowVars d) (colVars d)).det = doubleVandermonde d := by
  let F := FractionRing (BiPolynomial d)
  let f := algebraMap (BiPolynomial d) F
  have hf : Function.Injective f := IsFractionRing.injective (BiPolynomial d) F
  have hn (j : Fin d) : f (colVars d j) ≠ 0 := by
    exact fun h => MvPolynomial.X_ne_zero (Sum.inr j) (hf (h.trans f.map_zero.symm))
  have hi : Function.Injective (fun j => f (colVars d j)) := by
    intro i j h
    exact Sum.inr.inj (MvPolynomial.X_injective (hf h))
  have hC : f.mapMatrix (rowCleared (rowVars d) (colVars d)) =
      rowCleared (fun i => f (rowVars d i)) (fun j => f (colVars d j)) := by
    ext i j
    simp [rowCleared, RingHom.mapMatrix_apply]
  have hV (x : Fin d → BiPolynomial d) : f.mapMatrix (Matrix.vandermonde x) =
      Matrix.vandermonde (fun i => f (x i)) := by
    ext i j
    simp [RingHom.mapMatrix_apply]
  apply hf
  rw [f.map_det (rowCleared (rowVars d) (colVars d)), hC, doubleVandermonde, map_mul,
    f.map_det (Matrix.vandermonde (rowVars d)), f.map_det (Matrix.vandermonde (colVars d)),
    hV (rowVars d), hV (colVars d)]
  exact det_rowCleared _ _ hn hi

/-- A polynomial error killed by the bounded coefficient extraction. -/
def highRowDegree {d : ℕ} (B : ℕ) (P : BiPolynomial d) : Prop :=
  ∀ a b : Fin d → ℕ, (∀ i, a i ≤ B) → P.coeff (bidegrees a b) = 0

theorem highRowDegree_monomial_mul {d B : ℕ} (i : Fin d) (P : BiPolynomial d) :
    highRowDegree B
      (MvPolynomial.monomial (Finsupp.single (Sum.inl i : Variables d) (B + 1)) 1 * P) := by
  classical
  intro a b ha
  rw [MvPolynomial.coeff_monomial_mul']
  apply ite_eq_right
  intro h
  have hi : B + 1 ≤ a i := by
    simpa only [Finsupp.single_eq_same, bidegrees_inl] using h (Sum.inl i)
  exact (Nat.not_succ_le_self B) (hi.trans (ha i))

/-- Polynomials whose coefficients vanish in the bounded row box form an ideal. -/
noncomputable def rowCutoffIdeal {d : ℕ} (B : ℕ) : Ideal (BiPolynomial d) where
  carrier := {P | highRowDegree B P}
  zero_mem' := by
    intro a b _
    simp
  add_mem' := by
    intro P Q hP hQ a b hab
    rw [AddMonoidAlgebra.coeff_add]
    change P.coeff (bidegrees a b) + Q.coeff (bidegrees a b) = 0
    rw [hP a b hab, hQ a b hab, add_zero]
  smul_mem' := by
    classical
    intro P Q hQ a b hab
    change (P * Q).coeff (bidegrees a b) = 0
    rw [MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro pq hpq
    have hsum : pq.1 + pq.2 = bidegrees a b := Finset.mem_antidiagonal.mp hpq
    let aq : Fin d → ℕ := fun i => pq.2 (.inl i)
    let bq : Fin d → ℕ := fun j => pq.2 (.inr j)
    have he : bidegrees aq bq = pq.2 := by
      ext i
      cases i <;> rfl
    have hle (i : Fin d) : aq i ≤ a i := by
      have h := congrArg (fun e : Variables d →₀ ℕ => e (.inl i)) hsum
      simp only [Finsupp.add_apply, bidegrees_inl] at h
      change pq.2 (.inl i) ≤ a i
      omega
    rw [← he, hQ aq bq (fun i => (hle i).trans (hab i)), mul_zero]

noncomputable def cellVars {d : ℕ} (i j : Fin d) : BiPolynomial d := rowVars d i * colVars d j

private theorem cellVars_pow {d : ℕ} (i j : Fin d) (k : ℕ) :
    cellVars i j ^ k = MvPolynomial.monomial (cellExponent i j k) 1 := by
  simp only [cellVars, rowVars, colVars, cellExponent, mul_pow,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]

theorem geometric_times_denominator {d B : ℕ} (i j : Fin d) :
    geometricMatrix B i j * (1 - cellVars i j) = 1 - cellVars i j ^ (B + 1) := by
  unfold geometricMatrix
  simp_rw [← cellVars_pow]
  rw [Fin.sum_univ_eq_sum_range]
  exact geom_sum_mul_neg _ _

/-- Clearing row denominators in the quotient ring gives the finite
Cauchy identity at every coefficient with row exponents at most B. -/
theorem finiteCauchyError {d : ℕ} (B : ℕ) :
    highRowDegree B (doubleVandermonde d * geometricProduct B -
      (geometricMatrix (d := d) B).det) := by
  classical
  let J := rowCutoffIdeal (d := d) B
  let f := Ideal.Quotient.mk J
  let c := fun i : Fin d => ∏ j : Fin d, f (geometricMatrix B i j)
  let A := rowCleared (rowVars d) (colVars d)
  have hn (i j : Fin d) : f (cellVars i j ^ (B + 1)) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change highRowDegree B (cellVars i j ^ (B + 1))
    simpa only [cellVars, mul_pow, rowVars, MvPolynomial.X_pow_eq_monomial]
      using highRowDegree_monomial_mul (B := B) i (colVars d j ^ (B + 1))
  have hcancel (i j : Fin d) :
      f (geometricMatrix B i j) * f (1 - cellVars i j) = 1 := by
    rw [← map_mul, geometric_times_denominator, map_sub, map_one, hn, sub_zero]
  have hmatrix : Matrix.of (fun i j => c i * f (A i j)) =
      f.mapMatrix (geometricMatrix B) := by
    ext i j
    change c i * f (∏ k ∈ Finset.univ.erase j, (1 - cellVars i k)) =
      f (geometricMatrix B i j)
    unfold c
    rw [map_prod, ← Finset.mul_prod_erase Finset.univ
      (fun k => f (geometricMatrix B i k)) (Finset.mem_univ j), mul_assoc,
      ← Finset.prod_mul_distrib]
    simp only [hcancel, Finset.prod_const_one, mul_one]
  have hdet := congrArg Matrix.det hmatrix
  change (Matrix.of (fun i j => c i * (f.mapMatrix A) i j)).det =
    (f.mapMatrix (geometricMatrix B)).det at hdet
  rw [Matrix.det_mul_column, ← f.map_det (geometricMatrix B)] at hdet
  have hc : (∏ i : Fin d, c i) = f (geometricProduct (d := d) B) := by
    unfold c geometricProduct
    simp only [map_prod]
  have hA : (f.mapMatrix A).det = f (doubleVandermonde d) := by
    rw [← f.map_det]
    exact congrArg f (polynomial_rowCleared_det d)
  rw [hc, hA, ← map_mul, mul_comm (geometricProduct (d := d) B)] at hdet
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hdet

theorem finiteAlternantOrthogonality {d B : ℕ}
    (a b : Fin d → ℕ) (ha : ∀ i, a i ≤ B) (hb : ∀ j, b j ≤ B)
    (hA : StrictAnti a) (hB : StrictAnti b) :
        (doubleVandermonde d * geometricProduct B).coeff (bidegrees a b) =
      if a = b then 1 else 0 := by
  have hh := finiteCauchyError (d := d) B a b ha
  rw [MvPolynomial.coeff_sub] at hh
  rw [sub_eq_zero.mp hh]
  exact coeff_geometricDet_strict a b hb hA hB

end A1C9.VirtualCharacter
