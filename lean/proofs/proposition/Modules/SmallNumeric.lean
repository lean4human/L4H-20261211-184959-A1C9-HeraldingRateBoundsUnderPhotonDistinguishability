import PatternCoverage

open scoped BigOperators Polynomial
open Polynomial

namespace A1C9.VirtualCharacter

/-- Values of the fixed-class polynomial and its negative Euler derivative. -/
def classPair (q : ℚ) (m c : ℕ) : ℚ × ℚ :=
  (((List.range (c+1)).map (fun k =>
    (c.choose k : ℚ) * ((m-k).factorial : ℚ) * (-q)^(m-k))).sum,
  ((List.range (c+1)).map (fun k =>
    -((m-k : ℕ) : ℚ) * ((c.choose k : ℚ) * ((m-k).factorial : ℚ) * (-q)^(m-k)))).sum)

def pairMul (u v : ℚ × ℚ) : ℚ × ℚ :=
  (u.1*v.1, u.1*v.2 + u.2*v.1)

noncomputable def pairEval (q : ℚ) (P : ℚ[X]) : ℚ × ℚ := (P.eval q, -q * P.derivative.eval q)

theorem pairEval_mul (q : ℚ) (P Q : ℚ[X]) :
    pairEval q (P*Q) = pairMul (pairEval q P) (pairEval q Q) := by
  unfold pairEval pairMul
  simp only [eval_mul, derivative_mul, eval_add, Prod.mk.injEq, true_and]
  ring

private theorem range_list_sum (n : ℕ) (f : ℕ → ℚ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  rw [← List.sum_toFinset f List.nodup_range]
  congr 1
  ext i
  simp

theorem classPair_eq (q : ℚ) (m c : ℕ) :
    pairEval q (agreementPolynomial m c) = classPair q m c := by
  unfold pairEval agreementPolynomial classPair
  rw [eval_finsetSum, derivative_sum, eval_finsetSum, Finset.mul_sum]
  simp only [Prod.mk.injEq]
  constructor
  · rw [range_list_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp [nsmul_eq_mul, eval_mul, eval_pow, eval_neg, mul_assoc]
  · rw [range_list_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [nsmul_eq_mul, ← C_eq_natCast, derivative_C_mul, derivative_C_mul, derivative_pow,
      derivative_neg, derivative_X]
    simp only [eval_mul, eval_C, eval_neg, eval_pow, eval_X, eval_one]
    by_cases h : m-k=0
    · simp [h]
    · have he : (-q)^(m-k) = (-q)^(m-k-1)*(-q) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m-k)]
      rw [he]
      ring

/-- Executable fold of the two scalar values. -/
def pairFold (q : ℚ) : List (ℕ × ℕ) → ℚ × ℚ
  | [] => (1,0)
  | (m,c)::xs => pairMul (classPair q m c) (pairFold q xs)

theorem pairFold_eq (q : ℚ) (xs : List (ℕ × ℕ)) :
    pairFold q xs = pairEval q (xs.map (fun x => agreementPolynomial x.1 x.2)).prod := by
  induction xs with
  | nil => simp [pairFold, pairEval]
  | cons x xs ih =>
    rcases x with ⟨m,c⟩
    simp only [pairFold, List.map_cons, List.prod_cons, ← classPair_eq, ih, pairEval_mul]

end A1C9.VirtualCharacter
