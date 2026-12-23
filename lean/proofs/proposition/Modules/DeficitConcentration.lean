import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

open scoped BigOperators

namespace A1C9.VirtualCharacter

private theorem pairFactorials_ordered (k : ℕ) (a b : ℕ) (ha : a ≤ k)
    (hab : b ≤ a) :
    a.factorial * b.factorial ≤
      (min k (a+b)).factorial * (a+b-k).factorial := by
  induction b generalizing a with
  | zero =>
      simp [min_eq_right ha, Nat.sub_eq_zero_of_le ha]
  | succ b ih =>
      by_cases hk : a = k
      · subst a
        simp
      have ha' : a + 1 ≤ k := by omega
      have h₁ : a.factorial * (b+1).factorial ≤ (a+1).factorial * b.factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        have hm : b+1 ≤ a+1 := by omega
        simpa only [mul_assoc, mul_left_comm, mul_comm] using
          Nat.mul_le_mul_right (a.factorial * b.factorial) hm
      exact h₁.trans (by
        have h₂ := ih (a+1) ha' (by omega)
        rwa [show a+1+b = a+(b+1) by omega] at h₂)

private theorem pairFactorials (k a b : ℕ) (ha : a ≤ k) (hb : b ≤ k) :
    a.factorial * b.factorial ≤ (min k (a+b)).factorial * (a+b-k).factorial := by
  rcases le_total b a with h | h
  · exact pairFactorials_ordered k a b ha h
  · simpa only [Nat.add_comm, Nat.mul_comm] using pairFactorials_ordered k b a hb h

private theorem prefixFactorials {L : Type} (k : ℕ) (f : L → ℕ) (s : Finset L)
    (hcap : ∀ i ∈ s, f i ≤ k) (hs : (∑ i ∈ s, f i) ≤ 2*k+1) :
    (∏ i ∈ s, (f i).factorial) ≤
      (min k (∑ i ∈ s, f i)).factorial *
        (min k ((∑ i ∈ s, f i)-k)).factorial *
          ((∑ i ∈ s, f i)-2*k).factorial := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [Finset.sum_insert hi] at hs ⊢
      rw [Finset.prod_insert hi]
      let x := f i
      let t := ∑ j ∈ s, f j
      have hx : x ≤ k := hcap i (Finset.mem_insert_self _ _)
      have ht : t ≤ 2*k+1 := by omega
      have h := ih (fun j hj => hcap j (Finset.mem_insert_of_mem hj)) ht
      change (∏ j ∈ s, (f j).factorial) ≤
        (min k t).factorial * (min k (t-k)).factorial * (t-2*k).factorial at h
      change x.factorial * (∏ j ∈ s, (f j).factorial) ≤
        (min k (x+t)).factorial * (min k (x+t-k)).factorial * (x+t-2*k).factorial
      refine (Nat.mul_le_mul_left x.factorial h).trans ?_
      by_cases ht₁ : t ≤ k
      · have hxt : x+t ≤ 2*k := by omega
        simp only [min_eq_right ht₁, Nat.sub_eq_zero_of_le (show t ≤ 2*k by omega),
          Nat.sub_eq_zero_of_le ht₁, min_zero, Nat.factorial_zero, mul_one]
        rw [min_eq_right (show x+t-k ≤ k by omega),
          Nat.sub_eq_zero_of_le hxt, Nat.factorial_zero, mul_one]
        exact pairFactorials k x t hx ht₁
      · by_cases ht₂ : t ≤ 2*k
        · have ht' : t-k ≤ k := by omega
          have hxt : k ≤ x+t := by omega
          simp only [min_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge ht₁)), min_eq_right ht',
            Nat.sub_eq_zero_of_le ht₂, Nat.factorial_zero, mul_one, min_eq_left hxt]
          have he : x+(t-k) = x+t-k := by omega
          have he' : x+(t-k)-k = x+t-2*k := by omega
          calc
            _ = k.factorial * (x.factorial * (t-k).factorial) := by ac_rfl
            _ ≤ k.factorial *
              ((min k (x+(t-k))).factorial * (x+(t-k)-k).factorial) :=
              Nat.mul_le_mul_left _ (pairFactorials k x (t-k) hx ht')
            _ = _ := by rw [he', he, mul_assoc]
        · have hzero : x = 0 := by omega
          rw [hzero]
          simp

/-- Concentrate an odd total 2k+1 under the cap k. The residual 1 has factorial 1. -/
theorem oddDeficit_factorial_concentration {L : Type} [Fintype L]
    (k : ℕ) (f : L → ℕ) (hcap : ∀ i, f i ≤ k) (hs : ∑ i, f i = 2*k+1) :
    (∏ i, (f i).factorial) ≤ k.factorial ^ 2 := by
  have h := prefixFactorials k f Finset.univ (fun i _ => hcap i) (le_of_eq hs)
  rw [hs, min_eq_left (show k ≤ 2*k+1 by omega),
    min_eq_left (show k ≤ 2*k+1-k by omega),
    show 2*k+1-2*k = 1 by omega, Nat.factorial_one, mul_one, ← pow_two] at h
  exact h

end A1C9.VirtualCharacter
