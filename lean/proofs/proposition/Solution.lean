import Target
import SmallFourCases
import ProfileUpperCases

open scoped BigOperators Classical
open A1C9 A1C9.VirtualCharacter

private theorem frozen_iff_protocol :
    wishpool_target_prop ↔
      (∀ n p d : ℕ, 2 < n + 1 → Nat.Prime p → 0 < d → n + 1 = p ^ d →
        Protocol (fun g i : Fin (n + 1) => i + g)) ∧
      (∀ d : ℕ, 2 ≤ d → Protocol (fun g i : Fin d → Fin 2 => fun j => i j + g j)) := by
  classical
  rfl

private theorem frozen_target_iff_pure :
    wishpool_target_prop ↔
      (∀ n p d : ℕ, 2 < n+1 → Nat.Prime p → 0 < d → n+1 = p^d →
        A1C9.PureBounds (fun g i : Fin (n+1) => i+g)) ∧
      (∀ d : ℕ, 2 ≤ d →
        A1C9.PureBounds (fun g i : Fin d → Fin 2 => fun j => i j+g j)) := by
  rw [frozen_iff_protocol]
  constructor
  · intro h
    exact ⟨fun n p d hn hp hd he => (h.1 n p d hn hp hd he).1,
      fun d hd => (h.2 d hd).1⟩
  · intro h
    constructor
    · intro n p d hn hp hd he
      let _ : NeZero (n+1) := ⟨by omega⟩
      exact A1C9.protocol_of_pure (h.1 n p d hn hp hd he)
        ((frozen_idealRate_positive (I := Fin (n+1)) (by simpa using hn)).le)
    · intro d hd
      apply A1C9.protocol_of_pure (h.2 d hd)
      apply LT.lt.le
      apply frozen_idealRate_positive
      simp only [Fintype.card_fun, Fintype.card_fin]
      have h := Nat.pow_le_pow_right (show 0 < (2:ℕ) by omega) hd
      omega

private theorem frozen_of_upper
    (hC : ∀ n p d : ℕ, 2 < n + 1 → Nat.Prime p → 0 < d → n + 1 = p ^ d →
      ∀ a ds : Fin (n + 1) → ℕ, Function.Injective ds → (∀ i, ds i ≠ 0) →
        symmetrizedRate (fun g i : Fin (n + 1) => i + g) a ≤
          symmetrizedRate (fun g i : Fin (n + 1) => i + g) ds)
    (hH : ∀ d : ℕ, 2 ≤ d →
      ∀ a ds : (Fin d → Fin 2) → ℕ, Function.Injective ds → (∀ i, ds i ≠ 0) →
        symmetrizedRate (fun g i : Fin d → Fin 2 => fun j => i j + g j) a ≤
          symmetrizedRate (fun g i : Fin d → Fin 2 => fun j => i j + g j) ds) :
    wishpool_target_prop := by
  apply frozen_target_iff_pure.mpr
  constructor
  · intro n p d hn hp hd he a ds hds hd0
    let _ : NeZero (n + 1) := ⟨by omega⟩
    exact ⟨frozen_pure_lower (I := Fin (n + 1)) (by simpa using hn) a,
      hC n p d hn hp hd he a ds hds hd0⟩
  · intro d hd a ds hds hd0
    have hc : 2 < Fintype.card (Fin d → Fin 2) := by
      simp only [Fintype.card_fun, Fintype.card_fin]
      have h := Nat.pow_le_pow_right (show 0 < (2 : ℕ) by omega) hd
      omega
    exact ⟨frozen_pure_lower hc a, hH d hd a ds hds hd0⟩

private theorem frozen_of_small_upper
    (hC : ∀ n p d : ℕ, 2 < n+1 → n+1 < 9 → Nat.Prime p → 0 < d → n+1 = p^d →
      ∀ a ds : Fin (n+1) → ℕ, Function.Injective ds → (∀ i, ds i ≠ 0) →
        symmetrizedRate (fun g i : Fin (n+1) => i+g) a ≤
          symmetrizedRate (fun g i : Fin (n+1) => i+g) ds)
    (hH : ∀ d : ℕ, 2 ≤ d → 2^d < 9 →
      ∀ a ds : (Fin d → Fin 2) → ℕ, Function.Injective ds → (∀ i, ds i ≠ 0) →
        symmetrizedRate (fun g i : Fin d → Fin 2 => fun j => i j+g j) a ≤
          symmetrizedRate (fun g i : Fin d → Fin 2 => fun j => i j+g j) ds) :
    wishpool_target_prop := by
  apply frozen_of_upper
  · intro n p d hn hp hd he a ds hds hd0
    by_cases h : n+1 < 9
    · exact hC n p d hn h hp hd he a ds hds hd0
    · let _ : NeZero (n+1) := ⟨by omega⟩
      apply frozen_pure_upper_ge_nine a ds hds
      simpa using (show 9 ≤ n+1 by omega)
  · intro d hd a ds hds hd0
    by_cases h : 2^d < 9
    · exact hH d hd h a ds hds hd0
    · apply frozen_pure_upper_ge_nine a ds hds
      simpa only [Fintype.card_fun, Fintype.card_fin] using (show 9 ≤ 2^d by omega)

private theorem primePower_small_classify :
    ∀ m p d : Fin 9, 2 < m.val → Nat.Prime p.val → 0 < d.val → m.val = p.val ^ d.val →
      m.val = 3 ∨ m.val = 4 ∨ m.val = 5 ∨ m.val = 7 ∨ m.val = 8 := by decide +kernel

private theorem cyclic_small_classify (m p d : ℕ) (hm : 2 < m) (hb : m < 9)
    (hp : Nat.Prime p) (hd : 0 < d) (he : m = p^d) :
    m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 7 ∨ m = 8 := by
  have hp2 := hp.two_le
  have hp9 : p < 9 := by
    have hh : p^1 ≤ p^d := Nat.pow_le_pow_right (by omega) (by omega)
    rw [pow_one, ← he] at hh
    omega
  have hd9 : d < 9 := by
    by_contra! hh
    have hh' : 2^9 ≤ p^d :=
      (Nat.pow_le_pow_right (by decide) hh).trans (Nat.pow_le_pow_left hp2 _)
    rw [← he] at hh'
    omega
  exact primePower_small_classify ⟨m,hb⟩ ⟨p,hp9⟩ ⟨d,hd9⟩ hm hp hd he

private theorem bit_small_classify (d : ℕ) (hd : 2 ≤ d) (hb : 2^d < 9) : d = 2 ∨ d = 3 := by
  have hh : d < 4 := by
    by_contra! h
    have h' : 2^4 ≤ 2^d := Nat.pow_le_pow_right (by decide) h
    omega
  omega

theorem wishpool_solution : wishpool_target_prop := by
  apply frozen_of_small_upper
  · intro n p d hn hb hp hd he a ds hds _
    rcases cyclic_small_classify (n+1) p d hn hb hp hd he with h | h | h | h | h
    · have hn' : n = 2 := by omega
      subst n
      change symmetrizedRate addTranslate a ≤ symmetrizedRate addTranslate ds
      rw [frozen_distinct_rate ds hds]
      norm_num [inverseSize]
      exact cyclicThreeRate a
    · have hn' : n = 3 := by omega
      subst n
      change symmetrizedRate addTranslate a ≤ symmetrizedRate addTranslate ds
      rw [frozen_distinct_rate ds hds]
      norm_num [inverseSize]
      exact cyclicFourRate a
    · have hn' : n = 4 := by omega
      subst n
      change symmetrizedRate addTranslate a ≤ symmetrizedRate addTranslate ds
      rw [frozen_distinct_rate ds hds]
      norm_num [inverseSize]
      exact cyclicFiveRate a
    · have hn' : n = 6 := by omega
      subst n
      exact upper_seven_eight a ds hds (Or.inl (Fintype.card_fin 7))
    · have hn' : n = 7 := by omega
      subst n
      exact upper_seven_eight a ds hds (Or.inr (Fintype.card_fin 8))
  · intro d hd hb a ds hds _
    rcases bit_small_classify d hd hb with rfl | rfl
    · change symmetrizedRate addTranslate a ≤ symmetrizedRate addTranslate ds
      rw [frozen_distinct_rate ds hds]
      norm_num [inverseSize, Fintype.card_fun]
      exact bitFourRate a
    · exact upper_seven_eight a ds hds (Or.inr (by decide))

