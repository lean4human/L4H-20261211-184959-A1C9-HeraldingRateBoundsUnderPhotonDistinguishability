import SmallNumeric
import IdentityMoments

open scoped BigOperators Polynomial Classical
open Polynomial

namespace A1C9.VirtualCharacter

/-- All weakly decreasing lists of positive parts with the specified sum. -/
def profiles : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, cap => (List.range (min cap (n+1))).flatMap fun k =>
      (profiles (n+1-(k+1)) (k+1)).map (fun xs => (k+1)::xs)
  termination_by n _ => n
  decreasing_by omega

theorem mem_profiles (s : List ℕ) (cap : ℕ) (hpos : ∀ m ∈ s, 0 < m)
    (hcap : ∀ m ∈ s, m ≤ cap) (hord : s.Pairwise (· ≥ ·)) :
    s ∈ profiles s.sum cap := by
  induction s generalizing cap with
  | nil => simp [profiles]
  | cons m s ih =>
    have hm : 0 < m := hpos m List.mem_cons_self
    have hle : m ≤ cap := hcap m List.mem_cons_self
    have hor := List.pairwise_cons.mp hord
    have ht := ih m (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) hor.1 hor.2
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have he : ((k+1) :: s).sum = (k+s.sum)+1 := by simp [Nat.add_right_comm]
    rw [he, profiles]
    apply List.mem_flatMap.mpr
    refine ⟨k, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨s, ?_, rfl⟩⟩
    rwa [show (k+s.sum)+1-(k+1) = s.sum by omega]

def profileIdentity (n : ℕ) (s : List ℕ) : ℚ :=
  (pairFold (1/(n : ℚ)) (s.map fun m => (m,m))).2

def profileCollisions (s : List ℕ) : ℕ := (s.map fun m => m.choose 2).sum

def profilePass (n : ℕ) (D β τ : ℚ) (s : List ℕ) : Bool :=
  s.all (· == 1) || decide (profileIdentity n s + β*((2*profileCollisions s : ℕ) : ℚ) + (n : ℚ)*τ ≤ D)

theorem profileIdentity_perm (n : ℕ) {s t : List ℕ} (h : s.Perm t) :
    profileIdentity n s = profileIdentity n t := by
  unfold profileIdentity
  simp only [pairFold_eq, List.map_map]
  exact congrArg (fun Q => (pairEval (1/(n:ℚ)) Q).2) ((h.map (fun m => agreementPolynomial m m)).prod_eq)

theorem profileCollision_perm {s t : List ℕ} (h : s.Perm t) :
    profileCollisions s = profileCollisions t :=
  (h.map (fun (m : ℕ) => m.choose 2)).sum_eq

private theorem identity_agreement {I : Type} [Fintype I] [AddCommGroup I] (a : I → ℕ) :
    A1C9.kernel a a =
      (pairEval (A1C9.inverseSize I)
        (∏ l, agreementPolynomial (labelMultiplicity a l) (labelMultiplicity a l))).2 := by
  have h : A1C9.translated A1C9.addTranslate 0 a = a := by
    funext i
    exact congrArg a (add_zero i)
  nth_rw 2 [← h]
  rw [frozen_translated_kernel_eq_agreement]
  simp only [labelAgreement_zero, pairEval]

variable {I : Type} [Fintype I] [AddCommGroup I]

noncomputable def wordProfile (a : I → ℕ) : List ℕ :=
  ((Finset.univ : Finset ↥(usedLabels a)).toList.map (labelMultiplicity a)).mergeSort (fun a b => decide (b ≤ a))

omit [AddCommGroup I] in
private theorem wordProfile_perm (a : I → ℕ) :
    (wordProfile a).Perm ((Finset.univ : Finset ↥(usedLabels a)).toList.map (labelMultiplicity a)) := by
  unfold wordProfile
  apply List.mergeSort_perm

omit [AddCommGroup I] in
theorem wordProfile_sum (a : I → ℕ) : (wordProfile a).sum = Fintype.card I := by
  rw [(wordProfile_perm a).sum_eq, ← List.sum_toFinset _ (Finset.nodup_toList _),
    Finset.toList_toFinset, labelMultiplicity_sum]

omit [AddCommGroup I] in
private theorem multiplicity_positive (a : I → ℕ) (l : ↥(usedLabels a)) :
    0 < labelMultiplicity a l := by
  classical
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp l.property
  unfold labelMultiplicity labelSites
  apply Finset.card_pos.mpr
  refine ⟨i, ?_⟩
  rw [@Finset.mem_filter I (fun t => usedWord a t = l) (fun _ => Classical.propDecidable _)]
  exact ⟨Finset.mem_univ _, Subtype.ext hi⟩

omit [AddCommGroup I] in
theorem wordProfile_mem (a : I → ℕ) : wordProfile a ∈ profiles (Fintype.card I) (Fintype.card I) := by
  nth_rw 1 [← wordProfile_sum a]
  apply mem_profiles
  · intro m hm
    rw [(wordProfile_perm a).mem_iff, List.mem_map] at hm
    obtain ⟨l, _, rfl⟩ := hm
    exact multiplicity_positive a l
  · intro m hm
    rw [(wordProfile_perm a).mem_iff, List.mem_map] at hm
    obtain ⟨l, _, rfl⟩ := hm
    exact Finset.card_le_univ _
  · unfold wordProfile
    simpa only [decide_eq_true_eq] using
      List.pairwise_mergeSort (le := fun (a b : ℕ) => decide (b ≤ a))
        (by intro a b c h₁ h₂; simpa only [decide_eq_true_eq] using
          (le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁) : c ≤ a))
        (by intro a b; simpa only [Bool.or_eq_true, decide_eq_true_eq] using le_total b a) _

theorem wordProfile_identity (a : I → ℕ) :
    profileIdentity (Fintype.card I) (wordProfile a) = A1C9.kernel a a := by
  rw [profileIdentity_perm _ (wordProfile_perm a), identity_agreement]
  unfold profileIdentity
  simp only [pairFold_eq, List.map_map]
  rw [← List.prod_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rfl

omit [AddCommGroup I] in
theorem wordProfile_collision (a : I → ℕ) :
    profileCollisions (wordProfile a) = collisionCount a := by
  rw [profileCollision_perm (wordProfile_perm a)]
  unfold profileCollisions collisionCount
  rw [List.map_map, ← List.sum_toFinset _ (Finset.nodup_toList _), Finset.toList_toFinset]
  rfl

end A1C9.VirtualCharacter
