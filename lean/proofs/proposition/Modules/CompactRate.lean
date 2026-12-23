import SmallNumeric

open scoped BigOperators Polynomial
open Polynomial

namespace A1C9.VirtualCharacter


def labelCount {n : ℕ} (a : Fin n → ℕ) (l : ℕ) : ℕ :=
  (List.ofFn fun i => if a i = l then 1 else 0).sum

def agreeCount {n : ℕ} (a : Fin n → ℕ) (T : Fin n → Fin n → Fin n) (g : Fin n) (l : ℕ) : ℕ :=
  (List.ofFn fun i => if a i = l ∧ a (T g i) = l then 1 else 0).sum

def fixedWord {n : ℕ} (a : Fin n → ℕ) (T : Fin n → Fin n → Fin n) (g : Fin n) : Bool :=
  (List.ofFn fun i => decide (a (T g i) = a i)).all id

def compactKernel {n : ℕ} (a : Fin n → ℕ) (T : Fin n → Fin n → Fin n) (g : Fin n) : ℚ :=
  (pairFold (1/(n : ℚ)) (((List.ofFn a).dedup).map fun l =>
    (labelCount a l, agreeCount a T g l))).2

def compactOrbitSum {n : ℕ} (a : Fin n → ℕ) (T : Fin n → Fin n → Fin n) : ℚ :=
  (List.ofFn fun g => compactKernel a T g).sum

def compactStabilizer {n : ℕ} (a : Fin n → ℕ) (T : Fin n → Fin n → Fin n) : ℕ :=
  (List.ofFn fun g => if fixedWord a T g then 1 else 0).sum

private theorem patternLabels_eq (n : ℕ) (a : Fin n → ℕ) :
    ((List.ofFn a).dedup).toFinset = usedLabels a := by
  classical
  ext i
  simp [usedLabels, List.mem_ofFn]

theorem compactLabelCount_eq (n : ℕ) (a : Fin n → ℕ) (l : ↥(usedLabels a)) :
    labelCount a l.val = labelMultiplicity a l := by
  classical
  unfold labelCount
  rw [List.sum_ofFn, Finset.sum_boole]
  unfold labelMultiplicity labelSites
  apply congrArg Finset.card
  ext i
  constructor
  · intro hi
    have h : a i = l.val := (Finset.mem_filter.mp hi).2
    rw [@Finset.mem_filter (Fin n) (fun i => usedWord a i = l)
      (fun _ => Classical.propDecidable _)]
    exact ⟨Finset.mem_univ _, Subtype.ext h⟩
  · intro hi
    rw [@Finset.mem_filter (Fin n) (fun i => usedWord a i = l)
      (fun _ => Classical.propDecidable _)] at hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, congrArg Subtype.val hi.2⟩

variable {n : ℕ} [AddCommGroup (Fin n)]

theorem compactAgreeCount_eq (a : Fin n → ℕ) (g : Fin n) (l : ↥(usedLabels a)) :
    agreeCount a A1C9.addTranslate g l.val = labelAgreement a g l := by
  classical
  unfold agreeCount
  rw [List.sum_ofFn, Finset.sum_boole]
  unfold labelAgreement
  rw [commonSites_card]
  apply congrArg Finset.card
  ext i
  have hs (w : Fin n → ↥(usedLabels a)) :
      i ∈ labelSites w l ↔ w i = l := by
    unfold labelSites
    rw [@Finset.mem_filter (Fin n) (fun i => w i = l) (fun _ => Classical.propDecidable _)]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  rw [@Finset.mem_inter (Fin n) (Classical.decEq _), hs, hs]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨Subtype.ext h₁, Subtype.ext h₂⟩
  · rintro ⟨h₁,h₂⟩
    exact ⟨congrArg Subtype.val h₁, congrArg Subtype.val h₂⟩

theorem compactKernel_eq (a : Fin n → ℕ) (g : Fin n) :
    compactKernel a A1C9.addTranslate g =
      A1C9.kernel a (A1C9.translated A1C9.addTranslate g a) := by
  classical
  unfold compactKernel
  rw [pairFold_eq, List.map_map, ← List.prod_toFinset _ (List.nodup_dedup _),
    patternLabels_eq (n := n) a, frozen_translated_kernel_eq_agreement]
  change -(1/(n : ℚ)) *
    (∏ l ∈ usedLabels a, agreementPolynomial (labelCount a l)
      (agreeCount a A1C9.addTranslate g l)).derivative.eval (1/(n : ℚ)) = _
  have h :
      (∏ l ∈ usedLabels a, agreementPolynomial (labelCount a l)
        (agreeCount a A1C9.addTranslate g l)) =
      ∏ l : ↥(usedLabels a), agreementPolynomial (labelMultiplicity a l) (labelAgreement a g l) := by
    rw [← Finset.prod_attach]
    apply Finset.prod_congr (Finset.univ_eq_attach _).symm
    intro l _
    rw [compactLabelCount_eq n a l, compactAgreeCount_eq a g l]
  rw [h]
  simp only [A1C9.inverseSize, Fintype.card_fin]

theorem compactOrbitSum_eq (a : Fin n → ℕ) :
    compactOrbitSum a A1C9.addTranslate = A1C9.orbitSum A1C9.addTranslate a := by
  unfold compactOrbitSum A1C9.orbitSum
  rw [List.sum_ofFn]
  simp only [compactKernel_eq]

theorem compactStabilizer_eq (a : Fin n → ℕ) :
    compactStabilizer a A1C9.addTranslate = A1C9.stabilizerSize A1C9.addTranslate a := by
  classical
  have h (g : Fin n) : fixedWord a A1C9.addTranslate g = true ↔
      A1C9.translated A1C9.addTranslate g a = a := by
    unfold fixedWord A1C9.translated
    simp [List.all_eq_true, List.mem_ofFn, funext_iff]
  unfold compactStabilizer A1C9.stabilizerSize A1C9.stabilizers
  rw [List.sum_ofFn, Finset.sum_boole]
  apply congrArg Finset.card
  ext g
  simp only [Finset.mem_filter, h]

end A1C9.VirtualCharacter
