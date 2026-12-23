import Mathlib

namespace A1C9

open scoped Classical

variable {I : Type} [Fintype I]

noncomputable def inverseSize (I : Type) [Fintype I] : ℚ :=
  1 / (Fintype.card I : ℚ)

def translated (translate : I → I → I) (g : I) (labels : I → ℕ) : I → ℕ :=
  fun i => labels (translate g i)

noncomputable def permutationWeight (permutation : Equiv.Perm I) : ℚ := by
  classical
  exact inverseSize I * Finset.univ.sum (fun selected =>
    (Finset.univ.erase selected).prod fun i =>
      (if i = permutation i then (1 : ℚ) else 0) - inverseSize I)

noncomputable def kernel (a b : I → ℕ) : ℚ := by
  classical
  exact (Finset.univ : Finset (Equiv.Perm I)).sum fun permutation =>
    if ∀ i : I, a i = b (permutation i) then permutationWeight permutation else 0

noncomputable def orbitSum (translate : I → I → I) (labels : I → ℕ) : ℚ :=
  Finset.univ.sum fun g => kernel labels (translated translate g labels)

noncomputable def stabilizers (translate : I → I → I) (labels : I → ℕ) : Finset I := by
  classical
  exact Finset.univ.filter fun g => translated translate g labels = labels

noncomputable def stabilizerSize (translate : I → I → I) (labels : I → ℕ) : ℕ :=
  (stabilizers translate labels).card

noncomputable def symmetrizedRate (translate : I → I → I) (labels : I → ℕ) : ℚ :=
  orbitSum translate labels / (stabilizerSize translate labels : ℚ)

noncomputable def heraldingRate (translate : I → I → I) (labels : I → ℕ) : ℚ :=
  orbitSum translate labels / (Fintype.card I : ℚ)

noncomputable def idealRate (translate : I → I → I) : ℚ :=
  symmetrizedRate translate (fun _ => 0)

def errorSupport (labels : I → ℕ) : Finset I :=
  Finset.univ.filter fun i => labels i ≠ 0

def errorCount (labels : I → ℕ) : ℕ :=
  (errorSupport labels).card

noncomputable def errorInputs (I : Type) [Fintype I] (q k : ℕ) : Finset (I → Fin (q + 1)) := by
  classical
  exact Finset.univ.filter fun labels => errorCount (fun i => (labels i).val) = k

noncomputable def supportInputs (I : Type) [Fintype I] (k : ℕ) : Finset (Finset I) := by
  classical
  exact (Finset.univ : Finset I).powersetCard k

noncomputable def supportedHeraldingRate (translate : I → I → I)
    (distinctLabels : I → ℕ) (support : Finset I) : ℚ := by
  classical
  exact heraldingRate translate (fun i => if i ∈ support then distinctLabels i else 0)

noncomputable def rateMean {J : Type} (s : Finset J) (rate : J → ℚ) : ℚ :=
  s.sum rate / (s.card : ℚ)

def PureBounds (translate : I → I → I) : Prop :=
  ∀ (labels distinctLabels : I → ℕ),
    Function.Injective distinctLabels → (∀ i, distinctLabels i ≠ 0) →
    idealRate translate ≤ symmetrizedRate translate labels ∧
      symmetrizedRate translate labels ≤ symmetrizedRate translate distinctLabels

def MixtureBounds (translate : I → I → I) : Prop :=
  ∀ (distinctLabels : I → ℕ),
    Function.Injective distinctLabels → (∀ i, distinctLabels i ≠ 0) →
    ∀ k : ℕ, k ≤ Fintype.card I →
      let bounds (rate : ℚ) : Prop :=
        inverseSize I * idealRate translate ≤ rate ∧
          rate ≤ (Nat.gcd k (Fintype.card I) : ℚ) * inverseSize I *
            symmetrizedRate translate distinctLabels
      (∀ q : ℕ, 0 < q →
        bounds (rateMean (errorInputs I q k)
          (fun labels => heraldingRate translate (fun i => (labels i).val)))) ∧
      bounds (rateMean (supportInputs I k) (supportedHeraldingRate translate distinctLabels))

def Protocol (translate : I → I → I) : Prop :=
  PureBounds translate ∧ MixtureBounds translate

end A1C9
