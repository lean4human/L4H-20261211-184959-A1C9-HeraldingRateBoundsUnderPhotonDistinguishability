import Mathlib

def wishpool_target_prop : Prop := by
  classical
  let protocol (I : Type) [Fintype I] (translate : I → I → I) : Prop :=
    let n := Fintype.card I
    let inverseSize : ℚ := 1 / (n : ℚ)
    let modes : Finset I := Finset.univ
    let translated (g : I) (labels : I → ℕ) : I → ℕ := fun i => labels (translate g i)
    let kernel (a b : I → ℕ) : ℚ :=
      (Finset.univ : Finset (Equiv.Perm I)).sum fun permutation =>
        if ∀ i : I, a i = b (permutation i) then
          inverseSize * modes.sum (fun selected =>
            (modes.erase selected).prod fun i =>
              (if i = permutation i then (1 : ℚ) else 0) - inverseSize)
        else 0
    let orbitSum (labels : I → ℕ) : ℚ :=
      modes.sum fun g => kernel labels (translated g labels)
    let stabilizerSize (labels : I → ℕ) : ℕ :=
      (modes.filter fun g => translated g labels = labels).card
    let symmetrizedRate (labels : I → ℕ) : ℚ :=
      orbitSum labels / (stabilizerSize labels : ℚ)
    let heraldingRate (labels : I → ℕ) : ℚ := orbitSum labels / (n : ℚ)
    let idealRate : ℚ := symmetrizedRate (fun _ => 0)
    let errorCount (labels : I → ℕ) : ℕ := (modes.filter fun i => labels i ≠ 0).card
    (∀ (labels distinctLabels : I → ℕ),
      Function.Injective distinctLabels → (∀ i, distinctLabels i ≠ 0) →
      idealRate ≤ symmetrizedRate labels ∧
        symmetrizedRate labels ≤ symmetrizedRate distinctLabels) ∧
    (∀ (distinctLabels : I → ℕ),
      Function.Injective distinctLabels → (∀ i, distinctLabels i ≠ 0) →
      ∀ (k : ℕ), k ≤ n →
        let bounds (rate : ℚ) : Prop :=
          inverseSize * idealRate ≤ rate ∧
            rate ≤ (Nat.gcd k n : ℚ) * inverseSize * symmetrizedRate distinctLabels
        (∀ errorLabels : ℕ, 0 < errorLabels →
          let inputs := (Finset.univ : Finset (I → Fin (errorLabels + 1))).filter
            (fun labels => errorCount (fun i => (labels i).val) = k)
          bounds ((inputs.sum fun labels => heraldingRate (fun i => (labels i).val)) /
            (inputs.card : ℚ))) ∧
        (let supports := modes.powersetCard k
         bounds ((supports.sum fun support =>
           heraldingRate (fun i => if i ∈ support then distinctLabels i else 0)) /
           (supports.card : ℚ))))
  exact
    (∀ n p d : ℕ, 2 < n + 1 → Nat.Prime p → 0 < d → n + 1 = p ^ d →
      protocol (Fin (n + 1)) (fun g i => i + g)) ∧
    (∀ d : ℕ, 2 ≤ d → protocol (Fin d → Fin 2) (fun g i j => i j + g j))
