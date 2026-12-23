import SmallSizeSound

open scoped BigOperators

namespace A1C9.VirtualCharacter

def armEnvelopeWith {h : ℕ} (a : Fin h → ℕ) (w : Fin h → ℤ)
    (U : ℕ → ℕ) (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (h+1),
    let z := ∑ i, w i * (a i:ℤ)^(h-j)
    z*(if j=0 then 1 else if j=1 then (m:ℤ) else if z<0 then (U j:ℤ) else 0)

def prepareArmWeights {h : ℕ} (a : Fin h → ℕ) (g : ℕ → ℤ) : Array ℤ :=
  Array.ofFn (fun i : Fin h => armWeight a i * g (a i))

theorem prepareArmWeights_apply {h : ℕ} (a : Fin h → ℕ) (g : ℕ → ℤ) (i : Fin h) :
    (prepareArmWeights a g)[i.val]! = armWeight a i * g (a i) := by
  unfold prepareArmWeights
  rw [getElem!_pos]
  · exact Array.getElem_ofFn _
  · simp

def fastArmBudgetCheck (n h total : ℕ) (g : ℕ → ℤ) (upper : ℕ → ℕ) : Bool :=
  (strictCoordinateLists 1 h (total+1) total).all fun as =>
    let a := armListCoord h as
    let w := prepareArmWeights a g
    decide ((n:ℤ)*armScale a*g n ≤
      armEnvelopeWith a (fun i => w[i.val]!) upper (n-total))

theorem fastArmBudgetCheck_eq (n h total : ℕ) :
    fastArmBudgetCheck n h total
      (fun k => (Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i))[k]!)
      (legTableUpper n h h (n-total)) = armBudgetCheck n h total := by
  unfold fastArmBudgetCheck armBudgetCheck
  dsimp only
  simp only [prepareArmWeights_apply, armEnvelopeWith, lowerArmEnvelope, armCoeff, legTableUpper]

/-- Hoist the moments and leg table out of the budget loop. -/
def fastArmSizeCheck (n h : ℕ) : Bool :=
  let vals := Array.ofFn (fun i : Fin (n+1) => lowDiagonalWide n i)
  let table := legTable n h h
  (List.range (n+1)).all fun total =>
    if h*(h+1)/2 ≤ total ∧ total+h*(h-1)/2 ≤ n then
      let upper := table[n-total]!
      fastArmBudgetCheck n h total (fun k => vals[k]!) (fun j => upper[j]!)
    else true

theorem fastArmSizeCheck_eq (n h : ℕ) : fastArmSizeCheck n h = armSizeCheck n h := by
  unfold fastArmSizeCheck armSizeCheck
  dsimp only
  simp only [← legTableUpper.eq_def, fastArmBudgetCheck_eq]

theorem partition_lower_of_fastArmSizeCheck {n : ℕ} (hn : 0 < n) (p : Nat.Partition n)
    (hc : fastArmSizeCheck n (diagonalRows (partitionRows p)).card = true) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) :=
  partition_lower_of_armSizeCheck hn p (fastArmSizeCheck_eq _ _ ▸ hc)

end A1C9.VirtualCharacter
