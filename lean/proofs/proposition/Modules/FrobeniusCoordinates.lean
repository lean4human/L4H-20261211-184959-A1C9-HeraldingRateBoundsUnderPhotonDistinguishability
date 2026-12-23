import PhotonPolynomials

open scoped BigOperators Classical

namespace A1C9.VirtualCharacter

abbrev RowIndex (d : ℕ) := Fin (d + 1)

def rowArm {d : ℕ} (rows : RowIndex d → ℕ) (i : RowIndex d) : ℕ :=
  rows i - i.val

def rowPole {d : ℕ} (rows : RowIndex d → ℕ) (i : RowIndex d) : ℤ :=
  (rows i : ℤ) - i.val

def diagonalRows {d : ℕ} (rows : RowIndex d → ℕ) : Finset (RowIndex d) :=
  Finset.univ.filter fun i => i.val < rows i

def columnHeight {d : ℕ} (rows : RowIndex d → ℕ) (j : RowIndex d) : ℕ :=
  (Finset.univ.filter fun i : RowIndex d => j.val < rows i).card

def rowLeg {d : ℕ} (rows : RowIndex d → ℕ) (j : RowIndex d) : ℕ :=
  columnHeight rows j - (j.val + 1)

/-- The checker scalar on the positive Frobenius coordinates. -/
def frobeniusScalar {d : ℕ} (rows : RowIndex d → ℕ) : ℚ :=
  let n := ∑ i, rows i
  (∑ i ∈ diagonalRows rows,
    ((∏ j ∈ diagonalRows rows, ((rowArm rows i : ℚ) + (rowLeg rows j : ℚ))) /
      ∏ j ∈ (diagonalRows rows).erase i,
        ((rowArm rows i : ℚ) - (rowArm rows j : ℚ))) *
      photonMoment n (rowArm rows i - 1)) / (n : ℚ)


end A1C9.VirtualCharacter
