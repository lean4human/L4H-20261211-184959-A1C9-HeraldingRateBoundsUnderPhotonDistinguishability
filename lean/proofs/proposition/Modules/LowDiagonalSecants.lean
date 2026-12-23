import FiniteComparison
import FallingMoment

open scoped BigOperators

namespace A1C9.VirtualCharacter

/-- G_n(k), with the indexing used by the audited two/three-pole argument. -/
def lowDiagonalG (n k : ℕ) : ℚ := photonMoment n (k-1) / (n : ℚ)

theorem lowDiagonalG_at_size {n : ℕ} (hn : 0 < n) :
    photonPolynomial n n = (n : ℚ) * lowDiagonalG n n := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [photonPolynomial_succ_eq_moment]
  simp only [lowDiagonalG, Nat.succ_sub_one]
  have hn' : (↑(r+1) : ℚ) ≠ 0 := by positivity
  field_simp

/-- Transfer a bound on adjacent gaps to any integer secant. -/
theorem secant_gap_le {g f : ℕ → ℚ} {u v : ℕ} (huv : u ≤ v)
    (h : ∀ k, u ≤ k → k < v → g k - g (k+1) ≤ f k - f (k+1)) :
    g u - g v ≤ f u - f v := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    have h₀ := ih (fun k huk hkv => h k huk (by omega))
    have h₁ := h v huv (by omega)
    linarith

/-- Telescoping with a fixed slope; useful for discrete convexity. -/
theorem secant_gap_le_linear {g : ℕ → ℚ} {u v : ℕ} (huv : u ≤ v)
    (D : ℚ) (h : ∀ k, u ≤ k → k < v → g k - g (k+1) ≤ D) :
    g u - g v ≤ ((v : ℚ) - u) * D := by
  have h' := secant_gap_le (g := g) (f := fun k => -(k : ℚ)*D) huv
    (fun k huk hkv => by
      push_cast
      linarith only [h k huk hkv])
  linarith only [h']

theorem linear_le_secant_gap {g : ℕ → ℚ} {u v : ℕ} (huv : u ≤ v)
    (D : ℚ) (h : ∀ k, u ≤ k → k < v → D ≤ g k - g (k+1)) :
    ((v : ℚ) - u) * D ≤ g u - g v := by
  have h' := secant_gap_le_linear (g := fun k => -g k) huv (-D)
    (fun k huk hkv => by linarith only [h k huk hkv])
  linarith only [h']

/-- The favorably signed second divided difference in the three-pole formula.
The local hypothesis can be supplied by the same bound used by the two-pole proof. -/
theorem ordered_secants_of_adjacent {g : ℕ → ℚ} {c b a : ℕ}
    (hcb : c < b) (hba : b < a)
    (hconv : ∀ k, c ≤ k → k+1 < a →
      g (k+1) - g (k+2) ≤ g k - g (k+1)) :
    (g b-g a)/((a:ℚ)-b) ≤ (g c-g b)/((b:ℚ)-c) := by
  let δ := fun k => g k - g (k+1)
  have hδ (i j : ℕ) (hci : c ≤ i) (hij : i ≤ j) (hja : j < a) :
      δ j ≤ δ i := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j hij ih =>
      exact (hconv j (hci.trans hij) hja).trans (ih (by omega))
  have hleft : ((b : ℚ)-c) * δ b ≤ g c - g b :=
    linear_le_secant_gap hcb.le (δ b) (fun k hk hkb => hδ k b hk hkb.le hba)
  have hright : g b-g a ≤ ((a : ℚ)-b) * δ b :=
    secant_gap_le_linear hba.le (δ b) (fun k hk hka => hδ b k hcb.le hk hka)
  have hb : 0 < (b:ℚ)-c := sub_pos.mpr (by exact_mod_cast hcb)
  have ha : 0 < (a:ℚ)-b := sub_pos.mpr (by exact_mod_cast hba)
  calc
    (g b-g a)/((a:ℚ)-b) ≤ δ b := (div_le_iff₀ ha).mpr (by simpa only [mul_comm] using hright)
    _ ≤ (g c-g b)/((b:ℚ)-c) := (le_div_iff₀ hb).mpr (by simpa only [mul_comm] using hleft)

theorem lowG_nonneg_gap_of_adjacent {n u v : ℕ} (huv : u ≤ v)
    (h : ∀ k, u ≤ k → k < v → lowDiagonalG n (k+1) ≤ lowDiagonalG n k) :
    0 ≤ lowDiagonalG n u - lowDiagonalG n v := by
  simpa using linear_le_secant_gap (g := lowDiagonalG n) huv 0
    (fun k hk hkv => sub_nonneg.mpr (h k hk hkv))

/-- Shared signed-moment recurrence.  It uses the previously checked
coefficient identity, so neither the two- nor three-pole finite verifier
requires a new integral proof. -/
theorem lowDiagonal_moment_succ {n : ℕ} (hn : 0 < n) (r : ℕ) :
    photonMoment n (r+1) = unweightedMoment n (r+1) -
      ((r+1:ℕ):ℚ)/n * photonMoment n r := by
  rw [photonMoment_eq_unweighted_difference hn (r+1),
      photonMoment_eq_unweighted_difference hn r,
      unweightedMoment_succ n (r+1)]
  have hA := unweightedMoment_succ n r
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hA' : (n:ℚ)*unweightedMoment n (r+1) =
      n-((r+1:ℕ):ℚ)*unweightedMoment n r := by
    rw [hA]
    field_simp
  -- The target now consists of the two adjacent recurrence equations.
  push_cast at *
  field_simp
  linear_combination hA'

end A1C9.VirtualCharacter
