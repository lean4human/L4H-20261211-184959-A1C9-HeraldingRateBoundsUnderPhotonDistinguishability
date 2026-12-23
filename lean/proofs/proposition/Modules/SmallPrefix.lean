import SmallLowComplete
import FastPilot
import HighSmallA
import HighSmallB
import HighSmallC
import HighThirtyA
import HighThirtyB
import HighThirtyC

namespace A1C9.VirtualCharacter

theorem partition_lower_all_13_to_32 {n : ℕ} (hn : 13 ≤ n) (hn32 : n ≤ 32)
    (p : Nat.Partition n) : photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  let h := (diagonalRows (partitionRows p)).card
  by_cases hl : h ≤ 3
  · exact partition_lower_at_most_three_13_to_63 hn (by omega) p hl
  have hs : h^2 ≤ n := diagonal_card_sq_le p
  have hh : h ≤ 5 := by
    by_contra! hb
    have hm := Nat.mul_le_mul (show 6 ≤ h by omega) (show 6 ≤ h by omega)
    nlinarith only [hm, hs, hn32]
  have hc : fastArmSizeCheck n h = true := by
    have hd : 4 ≤ h := by omega
    interval_cases h
    · have hn16 : 16 ≤ n := by nlinarith only [hs]
      interval_cases n
      · exact fastArmSizeCheck_16_4
      · exact smallHigh_17_4
      · exact smallHigh_18_4
      · exact smallHigh_19_4
      · exact smallHigh_20_4
      · exact smallHigh_21_4
      · exact smallHigh_22_4
      · exact smallHigh_23_4
      · exact smallHigh_24_4
      · exact smallHigh_25_4
      · exact smallHigh_26_4
      · exact smallHigh_27_4
      · exact smallHigh_28_4
      · exact smallHigh_29_4
      · exact fastArmSizeCheck_30_4
      · exact smallHigh_31_4
      · exact smallHigh_32_4
    · have hn25 : 25 ≤ n := by nlinarith only [hs]
      interval_cases n
      · exact fastArmSizeCheck_25_5
      · exact smallHigh_26_5
      · exact smallHigh_27_5
      · exact smallHigh_28_5
      · exact smallHigh_29_5
      · exact smallHigh_30_5
      · exact smallHigh_31_5
      · exact smallHigh_32_5
  exact partition_lower_of_fastArmSizeCheck (by omega) p hc

end A1C9.VirtualCharacter
