import LowShard13
import LowShard19
import LowShard25
import LowShard31
import LowShard37
import LowShard43
import LowShard49
import LowShard55
import LowShard61

namespace A1C9.VirtualCharacter

theorem partition_lower_at_most_three_13_to_63 {n : ℕ} (h13 : 13 ≤ n)
    (h64 : n < 64) (p : Nat.Partition n)
    (hd : (diagonalRows (partitionRows p)).card ≤ 3) :
    photonPolynomial n n ≤ frobeniusScalar (partitionRows p) := by
  have hc : lowSmallCheck n = true := by
    interval_cases n
    · exact lowSmallCheck_13
    · exact lowSmallCheck_14
    · exact lowSmallCheck_15
    · exact lowSmallCheck_16
    · exact lowSmallCheck_17
    · exact lowSmallCheck_18
    · exact lowSmallCheck_19
    · exact lowSmallCheck_20
    · exact lowSmallCheck_21
    · exact lowSmallCheck_22
    · exact lowSmallCheck_23
    · exact lowSmallCheck_24
    · exact lowSmallCheck_25
    · exact lowSmallCheck_26
    · exact lowSmallCheck_27
    · exact lowSmallCheck_28
    · exact lowSmallCheck_29
    · exact lowSmallCheck_30
    · exact lowSmallCheck_31
    · exact lowSmallCheck_32
    · exact lowSmallCheck_33
    · exact lowSmallCheck_34
    · exact lowSmallCheck_35
    · exact lowSmallCheck_36
    · exact lowSmallCheck_37
    · exact lowSmallCheck_38
    · exact lowSmallCheck_39
    · exact lowSmallCheck_40
    · exact lowSmallCheck_41
    · exact lowSmallCheck_42
    · exact lowSmallCheck_43
    · exact lowSmallCheck_44
    · exact lowSmallCheck_45
    · exact lowSmallCheck_46
    · exact lowSmallCheck_47
    · exact lowSmallCheck_48
    · exact lowSmallCheck_49
    · exact lowSmallCheck_50
    · exact lowSmallCheck_51
    · exact lowSmallCheck_52
    · exact lowSmallCheck_53
    · exact lowSmallCheck_54
    · exact lowSmallCheck_55
    · exact lowSmallCheck_56
    · exact lowSmallCheck_57
    · exact lowSmallCheck_58
    · exact lowSmallCheck_59
    · exact lowSmallCheck_60
    · exact lowSmallCheck_61
    · exact lowSmallCheck_62
    · exact lowSmallCheck_63
  exact partition_lower_of_lowSmallCheck (by omega) hc p hd

end A1C9.VirtualCharacter
