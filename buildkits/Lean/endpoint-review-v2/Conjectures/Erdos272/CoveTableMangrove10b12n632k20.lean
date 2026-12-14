module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove10b12n632k20 : Mid.Policy := ⟨632, 689, 20, 13, 11015, 93832, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove10b12n632k20_20_0 : entry policyMangrove10b12n632k20 20 20 254000 129270 1 1 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_1 : entry policyMangrove10b12n632k20 20 20 129270 96063 2 1 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_2 : entry policyMangrove10b12n632k20 20 20 96063 71553 2 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_3 : entry policyMangrove10b12n632k20 20 20 71553 52076 3 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_4 : entry policyMangrove10b12n632k20 20 20 52076 44070 3 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_5 : entry policyMangrove10b12n632k20 20 20 44070 37247 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_6 : entry policyMangrove10b12n632k20 20 20 37247 32843 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_7 : entry policyMangrove10b12n632k20 20 20 32843 29937 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_8 : entry policyMangrove10b12n632k20 20 20 29937 27354 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_9 : entry policyMangrove10b12n632k20 20 20 27354 25117 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_10 : entry policyMangrove10b12n632k20 20 20 25117 23785 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_11 : entry policyMangrove10b12n632k20 20 20 23785 22985 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_12 : entry policyMangrove10b12n632k20 20 20 22985 21654 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_13 : entry policyMangrove10b12n632k20 20 20 21654 20787 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_14 : entry policyMangrove10b12n632k20 20 20 20787 19540 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_15 : entry policyMangrove10b12n632k20 20 20 19540 18704 4 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_16 : entry policyMangrove10b12n632k20 20 20 18704 17510 5 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_17 : entry policyMangrove10b12n632k20 20 20 17510 15874 5 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_18 : entry policyMangrove10b12n632k20 20 20 15874 14446 5 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_19 : entry policyMangrove10b12n632k20 20 20 14446 12506 5 998 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_20 : entry policyMangrove10b12n632k20 20 20 12506 9260 4 0 = true := by decide +kernel

private theorem partMangrove10b12n632k20_20_21 : entry policyMangrove10b12n632k20 20 20 9260 0 3 0 = true := by decide +kernel

theorem cMangrove10b12n632k20_20 : Covers policyMangrove10b12n632k20 20 20 :=
  ChainAt.cons partMangrove10b12n632k20_20_0 (ChainAt.cons partMangrove10b12n632k20_20_1 (ChainAt.cons partMangrove10b12n632k20_20_2 (ChainAt.cons partMangrove10b12n632k20_20_3 (ChainAt.cons partMangrove10b12n632k20_20_4 (ChainAt.cons partMangrove10b12n632k20_20_5 (ChainAt.cons partMangrove10b12n632k20_20_6 (ChainAt.cons partMangrove10b12n632k20_20_7 (ChainAt.cons partMangrove10b12n632k20_20_8 (ChainAt.cons partMangrove10b12n632k20_20_9 (ChainAt.cons partMangrove10b12n632k20_20_10 (ChainAt.cons partMangrove10b12n632k20_20_11 (ChainAt.cons partMangrove10b12n632k20_20_12 (ChainAt.cons partMangrove10b12n632k20_20_13 (ChainAt.cons partMangrove10b12n632k20_20_14 (ChainAt.cons partMangrove10b12n632k20_20_15 (ChainAt.cons partMangrove10b12n632k20_20_16 (ChainAt.cons partMangrove10b12n632k20_20_17 (ChainAt.cons partMangrove10b12n632k20_20_18 (ChainAt.cons partMangrove10b12n632k20_20_19 (ChainAt.cons partMangrove10b12n632k20_20_20 (ChainAt.endAt partMangrove10b12n632k20_20_21)))))))))))))))))))))

theorem tableMangrove10b12n632k20 : Table policyMangrove10b12n632k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove10b12n632k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
