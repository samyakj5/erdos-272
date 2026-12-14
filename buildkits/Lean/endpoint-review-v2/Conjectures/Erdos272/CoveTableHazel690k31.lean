module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 31 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k31 : Mid.Policy := ⟨690, 739, 8, 5, 13421, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel690k31_31_0 : entry policyHazel690k31 31 34 254000 194870 3 0 = true := by decide +kernel

private theorem partHazel690k31_31_1 : entry policyHazel690k31 31 34 194870 161998 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_2 : entry policyHazel690k31 31 34 161998 146392 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_3 : entry policyHazel690k31 31 34 146392 136942 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_4 : entry policyHazel690k31 31 34 136942 131361 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_5 : entry policyHazel690k31 31 34 131361 127743 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_6 : entry policyHazel690k31 31 34 127743 125626 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_7 : entry policyHazel690k31 31 34 125626 124176 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_8 : entry policyHazel690k31 31 34 124176 115846 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_9 : entry policyHazel690k31 31 34 115846 106078 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_10 : entry policyHazel690k31 31 34 106078 92964 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_11 : entry policyHazel690k31 31 34 92964 81866 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_12 : entry policyHazel690k31 31 34 81866 72322 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_13 : entry policyHazel690k31 31 34 72322 63844 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_14 : entry policyHazel690k31 31 34 63844 56302 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_15 : entry policyHazel690k31 31 34 56302 49152 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_16 : entry policyHazel690k31 31 34 49152 41599 5 0 = true := by decide +kernel

private theorem partHazel690k31_31_17 : entry policyHazel690k31 31 34 41599 34947 4 0 = true := by decide +kernel

private theorem partHazel690k31_31_18 : entry policyHazel690k31 31 34 34947 27904 4 0 = true := by decide +kernel

private theorem partHazel690k31_31_19 : entry policyHazel690k31 31 34 27904 17952 4 0 = true := by decide +kernel

private theorem partHazel690k31_31_20 : entry policyHazel690k31 31 34 17952 8960 3 0 = true := by decide +kernel

private theorem partHazel690k31_31_21 : entry policyHazel690k31 31 34 8960 0 2 0 = true := by decide +kernel

theorem cHazel690k31_31 : Covers policyHazel690k31 31 34 :=
  ChainAt.cons partHazel690k31_31_0 (ChainAt.cons partHazel690k31_31_1 (ChainAt.cons partHazel690k31_31_2 (ChainAt.cons partHazel690k31_31_3 (ChainAt.cons partHazel690k31_31_4 (ChainAt.cons partHazel690k31_31_5 (ChainAt.cons partHazel690k31_31_6 (ChainAt.cons partHazel690k31_31_7 (ChainAt.cons partHazel690k31_31_8 (ChainAt.cons partHazel690k31_31_9 (ChainAt.cons partHazel690k31_31_10 (ChainAt.cons partHazel690k31_31_11 (ChainAt.cons partHazel690k31_31_12 (ChainAt.cons partHazel690k31_31_13 (ChainAt.cons partHazel690k31_31_14 (ChainAt.cons partHazel690k31_31_15 (ChainAt.cons partHazel690k31_31_16 (ChainAt.cons partHazel690k31_31_17 (ChainAt.cons partHazel690k31_31_18 (ChainAt.cons partHazel690k31_31_19 (ChainAt.cons partHazel690k31_31_20 (ChainAt.endAt partHazel690k31_31_21)))))))))))))))))))))

theorem cHazel690k31_35 : Covers policyHazel690k31 35 36 := by
  refine ⟨[(168379,3,0),
    (135835,4,0),
    (116512,4,0),
    (94696,4,0),
    (73900,4,0),
    (56989,4,0),
    (42387,4,0),
    (28535,4,0),
    (17980,3,0),
    (3331,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableHazel690k31 : Table policyHazel690k31 31 36 := by
  intro h hh hm
  by_cases h31 : h ≤ 34
  · exact ⟨_,_,by omega,h31,cHazel690k31_31⟩
  exact ⟨_,_,by omega,by omega,cHazel690k31_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
