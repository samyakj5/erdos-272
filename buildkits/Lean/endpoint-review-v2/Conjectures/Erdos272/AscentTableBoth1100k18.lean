module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1149 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k18 : Mid.Policy := ⟨1100, 1149, 7, 5, 8860, 94492, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k18 : WorstPoint.checkGains 18 44233 1100 50 = true := by decide +kernel

private theorem partBoth1100k18_18_0 : entry policyBoth1100k18 18 18 254000 190963 1 1 = true := by decide +kernel

private theorem partBoth1100k18_18_1 : entry policyBoth1100k18 18 18 190963 117089 2 1 = true := by decide +kernel

private theorem partBoth1100k18_18_2 : entry policyBoth1100k18 18 18 117089 81969 3 1 = true := by decide +kernel

private theorem partBoth1100k18_18_3 : entry policyBoth1100k18 18 18 81969 63261 3 1 = true := by decide +kernel

private theorem partBoth1100k18_18_4 : entry policyBoth1100k18 18 18 63261 55049 3 1 = true := by decide +kernel

private theorem partBoth1100k18_18_5 : entry policyBoth1100k18 18 18 55049 45388 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_6 : entry policyBoth1100k18 18 18 45388 38894 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_7 : entry policyBoth1100k18 18 18 38894 34308 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_8 : entry policyBoth1100k18 18 18 34308 31017 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_9 : entry policyBoth1100k18 18 18 31017 28547 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_10 : entry policyBoth1100k18 18 18 28547 26721 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_11 : entry policyBoth1100k18 18 18 26721 24950 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_12 : entry policyBoth1100k18 18 18 24950 23565 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_13 : entry policyBoth1100k18 18 18 23565 22625 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_14 : entry policyBoth1100k18 18 18 22625 21066 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_15 : entry policyBoth1100k18 18 18 21066 19501 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_16 : entry policyBoth1100k18 18 18 19501 18288 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_17 : entry policyBoth1100k18 18 18 18288 16442 4 1 = true := by decide +kernel

private theorem partBoth1100k18_18_18 : entry policyBoth1100k18 18 18 16442 13477 4 0 = true := by decide +kernel

private theorem partBoth1100k18_18_19 : entry policyBoth1100k18 18 18 13477 3220 4 0 = true := by decide +kernel

private theorem partBoth1100k18_18_20 : entry policyBoth1100k18 18 18 3220 0 1 1 = true := by decide +kernel

theorem cBoth1100k18_18 : Covers policyBoth1100k18 18 18 :=
  ChainAt.cons partBoth1100k18_18_0 (ChainAt.cons partBoth1100k18_18_1 (ChainAt.cons partBoth1100k18_18_2 (ChainAt.cons partBoth1100k18_18_3 (ChainAt.cons partBoth1100k18_18_4 (ChainAt.cons partBoth1100k18_18_5 (ChainAt.cons partBoth1100k18_18_6 (ChainAt.cons partBoth1100k18_18_7 (ChainAt.cons partBoth1100k18_18_8 (ChainAt.cons partBoth1100k18_18_9 (ChainAt.cons partBoth1100k18_18_10 (ChainAt.cons partBoth1100k18_18_11 (ChainAt.cons partBoth1100k18_18_12 (ChainAt.cons partBoth1100k18_18_13 (ChainAt.cons partBoth1100k18_18_14 (ChainAt.cons partBoth1100k18_18_15 (ChainAt.cons partBoth1100k18_18_16 (ChainAt.cons partBoth1100k18_18_17 (ChainAt.cons partBoth1100k18_18_18 (ChainAt.cons partBoth1100k18_18_19 (ChainAt.endAt partBoth1100k18_18_20))))))))))))))))))))

theorem tableBoth1100k18 : Table policyBoth1100k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k18_18⟩

end Conjectures.Erdos272.ShortBound.Ascent
