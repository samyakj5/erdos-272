module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k16 : Mid.Policy := ⟨1100, 1199, 7, 5, 8646, 93125, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k16 : WorstPoint.checkGains 16 39373 1100 100 = true := by decide +kernel

private theorem partBoth1100k16_16_0 : entry policyBoth1100k16 16 16 254000 131421 1 1 = true := by decide +kernel

private theorem partBoth1100k16_16_1 : entry policyBoth1100k16 16 16 131421 92975 2 1 = true := by decide +kernel

private theorem partBoth1100k16_16_2 : entry policyBoth1100k16 16 16 92975 69555 2 1 = true := by decide +kernel

private theorem partBoth1100k16_16_3 : entry policyBoth1100k16 16 16 69555 51188 3 1 = true := by decide +kernel

private theorem partBoth1100k16_16_4 : entry policyBoth1100k16 16 16 51188 40575 3 1 = true := by decide +kernel

private theorem partBoth1100k16_16_5 : entry policyBoth1100k16 16 16 40575 33693 3 1 = true := by decide +kernel

private theorem partBoth1100k16_16_6 : entry policyBoth1100k16 16 16 33693 29269 3 1 = true := by decide +kernel

private theorem partBoth1100k16_16_7 : entry policyBoth1100k16 16 16 29269 26506 3 1 = true := by decide +kernel

private theorem partBoth1100k16_16_8 : entry policyBoth1100k16 16 16 26506 24217 3 1 = true := by decide +kernel

private theorem partBoth1100k16_16_9 : entry policyBoth1100k16 16 16 24217 22184 3 1 = true := by decide +kernel

private theorem partBoth1100k16_16_10 : entry policyBoth1100k16 16 16 22184 18870 4 1 = true := by decide +kernel

private theorem partBoth1100k16_16_11 : entry policyBoth1100k16 16 16 18870 15045 4 1 = true := by decide +kernel

private theorem partBoth1100k16_16_12 : entry policyBoth1100k16 16 16 15045 10044 4 1 = true := by decide +kernel

private theorem partBoth1100k16_16_13 : entry policyBoth1100k16 16 16 10044 2490 4 1 = true := by decide +kernel

private theorem partBoth1100k16_16_14 : entry policyBoth1100k16 16 16 2490 1924 1 1 = true := by decide +kernel

private theorem partBoth1100k16_16_15 : entry policyBoth1100k16 16 16 1924 0 1 1 = true := by decide +kernel

theorem cBoth1100k16_16 : Covers policyBoth1100k16 16 16 :=
  ChainAt.cons partBoth1100k16_16_0 (ChainAt.cons partBoth1100k16_16_1 (ChainAt.cons partBoth1100k16_16_2 (ChainAt.cons partBoth1100k16_16_3 (ChainAt.cons partBoth1100k16_16_4 (ChainAt.cons partBoth1100k16_16_5 (ChainAt.cons partBoth1100k16_16_6 (ChainAt.cons partBoth1100k16_16_7 (ChainAt.cons partBoth1100k16_16_8 (ChainAt.cons partBoth1100k16_16_9 (ChainAt.cons partBoth1100k16_16_10 (ChainAt.cons partBoth1100k16_16_11 (ChainAt.cons partBoth1100k16_16_12 (ChainAt.cons partBoth1100k16_16_13 (ChainAt.cons partBoth1100k16_16_14 (ChainAt.endAt partBoth1100k16_16_15)))))))))))))))

theorem tableBoth1100k16 : Table policyBoth1100k16 16 16 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k16_16⟩

end Conjectures.Erdos272.ShortBound.Ascent
