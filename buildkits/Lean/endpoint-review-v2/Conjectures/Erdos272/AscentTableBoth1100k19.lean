module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1115 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k19 : Mid.Policy := ⟨1100, 1115, 7, 5, 9066, 95293, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k19 : WorstPoint.checkGains 19 46648 1100 16 = true := by decide +kernel

private theorem partBoth1100k19_19_0 : entry policyBoth1100k19 19 19 254000 222889 1 1 = true := by decide +kernel

private theorem partBoth1100k19_19_1 : entry policyBoth1100k19 19 19 222889 126297 2 1 = true := by decide +kernel

private theorem partBoth1100k19_19_2 : entry policyBoth1100k19 19 19 126297 96716 3 1 = true := by decide +kernel

private theorem partBoth1100k19_19_3 : entry policyBoth1100k19 19 19 96716 73345 3 1 = true := by decide +kernel

private theorem partBoth1100k19_19_4 : entry policyBoth1100k19 19 19 73345 56083 4 1 = true := by decide +kernel

private theorem partBoth1100k19_19_5 : entry policyBoth1100k19 19 19 56083 46634 4 1 = true := by decide +kernel

private theorem partBoth1100k19_19_6 : entry policyBoth1100k19 19 19 46634 40727 4 1 = true := by decide +kernel

private theorem partBoth1100k19_19_7 : entry policyBoth1100k19 19 19 40727 36881 4 1 = true := by decide +kernel

private theorem partBoth1100k19_19_8 : entry policyBoth1100k19 19 19 36881 34447 4 1 = true := by decide +kernel

private theorem partBoth1100k19_19_9 : entry policyBoth1100k19 19 19 34447 32770 4 1 = true := by decide +kernel

private theorem partBoth1100k19_19_10 : entry policyBoth1100k19 19 19 32770 31773 4 1 = true := by decide +kernel

private theorem partBoth1100k19_19_11 : entry policyBoth1100k19 19 19 31773 30784 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_12 : entry policyBoth1100k19 19 19 30784 29803 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_13 : entry policyBoth1100k19 19 19 29803 28976 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_14 : entry policyBoth1100k19 19 19 28976 28341 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_15 : entry policyBoth1100k19 19 19 28341 27892 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_16 : entry policyBoth1100k19 19 19 27892 27559 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_17 : entry policyBoth1100k19 19 19 27559 27116 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_18 : entry policyBoth1100k19 19 19 27116 26794 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_19 : entry policyBoth1100k19 19 19 26794 26546 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_20 : entry policyBoth1100k19 19 19 26546 26370 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_21 : entry policyBoth1100k19 19 19 26370 26242 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_22 : entry policyBoth1100k19 19 19 26242 26151 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_23 : entry policyBoth1100k19 19 19 26151 25384 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_24 : entry policyBoth1100k19 19 19 25384 24781 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_25 : entry policyBoth1100k19 19 19 24781 24306 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_26 : entry policyBoth1100k19 19 19 24306 23242 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_27 : entry policyBoth1100k19 19 19 23242 22418 5 1 = true := by decide +kernel

private theorem partBoth1100k19_19_28 : entry policyBoth1100k19 19 19 22418 20621 4 0 = true := by decide +kernel

private theorem partBoth1100k19_19_29 : entry policyBoth1100k19 19 19 20621 15202 4 0 = true := by decide +kernel

private theorem partBoth1100k19_19_30 : entry policyBoth1100k19 19 19 15202 3852 3 0 = true := by decide +kernel

private theorem partBoth1100k19_19_31 : entry policyBoth1100k19 19 19 3852 0 1 1 = true := by decide +kernel

theorem cBoth1100k19_19 : Covers policyBoth1100k19 19 19 :=
  ChainAt.cons partBoth1100k19_19_0 (ChainAt.cons partBoth1100k19_19_1 (ChainAt.cons partBoth1100k19_19_2 (ChainAt.cons partBoth1100k19_19_3 (ChainAt.cons partBoth1100k19_19_4 (ChainAt.cons partBoth1100k19_19_5 (ChainAt.cons partBoth1100k19_19_6 (ChainAt.cons partBoth1100k19_19_7 (ChainAt.cons partBoth1100k19_19_8 (ChainAt.cons partBoth1100k19_19_9 (ChainAt.cons partBoth1100k19_19_10 (ChainAt.cons partBoth1100k19_19_11 (ChainAt.cons partBoth1100k19_19_12 (ChainAt.cons partBoth1100k19_19_13 (ChainAt.cons partBoth1100k19_19_14 (ChainAt.cons partBoth1100k19_19_15 (ChainAt.cons partBoth1100k19_19_16 (ChainAt.cons partBoth1100k19_19_17 (ChainAt.cons partBoth1100k19_19_18 (ChainAt.cons partBoth1100k19_19_19 (ChainAt.cons partBoth1100k19_19_20 (ChainAt.cons partBoth1100k19_19_21 (ChainAt.cons partBoth1100k19_19_22 (ChainAt.cons partBoth1100k19_19_23 (ChainAt.cons partBoth1100k19_19_24 (ChainAt.cons partBoth1100k19_19_25 (ChainAt.cons partBoth1100k19_19_26 (ChainAt.cons partBoth1100k19_19_27 (ChainAt.cons partBoth1100k19_19_28 (ChainAt.cons partBoth1100k19_19_29 (ChainAt.cons partBoth1100k19_19_30 (ChainAt.endAt partBoth1100k19_19_31)))))))))))))))))))))))))))))))

theorem tableBoth1100k19 : Table policyBoth1100k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k19_19⟩

end Conjectures.Erdos272.ShortBound.Ascent
