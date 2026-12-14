module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1116 through 1141 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1116k19 : Mid.Policy := ⟨1116, 1141, 7, 5, 8987, 95060, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1116k19 : WorstPoint.checkGains 19 46553 1116 26 = true := by decide +kernel

private theorem partBoth1116k19_19_0 : entry policyBoth1116k19 19 19 254000 218561 1 1 = true := by decide +kernel

private theorem partBoth1116k19_19_1 : entry policyBoth1116k19 19 19 218561 125227 2 1 = true := by decide +kernel

private theorem partBoth1116k19_19_2 : entry policyBoth1116k19 19 19 125227 96158 3 1 = true := by decide +kernel

private theorem partBoth1116k19_19_3 : entry policyBoth1116k19 19 19 96158 72315 3 1 = true := by decide +kernel

private theorem partBoth1116k19_19_4 : entry policyBoth1116k19 19 19 72315 55111 4 1 = true := by decide +kernel

private theorem partBoth1116k19_19_5 : entry policyBoth1116k19 19 19 55111 45605 4 1 = true := by decide +kernel

private theorem partBoth1116k19_19_6 : entry policyBoth1116k19 19 19 45605 39498 4 1 = true := by decide +kernel

private theorem partBoth1116k19_19_7 : entry policyBoth1116k19 19 19 39498 35505 4 1 = true := by decide +kernel

private theorem partBoth1116k19_19_8 : entry policyBoth1116k19 19 19 35505 32930 4 1 = true := by decide +kernel

private theorem partBoth1116k19_19_9 : entry policyBoth1116k19 19 19 32930 31151 4 1 = true := by decide +kernel

private theorem partBoth1116k19_19_10 : entry policyBoth1116k19 19 19 31151 30070 4 1 = true := by decide +kernel

private theorem partBoth1116k19_19_11 : entry policyBoth1116k19 19 19 30070 28795 5 1 = true := by decide +kernel

private theorem partBoth1116k19_19_12 : entry policyBoth1116k19 19 19 28795 27706 5 1 = true := by decide +kernel

private theorem partBoth1116k19_19_13 : entry policyBoth1116k19 19 19 27706 26892 5 1 = true := by decide +kernel

private theorem partBoth1116k19_19_14 : entry policyBoth1116k19 19 19 26892 26119 5 1 = true := by decide +kernel

private theorem partBoth1116k19_19_15 : entry policyBoth1116k19 19 19 26119 25542 5 1 = true := by decide +kernel

private theorem partBoth1116k19_19_16 : entry policyBoth1116k19 19 19 25542 24386 5 1 = true := by decide +kernel

private theorem partBoth1116k19_19_17 : entry policyBoth1116k19 19 19 24386 23504 5 1 = true := by decide +kernel

private theorem partBoth1116k19_19_18 : entry policyBoth1116k19 19 19 23504 22093 5 1 = true := by decide +kernel

private theorem partBoth1116k19_19_19 : entry policyBoth1116k19 19 19 22093 21052 4 0 = true := by decide +kernel

private theorem partBoth1116k19_19_20 : entry policyBoth1116k19 19 19 21052 17986 4 0 = true := by decide +kernel

private theorem partBoth1116k19_19_21 : entry policyBoth1116k19 19 19 17986 8833 4 0 = true := by decide +kernel

private theorem partBoth1116k19_19_22 : entry policyBoth1116k19 19 19 8833 0 2 0 = true := by decide +kernel

theorem cBoth1116k19_19 : Covers policyBoth1116k19 19 19 :=
  ChainAt.cons partBoth1116k19_19_0 (ChainAt.cons partBoth1116k19_19_1 (ChainAt.cons partBoth1116k19_19_2 (ChainAt.cons partBoth1116k19_19_3 (ChainAt.cons partBoth1116k19_19_4 (ChainAt.cons partBoth1116k19_19_5 (ChainAt.cons partBoth1116k19_19_6 (ChainAt.cons partBoth1116k19_19_7 (ChainAt.cons partBoth1116k19_19_8 (ChainAt.cons partBoth1116k19_19_9 (ChainAt.cons partBoth1116k19_19_10 (ChainAt.cons partBoth1116k19_19_11 (ChainAt.cons partBoth1116k19_19_12 (ChainAt.cons partBoth1116k19_19_13 (ChainAt.cons partBoth1116k19_19_14 (ChainAt.cons partBoth1116k19_19_15 (ChainAt.cons partBoth1116k19_19_16 (ChainAt.cons partBoth1116k19_19_17 (ChainAt.cons partBoth1116k19_19_18 (ChainAt.cons partBoth1116k19_19_19 (ChainAt.cons partBoth1116k19_19_20 (ChainAt.cons partBoth1116k19_19_21 (ChainAt.endAt partBoth1116k19_19_22))))))))))))))))))))))

theorem tableBoth1116k19 : Table policyBoth1116k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1116k19_19⟩

end Conjectures.Erdos272.ShortBound.Ascent
