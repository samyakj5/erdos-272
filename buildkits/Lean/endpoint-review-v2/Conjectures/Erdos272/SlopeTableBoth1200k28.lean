module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1319 with witness sizes from 28 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k28 : Mid.Policy := ⟨1200, 1319, 7, 5, 14567, 97225, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k28 : WorstPoint.checkGains 28 64427 1200 120 = true := by decide +kernel

private theorem partBoth1200k28_28_0 : entry policyBoth1200k28 28 30 254000 192367 5 2 = true := by decide +kernel

private theorem partBoth1200k28_28_1 : entry policyBoth1200k28 28 30 192367 186255 6 2 = true := by decide +kernel

private theorem partBoth1200k28_28_2 : entry policyBoth1200k28 28 30 186255 157946 6 4 = true := by decide +kernel

private theorem partBoth1200k28_28_3 : entry policyBoth1200k28 28 30 157946 150602 7 4 = true := by decide +kernel

private theorem partBoth1200k28_28_4 : entry policyBoth1200k28 28 30 150602 143903 7 6 = true := by decide +kernel

private theorem partBoth1200k28_28_5 : entry policyBoth1200k28 28 30 143903 134701 7 9 = true := by decide +kernel

private theorem partBoth1200k28_28_6 : entry policyBoth1200k28 28 30 134701 127186 7 21 = true := by decide +kernel

private theorem partBoth1200k28_28_7 : entry policyBoth1200k28 28 30 127186 124755 7 32 = true := by decide +kernel

private theorem partBoth1200k28_28_8 : entry policyBoth1200k28 28 30 124755 119125 7 21 = true := by decide +kernel

private theorem partBoth1200k28_28_9 : entry policyBoth1200k28 28 30 119125 113832 6 21 = true := by decide +kernel

private theorem partBoth1200k28_28_10 : entry policyBoth1200k28 28 30 113832 107290 6 21 = true := by decide +kernel

private theorem partBoth1200k28_28_11 : entry policyBoth1200k28 28 30 107290 100030 6 21 = true := by decide +kernel

private theorem partBoth1200k28_28_12 : entry policyBoth1200k28 28 30 100030 94371 6 14 = true := by decide +kernel

private theorem partBoth1200k28_28_13 : entry policyBoth1200k28 28 30 94371 88952 5 14 = true := by decide +kernel

private theorem partBoth1200k28_28_14 : entry policyBoth1200k28 28 30 88952 83081 5 14 = true := by decide +kernel

private theorem partBoth1200k28_28_15 : entry policyBoth1200k28 28 30 83081 76235 5 14 = true := by decide +kernel

private theorem partBoth1200k28_28_16 : entry policyBoth1200k28 28 30 76235 67805 5 14 = true := by decide +kernel

private theorem partBoth1200k28_28_17 : entry policyBoth1200k28 28 30 67805 61237 5 9 = true := by decide +kernel

private theorem partBoth1200k28_28_18 : entry policyBoth1200k28 28 30 61237 56093 5 6 = true := by decide +kernel

private theorem partBoth1200k28_28_19 : entry policyBoth1200k28 28 30 56093 48150 5 6 = true := by decide +kernel

private theorem partBoth1200k28_28_20 : entry policyBoth1200k28 28 30 48150 37919 5 6 = true := by decide +kernel

private theorem partBoth1200k28_28_21 : entry policyBoth1200k28 28 30 37919 25741 4 6 = true := by decide +kernel

private theorem partBoth1200k28_28_22 : entry policyBoth1200k28 28 30 25741 18570 4 4 = true := by decide +kernel

private theorem partBoth1200k28_28_23 : entry policyBoth1200k28 28 30 18570 8879 3 4 = true := by decide +kernel

private theorem partBoth1200k28_28_24 : entry policyBoth1200k28 28 30 8879 0 2 4 = true := by decide +kernel

theorem cBoth1200k28_28 : Covers policyBoth1200k28 28 30 :=
  ChainAt.cons partBoth1200k28_28_0 (ChainAt.cons partBoth1200k28_28_1 (ChainAt.cons partBoth1200k28_28_2 (ChainAt.cons partBoth1200k28_28_3 (ChainAt.cons partBoth1200k28_28_4 (ChainAt.cons partBoth1200k28_28_5 (ChainAt.cons partBoth1200k28_28_6 (ChainAt.cons partBoth1200k28_28_7 (ChainAt.cons partBoth1200k28_28_8 (ChainAt.cons partBoth1200k28_28_9 (ChainAt.cons partBoth1200k28_28_10 (ChainAt.cons partBoth1200k28_28_11 (ChainAt.cons partBoth1200k28_28_12 (ChainAt.cons partBoth1200k28_28_13 (ChainAt.cons partBoth1200k28_28_14 (ChainAt.cons partBoth1200k28_28_15 (ChainAt.cons partBoth1200k28_28_16 (ChainAt.cons partBoth1200k28_28_17 (ChainAt.cons partBoth1200k28_28_18 (ChainAt.cons partBoth1200k28_28_19 (ChainAt.cons partBoth1200k28_28_20 (ChainAt.cons partBoth1200k28_28_21 (ChainAt.cons partBoth1200k28_28_22 (ChainAt.cons partBoth1200k28_28_23 (ChainAt.endAt partBoth1200k28_28_24))))))))))))))))))))))))

theorem tableBoth1200k28 : Table policyBoth1200k28 28 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k28_28⟩

end Conjectures.Erdos272.ShortBound.Slope
