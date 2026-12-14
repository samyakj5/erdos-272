module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 913 to 924, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW913k20h20 : Mid.Policy := ⟨913, 924, 8, 5, 7446, 96993, false⟩

private theorem gainW913k20h20 : WorstPoint.Gram.checkGain false 20 45832 913 12 = true := by
  decide +kernel

private theorem tollW913k20h20 : WorstPoint.hitToll policyW913k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW913k20h20_0 : entry false policyW913k20h20 20 20 254000 136547 4 999 = true := by
  decide +kernel

private theorem partW913k20h20_1 : entry false policyW913k20h20 20 20 136547 115134 4 999 = true := by
  decide +kernel

private theorem partW913k20h20_2 : entry false policyW913k20h20 20 20 115134 98481 4 999 = true := by
  decide +kernel

private theorem partW913k20h20_3 : entry false policyW913k20h20 20 20 98481 74125 5 999 = true := by
  decide +kernel

private theorem partW913k20h20_4 : entry false policyW913k20h20 20 20 74125 60878 5 999 = true := by
  decide +kernel

private theorem partW913k20h20_5 : entry false policyW913k20h20 20 20 60878 53613 5 999 = true := by
  decide +kernel

private theorem partW913k20h20_6 : entry false policyW913k20h20 20 20 53613 49458 5 999 = true := by
  decide +kernel

private theorem partW913k20h20_7 : entry false policyW913k20h20 20 20 49458 46876 5 999 = true := by
  decide +kernel

private theorem partW913k20h20_8 : entry false policyW913k20h20 20 20 46876 45467 5 999 = true := by
  decide +kernel

private theorem partW913k20h20_9 : entry false policyW913k20h20 20 20 45467 42988 5 0 = true := by
  decide +kernel

private theorem partW913k20h20_10 : entry false policyW913k20h20 20 20 42988 38770 5 0 = true := by
  decide +kernel

private theorem partW913k20h20_11 : entry false policyW913k20h20 20 20 38770 31245 5 0 = true := by
  decide +kernel

private theorem partW913k20h20_12 : entry false policyW913k20h20 20 20 31245 17495 5 0 = true := by
  decide +kernel

private theorem partW913k20h20_13 : entry false policyW913k20h20 20 20 17495 0 3 0 = true := by
  decide +kernel

private theorem coverW913k20h20 : Covers false policyW913k20h20 20 20 :=
  ChainAt.cons partW913k20h20_0 (ChainAt.cons partW913k20h20_1 (ChainAt.cons partW913k20h20_2 (ChainAt.cons partW913k20h20_3 (ChainAt.cons partW913k20h20_4 (ChainAt.cons partW913k20h20_5 (ChainAt.cons partW913k20h20_6 (ChainAt.cons partW913k20h20_7 (ChainAt.cons partW913k20h20_8 (ChainAt.cons partW913k20h20_9 (ChainAt.cons partW913k20h20_10 (ChainAt.cons partW913k20h20_11 (ChainAt.cons partW913k20h20_12 (ChainAt.endAt partW913k20h20_13)))))))))))))

theorem rangeW913k20h20 : Section false 913 924 20 20 :=
  section_of (p:=7446) (u:=96993) (P:=45832) coverW913k20h20 tollW913k20h20 gainW913k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
