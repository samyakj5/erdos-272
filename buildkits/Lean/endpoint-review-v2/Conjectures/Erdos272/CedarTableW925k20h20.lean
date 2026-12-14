module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 925 to 949, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW925k20h20 : Mid.Policy := ⟨925, 949, 8, 5, 7398, 96751, false⟩

private theorem gainW925k20h20 : WorstPoint.Gram.checkGain false 20 46014 925 25 = true := by
  decide +kernel

private theorem tollW925k20h20 : WorstPoint.hitToll policyW925k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW925k20h20_0 : entry false policyW925k20h20 20 20 254000 135316 4 999 = true := by
  decide +kernel

private theorem partW925k20h20_1 : entry false policyW925k20h20 20 20 135316 115023 4 999 = true := by
  decide +kernel

private theorem partW925k20h20_2 : entry false policyW925k20h20 20 20 115023 98299 4 999 = true := by
  decide +kernel

private theorem partW925k20h20_3 : entry false policyW925k20h20 20 20 98299 73695 5 999 = true := by
  decide +kernel

private theorem partW925k20h20_4 : entry false policyW925k20h20 20 20 73695 60453 5 999 = true := by
  decide +kernel

private theorem partW925k20h20_5 : entry false policyW925k20h20 20 20 60453 52940 5 999 = true := by
  decide +kernel

private theorem partW925k20h20_6 : entry false policyW925k20h20 20 20 52940 48511 5 999 = true := by
  decide +kernel

private theorem partW925k20h20_7 : entry false policyW925k20h20 20 20 48511 45746 5 999 = true := by
  decide +kernel

private theorem partW925k20h20_8 : entry false policyW925k20h20 20 20 45746 44171 5 999 = true := by
  decide +kernel

private theorem partW925k20h20_9 : entry false policyW925k20h20 20 20 44171 42587 5 0 = true := by
  decide +kernel

private theorem partW925k20h20_10 : entry false policyW925k20h20 20 20 42587 39896 5 0 = true := by
  decide +kernel

private theorem partW925k20h20_11 : entry false policyW925k20h20 20 20 39896 35140 5 0 = true := by
  decide +kernel

private theorem partW925k20h20_12 : entry false policyW925k20h20 20 20 35140 26448 5 0 = true := by
  decide +kernel

private theorem partW925k20h20_13 : entry false policyW925k20h20 20 20 26448 9071 5 0 = true := by
  decide +kernel

private theorem partW925k20h20_14 : entry false policyW925k20h20 20 20 9071 0 2 0 = true := by
  decide +kernel

private theorem coverW925k20h20 : Covers false policyW925k20h20 20 20 :=
  ChainAt.cons partW925k20h20_0 (ChainAt.cons partW925k20h20_1 (ChainAt.cons partW925k20h20_2 (ChainAt.cons partW925k20h20_3 (ChainAt.cons partW925k20h20_4 (ChainAt.cons partW925k20h20_5 (ChainAt.cons partW925k20h20_6 (ChainAt.cons partW925k20h20_7 (ChainAt.cons partW925k20h20_8 (ChainAt.cons partW925k20h20_9 (ChainAt.cons partW925k20h20_10 (ChainAt.cons partW925k20h20_11 (ChainAt.cons partW925k20h20_12 (ChainAt.cons partW925k20h20_13 (ChainAt.endAt partW925k20h20_14))))))))))))))

theorem rangeW925k20h20 : Section false 925 949 20 20 :=
  section_of (p:=7398) (u:=96751) (P:=46014) coverW925k20h20 tollW925k20h20 gainW925k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
