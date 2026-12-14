module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 875 to 887, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW875k20h20 : Mid.Policy := ⟨875, 887, 7, 5, 7780, 97354, false⟩

private theorem gainW875k20h20 : WorstPoint.Gram.checkGain false 20 45487 875 13 = true := by
  decide +kernel

private theorem tollW875k20h20 : WorstPoint.hitToll policyW875k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW875k20h20_0 : entry false policyW875k20h20 20 20 254000 121840 5 999 = true := by
  decide +kernel

private theorem partW875k20h20_1 : entry false policyW875k20h20 20 20 121840 91443 5 999 = true := by
  decide +kernel

private theorem partW875k20h20_2 : entry false policyW875k20h20 20 20 91443 72917 5 999 = true := by
  decide +kernel

private theorem partW875k20h20_3 : entry false policyW875k20h20 20 20 72917 62500 5 999 = true := by
  decide +kernel

private theorem partW875k20h20_4 : entry false policyW875k20h20 20 20 62500 56567 5 999 = true := by
  decide +kernel

private theorem partW875k20h20_5 : entry false policyW875k20h20 20 20 56567 53181 5 999 = true := by
  decide +kernel

private theorem partW875k20h20_6 : entry false policyW875k20h20 20 20 53181 51235 5 999 = true := by
  decide +kernel

private theorem partW875k20h20_7 : entry false policyW875k20h20 20 20 51235 50005 5 999 = true := by
  decide +kernel

private theorem partW875k20h20_8 : entry false policyW875k20h20 20 20 50005 49341 5 999 = true := by
  decide +kernel

private theorem partW875k20h20_9 : entry false policyW875k20h20 20 20 49341 48272 5 0 = true := by
  decide +kernel

private theorem partW875k20h20_10 : entry false policyW875k20h20 20 20 48272 46461 5 0 = true := by
  decide +kernel

private theorem partW875k20h20_11 : entry false policyW875k20h20 20 20 46461 43274 5 0 = true := by
  decide +kernel

private theorem partW875k20h20_12 : entry false policyW875k20h20 20 20 43274 37914 5 0 = true := by
  decide +kernel

private theorem partW875k20h20_13 : entry false policyW875k20h20 20 20 37914 28597 5 0 = true := by
  decide +kernel

private theorem partW875k20h20_14 : entry false policyW875k20h20 20 20 28597 11073 5 0 = true := by
  decide +kernel

private theorem partW875k20h20_15 : entry false policyW875k20h20 20 20 11073 0 2 0 = true := by
  decide +kernel

private theorem coverW875k20h20 : Covers false policyW875k20h20 20 20 :=
  ChainAt.cons partW875k20h20_0 (ChainAt.cons partW875k20h20_1 (ChainAt.cons partW875k20h20_2 (ChainAt.cons partW875k20h20_3 (ChainAt.cons partW875k20h20_4 (ChainAt.cons partW875k20h20_5 (ChainAt.cons partW875k20h20_6 (ChainAt.cons partW875k20h20_7 (ChainAt.cons partW875k20h20_8 (ChainAt.cons partW875k20h20_9 (ChainAt.cons partW875k20h20_10 (ChainAt.cons partW875k20h20_11 (ChainAt.cons partW875k20h20_12 (ChainAt.cons partW875k20h20_13 (ChainAt.cons partW875k20h20_14 (ChainAt.endAt partW875k20h20_15)))))))))))))))

theorem rangeW875k20h20 : Section false 875 887 20 20 :=
  section_of (p:=7780) (u:=97354) (P:=45487) coverW875k20h20 tollW875k20h20 gainW875k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
