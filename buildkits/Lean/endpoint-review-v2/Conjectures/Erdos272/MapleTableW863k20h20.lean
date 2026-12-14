module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 863 to 868, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW863k20h20 : Mid.Policy := ⟨863, 868, 7, 5, 7856, 97526, false⟩

private theorem gainW863k20h20 : WorstPoint.Gram.checkGain false 20 45221 863 6 = true := by
  decide +kernel

private theorem tollW863k20h20 : WorstPoint.hitToll policyW863k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW863k20h20_0 : entry false policyW863k20h20 20 20 254000 122156 5 999 = true := by
  decide +kernel

private theorem partW863k20h20_1 : entry false policyW863k20h20 20 20 122156 92533 5 999 = true := by
  decide +kernel

private theorem partW863k20h20_2 : entry false policyW863k20h20 20 20 92533 74207 5 999 = true := by
  decide +kernel

private theorem partW863k20h20_3 : entry false policyW863k20h20 20 20 74207 64259 5 999 = true := by
  decide +kernel

private theorem partW863k20h20_4 : entry false policyW863k20h20 20 20 64259 58608 5 999 = true := by
  decide +kernel

private theorem partW863k20h20_5 : entry false policyW863k20h20 20 20 58608 55496 5 999 = true := by
  decide +kernel

private theorem partW863k20h20_6 : entry false policyW863k20h20 20 20 55496 53586 5 999 = true := by
  decide +kernel

private theorem partW863k20h20_7 : entry false policyW863k20h20 20 20 53586 52398 5 999 = true := by
  decide +kernel

private theorem partW863k20h20_8 : entry false policyW863k20h20 20 20 52398 51764 5 999 = true := by
  decide +kernel

private theorem partW863k20h20_9 : entry false policyW863k20h20 20 20 51764 50909 5 0 = true := by
  decide +kernel

private theorem partW863k20h20_10 : entry false policyW863k20h20 20 20 50909 49552 5 0 = true := by
  decide +kernel

private theorem partW863k20h20_11 : entry false policyW863k20h20 20 20 49552 47291 5 0 = true := by
  decide +kernel

private theorem partW863k20h20_12 : entry false policyW863k20h20 20 20 47291 43386 5 0 = true := by
  decide +kernel

private theorem partW863k20h20_13 : entry false policyW863k20h20 20 20 43386 36958 5 0 = true := by
  decide +kernel

private theorem partW863k20h20_14 : entry false policyW863k20h20 20 20 36958 25862 5 0 = true := by
  decide +kernel

private theorem partW863k20h20_15 : entry false policyW863k20h20 20 20 25862 4885 4 0 = true := by
  decide +kernel

private theorem partW863k20h20_16 : entry false policyW863k20h20 20 20 4885 0 1 1 = true := by
  decide +kernel

private theorem coverW863k20h20 : Covers false policyW863k20h20 20 20 :=
  ChainAt.cons partW863k20h20_0 (ChainAt.cons partW863k20h20_1 (ChainAt.cons partW863k20h20_2 (ChainAt.cons partW863k20h20_3 (ChainAt.cons partW863k20h20_4 (ChainAt.cons partW863k20h20_5 (ChainAt.cons partW863k20h20_6 (ChainAt.cons partW863k20h20_7 (ChainAt.cons partW863k20h20_8 (ChainAt.cons partW863k20h20_9 (ChainAt.cons partW863k20h20_10 (ChainAt.cons partW863k20h20_11 (ChainAt.cons partW863k20h20_12 (ChainAt.cons partW863k20h20_13 (ChainAt.cons partW863k20h20_14 (ChainAt.cons partW863k20h20_15 (ChainAt.endAt partW863k20h20_16))))))))))))))))

theorem rangeW863k20h20 : Section false 863 868 20 20 :=
  section_of (p:=7856) (u:=97526) (P:=45221) coverW863k20h20 tollW863k20h20 gainW863k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
