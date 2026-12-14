module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 869 to 874, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW869k20h20 : Mid.Policy := ⟨869, 874, 7, 5, 7803, 97519, false⟩

private theorem gainW869k20h20 : WorstPoint.Gram.checkGain false 20 45472 869 6 = true := by
  decide +kernel

private theorem tollW869k20h20 : WorstPoint.hitToll policyW869k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW869k20h20_0 : entry false policyW869k20h20 20 20 254000 121119 5 999 = true := by
  decide +kernel

private theorem partW869k20h20_1 : entry false policyW869k20h20 20 20 121119 90923 5 999 = true := by
  decide +kernel

private theorem partW869k20h20_2 : entry false policyW869k20h20 20 20 90923 72513 5 999 = true := by
  decide +kernel

private theorem partW869k20h20_3 : entry false policyW869k20h20 20 20 72513 62388 5 999 = true := by
  decide +kernel

private theorem partW869k20h20_4 : entry false policyW869k20h20 20 20 62388 56650 5 999 = true := by
  decide +kernel

private theorem partW869k20h20_5 : entry false policyW869k20h20 20 20 56650 53424 5 999 = true := by
  decide +kernel

private theorem partW869k20h20_6 : entry false policyW869k20h20 20 20 53424 51441 5 999 = true := by
  decide +kernel

private theorem partW869k20h20_7 : entry false policyW869k20h20 20 20 51441 50356 5 999 = true := by
  decide +kernel

private theorem partW869k20h20_8 : entry false policyW869k20h20 20 20 50356 48710 5 0 = true := by
  decide +kernel

private theorem partW869k20h20_9 : entry false policyW869k20h20 20 20 48710 45875 5 0 = true := by
  decide +kernel

private theorem partW869k20h20_10 : entry false policyW869k20h20 20 20 45875 41153 5 0 = true := by
  decide +kernel

private theorem partW869k20h20_11 : entry false policyW869k20h20 20 20 41153 33128 5 0 = true := by
  decide +kernel

private theorem partW869k20h20_12 : entry false policyW869k20h20 20 20 33128 18804 5 0 = true := by
  decide +kernel

private theorem partW869k20h20_13 : entry false policyW869k20h20 20 20 18804 0 3 0 = true := by
  decide +kernel

private theorem coverW869k20h20 : Covers false policyW869k20h20 20 20 :=
  ChainAt.cons partW869k20h20_0 (ChainAt.cons partW869k20h20_1 (ChainAt.cons partW869k20h20_2 (ChainAt.cons partW869k20h20_3 (ChainAt.cons partW869k20h20_4 (ChainAt.cons partW869k20h20_5 (ChainAt.cons partW869k20h20_6 (ChainAt.cons partW869k20h20_7 (ChainAt.cons partW869k20h20_8 (ChainAt.cons partW869k20h20_9 (ChainAt.cons partW869k20h20_10 (ChainAt.cons partW869k20h20_11 (ChainAt.cons partW869k20h20_12 (ChainAt.endAt partW869k20h20_13)))))))))))))

theorem rangeW869k20h20 : Section false 869 874 20 20 :=
  section_of (p:=7803) (u:=97519) (P:=45472) coverW869k20h20 tollW869k20h20 gainW869k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
