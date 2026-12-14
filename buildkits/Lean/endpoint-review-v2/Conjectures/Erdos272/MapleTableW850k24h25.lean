module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 24 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k24h25 : Mid.Policy := ⟨850, 899, 7, 5, 9315, 99082, false⟩

private theorem gainW850k24h25 : WorstPoint.Gram.checkGain false 24 52245 850 50 = true := by
  decide +kernel

private theorem tollW850k24h25 : WorstPoint.hitToll policyW850k24h25 25 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k24h25_0 : entry false policyW850k24h25 24 25 254000 154373 6 999 = true := by
  decide +kernel

private theorem partW850k24h25_1 : entry false policyW850k24h25 24 25 154373 142893 6 999 = true := by
  decide +kernel

private theorem partW850k24h25_2 : entry false policyW850k24h25 24 25 142893 137451 6 0 = true := by
  decide +kernel

private theorem partW850k24h25_3 : entry false policyW850k24h25 24 25 137451 131805 6 0 = true := by
  decide +kernel

private theorem partW850k24h25_4 : entry false policyW850k24h25 24 25 131805 126256 6 0 = true := by
  decide +kernel

private theorem partW850k24h25_5 : entry false policyW850k24h25 24 25 126256 120570 6 0 = true := by
  decide +kernel

private theorem partW850k24h25_6 : entry false policyW850k24h25 24 25 120570 108971 6 0 = true := by
  decide +kernel

private theorem partW850k24h25_7 : entry false policyW850k24h25 24 25 108971 93631 6 0 = true := by
  decide +kernel

private theorem partW850k24h25_8 : entry false policyW850k24h25 24 25 93631 75641 6 0 = true := by
  decide +kernel

private theorem partW850k24h25_9 : entry false policyW850k24h25 24 25 75641 53629 5 0 = true := by
  decide +kernel

private theorem partW850k24h25_10 : entry false policyW850k24h25 24 25 53629 25671 5 0 = true := by
  decide +kernel

private theorem partW850k24h25_11 : entry false policyW850k24h25 24 25 25671 0 3 0 = true := by
  decide +kernel

private theorem coverW850k24h25 : Covers false policyW850k24h25 24 25 :=
  ChainAt.cons partW850k24h25_0 (ChainAt.cons partW850k24h25_1 (ChainAt.cons partW850k24h25_2 (ChainAt.cons partW850k24h25_3 (ChainAt.cons partW850k24h25_4 (ChainAt.cons partW850k24h25_5 (ChainAt.cons partW850k24h25_6 (ChainAt.cons partW850k24h25_7 (ChainAt.cons partW850k24h25_8 (ChainAt.cons partW850k24h25_9 (ChainAt.cons partW850k24h25_10 (ChainAt.endAt partW850k24h25_11)))))))))))

theorem rangeW850k24h25 : Section false 850 899 24 25 :=
  section_of (p:=9315) (u:=99082) (P:=52245) coverW850k24h25 tollW850k24h25 gainW850k24h25
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
