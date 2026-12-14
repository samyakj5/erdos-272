module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 29 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k29h35 : Mid.Policy := ⟨850, 899, 7, 5, 10845, 100746, false⟩

private theorem gainW850k29h35 : WorstPoint.Gram.checkGain false 29 58230 850 50 = true := by
  decide +kernel

private theorem tollW850k29h35 : WorstPoint.hitToll policyW850k29h35 35 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k29h35_0 : entry false policyW850k29h35 29 35 254000 120117 7 0 = true := by
  decide +kernel

private theorem partW850k29h35_1 : entry false policyW850k29h35 29 35 120117 64288 6 0 = true := by
  decide +kernel

private theorem partW850k29h35_2 : entry false policyW850k29h35 29 35 64288 10506 6 0 = true := by
  decide +kernel

private theorem partW850k29h35_3 : entry false policyW850k29h35 29 35 10506 0 1 1 = true := by
  decide +kernel

private theorem coverW850k29h35 : Covers false policyW850k29h35 29 35 :=
  ChainAt.cons partW850k29h35_0 (ChainAt.cons partW850k29h35_1 (ChainAt.cons partW850k29h35_2 (ChainAt.endAt partW850k29h35_3)))

theorem rangeW850k29h35 : Section false 850 899 29 35 :=
  section_of (p:=10845) (u:=100746) (P:=58230) coverW850k29h35 tollW850k29h35 gainW850k29h35
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
