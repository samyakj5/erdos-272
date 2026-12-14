module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 12 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k12h13 : Mid.Policy := ⟨850, 899, 7, 5, 6254, 91892, false⟩

private theorem gainW850k12h13 : WorstPoint.Gram.checkGain false 12 26391 850 50 = true := by
  decide +kernel

private theorem tollW850k12h13 : WorstPoint.hitToll policyW850k12h13 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k12h13_0 : entry false policyW850k12h13 12 13 254000 98697 1 1 = true := by
  decide +kernel

private theorem partW850k12h13_1 : entry false policyW850k12h13 12 13 98697 60146 2 999 = true := by
  decide +kernel

private theorem partW850k12h13_2 : entry false policyW850k12h13 12 13 60146 41368 2 999 = true := by
  decide +kernel

private theorem partW850k12h13_3 : entry false policyW850k12h13 12 13 41368 28016 3 999 = true := by
  decide +kernel

private theorem partW850k12h13_4 : entry false policyW850k12h13 12 13 28016 17898 3 999 = true := by
  decide +kernel

private theorem partW850k12h13_5 : entry false policyW850k12h13 12 13 17898 6828 3 999 = true := by
  decide +kernel

private theorem partW850k12h13_6 : entry false policyW850k12h13 12 13 6828 0 3 999 = true := by
  decide +kernel

private theorem coverW850k12h13 : Covers false policyW850k12h13 12 13 :=
  ChainAt.cons partW850k12h13_0 (ChainAt.cons partW850k12h13_1 (ChainAt.cons partW850k12h13_2 (ChainAt.cons partW850k12h13_3 (ChainAt.cons partW850k12h13_4 (ChainAt.cons partW850k12h13_5 (ChainAt.endAt partW850k12h13_6))))))

theorem rangeW850k12h13 : Section false 850 899 12 13 :=
  section_of (p:=6254) (u:=91892) (P:=26391) coverW850k12h13 tollW850k12h13 gainW850k12h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
