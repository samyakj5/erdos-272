module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW850k16h16 : Mid.Policy := ⟨850, 899, 7, 5, 7075, 94714, false⟩

private theorem gainW850k16h16 : WorstPoint.Gram.checkGain false 16 36539 850 50 = true := by
  decide +kernel

private theorem tollW850k16h16 : WorstPoint.hitToll policyW850k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW850k16h16_0 : entry false policyW850k16h16 16 16 254000 115328 3 999 = true := by
  decide +kernel

private theorem partW850k16h16_1 : entry false policyW850k16h16 16 16 115328 77926 3 999 = true := by
  decide +kernel

private theorem partW850k16h16_2 : entry false policyW850k16h16 16 16 77926 56628 4 999 = true := by
  decide +kernel

private theorem partW850k16h16_3 : entry false policyW850k16h16 16 16 56628 42610 4 999 = true := by
  decide +kernel

private theorem partW850k16h16_4 : entry false policyW850k16h16 16 16 42610 32904 4 999 = true := by
  decide +kernel

private theorem partW850k16h16_5 : entry false policyW850k16h16 16 16 32904 25842 4 999 = true := by
  decide +kernel

private theorem partW850k16h16_6 : entry false policyW850k16h16 16 16 25842 20539 4 999 = true := by
  decide +kernel

private theorem partW850k16h16_7 : entry false policyW850k16h16 16 16 20539 15166 4 999 = true := by
  decide +kernel

private theorem partW850k16h16_8 : entry false policyW850k16h16 16 16 15166 8715 4 999 = true := by
  decide +kernel

private theorem partW850k16h16_9 : entry false policyW850k16h16 16 16 8715 0 3 0 = true := by
  decide +kernel

private theorem coverW850k16h16 : Covers false policyW850k16h16 16 16 :=
  ChainAt.cons partW850k16h16_0 (ChainAt.cons partW850k16h16_1 (ChainAt.cons partW850k16h16_2 (ChainAt.cons partW850k16h16_3 (ChainAt.cons partW850k16h16_4 (ChainAt.cons partW850k16h16_5 (ChainAt.cons partW850k16h16_6 (ChainAt.cons partW850k16h16_7 (ChainAt.cons partW850k16h16_8 (ChainAt.endAt partW850k16h16_9)))))))))

theorem rangeW850k16h16 : Section false 850 899 16 16 :=
  section_of (p:=7075) (u:=94714) (P:=36539) coverW850k16h16 tollW850k16h16 gainW850k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
