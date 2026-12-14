module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 29 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k29h35 : Mid.Policy := ⟨850, 899, 7, 5, 10906, 106212, false⟩

private theorem gainS850k29h35 : WorstPoint.Gram.checkGain true 29 77883 850 50 = true := by
  decide +kernel

private theorem tollS850k29h35 : WorstPoint.hitToll policyS850k29h35 36 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k29h35_0 : entry true policyS850k29h35 29 35 254000 106372 7 0 = true := by
  decide +kernel

private theorem partS850k29h35_1 : entry true policyS850k29h35 29 35 106372 38394 6 0 = true := by
  decide +kernel

private theorem partS850k29h35_2 : entry true policyS850k29h35 29 35 38394 0 3 0 = true := by
  decide +kernel

private theorem coverS850k29h35 : Covers true policyS850k29h35 29 35 :=
  ChainAt.cons partS850k29h35_0 (ChainAt.cons partS850k29h35_1 (ChainAt.endAt partS850k29h35_2))

theorem rangeS850k29h35 : Section true 850 899 29 35 :=
  section_of (p:=10906) (u:=106212) (P:=77883) coverS850k29h35 tollS850k29h35 gainS850k29h35
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
