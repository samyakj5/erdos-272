module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 24 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k24h25 : Mid.Policy := ⟨850, 899, 7, 5, 9385, 102448, false⟩

private theorem gainS850k24h25 : WorstPoint.Gram.checkGain true 24 64348 850 50 = true := by
  decide +kernel

private theorem tollS850k24h25 : WorstPoint.hitToll policyS850k24h25 26 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k24h25_0 : entry true policyS850k24h25 24 25 254000 149484 6 999 = true := by
  decide +kernel

private theorem partS850k24h25_1 : entry true policyS850k24h25 24 25 149484 128144 6 0 = true := by
  decide +kernel

private theorem partS850k24h25_2 : entry true policyS850k24h25 24 25 128144 107737 6 0 = true := by
  decide +kernel

private theorem partS850k24h25_3 : entry true policyS850k24h25 24 25 107737 78758 6 0 = true := by
  decide +kernel

private theorem partS850k24h25_4 : entry true policyS850k24h25 24 25 78758 46239 5 0 = true := by
  decide +kernel

private theorem partS850k24h25_5 : entry true policyS850k24h25 24 25 46239 6390 5 0 = true := by
  decide +kernel

private theorem partS850k24h25_6 : entry true policyS850k24h25 24 25 6390 0 1 1 = true := by
  decide +kernel

private theorem coverS850k24h25 : Covers true policyS850k24h25 24 25 :=
  ChainAt.cons partS850k24h25_0 (ChainAt.cons partS850k24h25_1 (ChainAt.cons partS850k24h25_2 (ChainAt.cons partS850k24h25_3 (ChainAt.cons partS850k24h25_4 (ChainAt.cons partS850k24h25_5 (ChainAt.endAt partS850k24h25_6))))))

theorem rangeS850k24h25 : Section true 850 899 24 25 :=
  section_of (p:=9385) (u:=102448) (P:=64348) coverS850k24h25 tollS850k24h25 gainS850k24h25
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
