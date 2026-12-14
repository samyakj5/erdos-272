module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k13h13 : Mid.Policy := ⟨800, 849, 3, 2, 6657, 92729, false⟩

private theorem gainW800k13h13 : WorstPoint.Gram.checkGain false 13 28052 800 50 = true := by
  decide +kernel

private theorem tollW800k13h13 : WorstPoint.hitToll policyW800k13h13 13 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k13h13_0 : entry false policyW800k13h13 13 13 254000 101044 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k13h13_1 : entry false policyW800k13h13 13 13 101044 61412 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k13h13_2 : entry false policyW800k13h13 13 13 61412 39534 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k13h13_3 : entry false policyW800k13h13 13 13 39534 24219 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k13h13_4 : entry false policyW800k13h13 13 13 24219 13231 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k13h13_5 : entry false policyW800k13h13 13 13 13231 0 3 999 0 1000000 = true := by
  decide +kernel

private theorem coverW800k13h13 : Covers false policyW800k13h13 13 13 :=
  ChainAt.cons partW800k13h13_0 (ChainAt.cons partW800k13h13_1 (ChainAt.cons partW800k13h13_2 (ChainAt.cons partW800k13h13_3 (ChainAt.cons partW800k13h13_4 (ChainAt.endAt partW800k13h13_5)))))

theorem rangeW800k13h13 : Section false 800 849 13 13 :=
  section_of (p:=6657) (u:=92729) (P:=28052) coverW800k13h13 tollW800k13h13 gainW800k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
