module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 849, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k27h31 : Mid.Policy := ⟨800, 849, 3, 2, 10921, 100612, false⟩

private theorem gainW800k27h31 : WorstPoint.Gram.checkGain false 27 54825 800 50 = true := by
  decide +kernel

private theorem tollW800k27h31 : WorstPoint.hitToll policyW800k27h31 31 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k27h31_0 : entry false policyW800k27h31 27 31 254000 139074 7 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k27h31_1 : entry false policyW800k27h31 27 31 139074 100398 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k27h31_2 : entry false policyW800k27h31 27 31 100398 56640 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k27h31_3 : entry false policyW800k27h31 27 31 56640 11145 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW800k27h31_4 : entry false policyW800k27h31 27 31 11145 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverW800k27h31 : Covers false policyW800k27h31 27 31 :=
  ChainAt.cons partW800k27h31_0 (ChainAt.cons partW800k27h31_1 (ChainAt.cons partW800k27h31_2 (ChainAt.cons partW800k27h31_3 (ChainAt.endAt partW800k27h31_4))))

theorem rangeW800k27h31 : Section false 800 849 27 31 :=
  section_of (p:=10921) (u:=100612) (P:=54825) coverW800k27h31 tollW800k27h31 gainW800k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
