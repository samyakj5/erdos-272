module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 689, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k27h31 : Mid.Policy := ⟨632, 689, 8, 5, 13845, 101974, false⟩

private theorem gainW632k27h31 : WorstPoint.Gram.checkGain false 27 49227 632 58 = true := by
  decide +kernel

private theorem tollW632k27h31 : WorstPoint.hitToll policyW632k27h31 31 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k27h31_0 : entry false policyW632k27h31 27 31 254000 135372 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k27h31_1 : entry false policyW632k27h31 27 31 135372 95192 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k27h31_2 : entry false policyW632k27h31 27 31 95192 49739 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k27h31_3 : entry false policyW632k27h31 27 31 49739 1973 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW632k27h31_4 : entry false policyW632k27h31 27 31 1973 0 1 1 0 1000000 = true := by
  decide +kernel

private theorem coverW632k27h31 : Covers false policyW632k27h31 27 31 :=
  ChainAt.cons partW632k27h31_0 (ChainAt.cons partW632k27h31_1 (ChainAt.cons partW632k27h31_2 (ChainAt.cons partW632k27h31_3 (ChainAt.endAt partW632k27h31_4))))

theorem rangeW632k27h31 : Section false 632 689 27 31 :=
  section_of (p:=13845) (u:=101974) (P:=49227) coverW632k27h31 tollW632k27h31 gainW632k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
