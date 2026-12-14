module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k27h31 : Mid.Policy := ⟨575, 631, 8, 5, 15019, 102179, false⟩

private theorem gainW575k27h31 : WorstPoint.Gram.checkGain false 27 46038 575 57 = true := by
  decide +kernel

private theorem tollW575k27h31 : WorstPoint.crestToll policyW575k27h31 31 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k27h31_0 : entry false policyW575k27h31 27 31 254000 133770 6 0 0 1000000 = true := by
  decide +kernel

private theorem partW575k27h31_1 : entry false policyW575k27h31 27 31 133770 92201 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW575k27h31_2 : entry false policyW575k27h31 27 31 92201 45704 5 0 0 1000000 = true := by
  decide +kernel

private theorem partW575k27h31_3 : entry false policyW575k27h31 27 31 45704 0 4 0 0 1000000 = true := by
  decide +kernel

private theorem coverW575k27h31 : Covers false policyW575k27h31 27 31 :=
  ChainAt.cons partW575k27h31_0 (ChainAt.cons partW575k27h31_1 (ChainAt.cons partW575k27h31_2 (ChainAt.endAt partW575k27h31_3)))

theorem rangeW575k27h31 : Section false 575 631 27 31 :=
  section_of (p:=15019) (u:=102179) (P:=46038) coverW575k27h31 tollW575k27h31 gainW575k27h31
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
