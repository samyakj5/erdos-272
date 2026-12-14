module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k27h31 : Mid.Policy := ⟨500, 574, 37, 27, 17507, 102257, false⟩

private theorem gainW500k27h31 : WorstPoint.Gram.checkGain false 27 42527 500 75 = true := by
  decide +kernel

private theorem tollW500k27h31 : WorstPoint.crestToll policyW500k27h31 31 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k27h31_0 : entry false policyW500k27h31 27 31 254000 183010 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW500k27h31_1 : entry false policyW500k27h31 27 31 183010 125159 5 195535911722 0 1000000 = true := by
  decide +kernel

private theorem partW500k27h31_2 : entry false policyW500k27h31 27 31 125159 70530 5 1420114 0 1000000 = true := by
  decide +kernel

private theorem partW500k27h31_3 : entry false policyW500k27h31 27 31 70530 5965 6 1067300 0 1000000 = true := by
  decide +kernel

private theorem partW500k27h31_4 : entry false policyW500k27h31 27 31 5965 0 2 313934 0 1000000 = true := by
  decide +kernel

private theorem coverW500k27h31 : Covers false policyW500k27h31 27 31 :=
  ChainAt.cons partW500k27h31_0 (ChainAt.cons partW500k27h31_1 (ChainAt.cons partW500k27h31_2 (ChainAt.cons partW500k27h31_3 (ChainAt.endAt partW500k27h31_4))))

theorem rangeW500k27h31 : Section false 500 574 27 31 :=
  section_of (N:=500) (M:=574) (k:=27) (H:=31) (p:=17507) (u:=102257) (P:=42527) coverW500k27h31 tollW500k27h31 gainW500k27h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
