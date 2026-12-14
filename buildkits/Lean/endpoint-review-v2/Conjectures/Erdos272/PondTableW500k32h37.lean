module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 32 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k32h37 : Mid.Policy := ⟨500, 574, 37, 32, 18833, 100760, false⟩

private theorem gainW500k32h37 : WorstPoint.Gram.checkGain false 32 39089 500 75 = true := by
  decide +kernel

private theorem tollW500k32h37 : WorstPoint.crestToll policyW500k32h37 37 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k32h37_0 : entry false policyW500k32h37 32 37 254000 136125 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW500k32h37_1 : entry false policyW500k32h37 32 37 136125 49870 5 1480806 0 1000000 = true := by
  decide +kernel

private theorem partW500k32h37_2 : entry false policyW500k32h37 32 37 49870 0 3 898264 0 1000000 = true := by
  decide +kernel

private theorem coverW500k32h37 : Covers false policyW500k32h37 32 37 :=
  ChainAt.cons partW500k32h37_0 (ChainAt.cons partW500k32h37_1 (ChainAt.endAt partW500k32h37_2))

theorem rangeW500k32h37 : Section false 500 574 32 37 :=
  section_of (N:=500) (M:=574) (k:=32) (H:=37) (p:=18833) (u:=100760) (P:=39089) coverW500k32h37 tollW500k32h37 gainW500k32h37
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
