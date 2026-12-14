module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 32 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k32h37 : Mid.Policy := ⟨500, 574, 37, 32, 18952, 118958, false⟩

private theorem gainS500k32h37 : WorstPoint.Gram.checkGain true 32 80872 500 75 = true := by
  decide +kernel

private theorem tollS500k32h37 : WorstPoint.crestToll policyS500k32h37 38 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k32h37_0 : entry true policyS500k32h37 32 37 254000 109167 6 1000 0 1000000 = true := by
  decide +kernel

private theorem partS500k32h37_1 : entry true policyS500k32h37 32 37 109167 0 5 1326618 0 1000000 = true := by
  decide +kernel

private theorem coverS500k32h37 : Covers true policyS500k32h37 32 37 :=
  ChainAt.cons partS500k32h37_0 (ChainAt.endAt partS500k32h37_1)

theorem rangeS500k32h37 : Section true 500 574 32 37 :=
  section_of (N:=500) (M:=574) (k:=32) (H:=37) (p:=18952) (u:=118958) (P:=80872) coverS500k32h37 tollS500k32h37 gainS500k32h37
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
