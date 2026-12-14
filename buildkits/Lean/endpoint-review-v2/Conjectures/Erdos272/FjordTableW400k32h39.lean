module

public import Conjectures.Erdos272.ZipCheck

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 400 to 449, witness sizes 32 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyW400k32h39 : Mid.Policy := ⟨400, 449, 39, 32, 23489, 98213, false⟩

private theorem gainW400k32h39 : WorstPoint.Gram.checkGain false 32 27135 400 50 = true := by
  decide +kernel

private theorem tollW400k32h39 : WorstPoint.crestToll policyW400k32h39 39 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW400k32h39_0 : entry false policyW400k32h39 32 39 254000 123657 5 1000 0 1000000 = true := by
  exact Zip.certify 0x20000000020000000020000000200000002000000020000000200000002000000020000000200000002000011120000111200007711000077770000ffff 0x0 (by decide +kernel)

private theorem partW400k32h39_1 : entry false policyW400k32h39 32 39 123657 26189 5 2846005693414442 0 1000000 = true := by
  exact Zip.certify 0x20000000020000000020000000200000002000000020000000200000002000000020000000200000002000011020000110200001112000044440000cccc 0x0 (by decide +kernel)

private theorem partW400k32h39_2 : entry false policyW400k32h39 32 39 26189 0 2 652322 0 1000000 = true := by
  exact Zip.certify 0x20000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000010000000d 0x0 (by decide +kernel)

private theorem coverW400k32h39 : Covers false policyW400k32h39 32 39 :=
  ChainAt.cons partW400k32h39_0 (ChainAt.cons partW400k32h39_1 (ChainAt.endAt partW400k32h39_2))

theorem rangeW400k32h39 : Section false 400 449 32 39 :=
  section_of (N:=400) (M:=449) (k:=32) (H:=39) (p:=23489) (u:=98213) (P:=27135) coverW400k32h39 tollW400k32h39 gainW400k32h39
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
