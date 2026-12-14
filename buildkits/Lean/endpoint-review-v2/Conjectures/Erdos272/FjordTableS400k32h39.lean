module

public import Conjectures.Erdos272.ZipCheck

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 400 to 449, witness sizes 32 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS400k32h39 : Mid.Policy := ⟨400, 449, 39, 32, 23601, 127094, false⟩

private theorem gainS400k32h39 : WorstPoint.Gram.checkGain true 32 79006 400 50 = true := by
  decide +kernel

private theorem tollS400k32h39 : WorstPoint.crestToll policyS400k32h39 40 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS400k32h39_0 : entry true policyS400k32h39 32 39 254000 89618 4 1000 0 1000000 = true := by
  exact Zip.certify 0x2000000000200000002000000020000000200000002000000020000000200000002000000020000010200000112000007110000077700000fff 0x0 (by decide +kernel)

private theorem partS400k32h39_1 : entry true policyS400k32h39 32 39 89618 0 2 2356004713204808 0 1000000 = true := by
  exact Zip.certify 0x20000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000040000000c 0x0 (by decide +kernel)

private theorem coverS400k32h39 : Covers true policyS400k32h39 32 39 :=
  ChainAt.cons partS400k32h39_0 (ChainAt.endAt partS400k32h39_1)

theorem rangeS400k32h39 : Section true 400 449 32 39 :=
  section_of (N:=400) (M:=449) (k:=32) (H:=39) (p:=23601) (u:=127094) (P:=79006) coverS400k32h39 tollS400k32h39 gainS400k32h39
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
