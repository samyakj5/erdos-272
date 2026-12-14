module

public import Conjectures.Erdos272.LagoonBluff

public import Conjectures.Erdos272.LagoonChain

/-! Refined column bounds for boards 300 to 368, witness sizes 32 to 43. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.LagoonCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS11d0n300k32h43 : Mid.Policy := ⟨300, 368, 54, 0, 32905, 134186, false⟩

private theorem gainS11d0n300k32h43 : WorstPoint.Gram.checkGain true 32 75980 300 69 = true := by
  decide +kernel

private theorem tollS11d0n300k32h43 : WorstPoint.crestToll policyS11d0n300k32h43 44 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS11d0n300k32h43_0 : entry true policyS11d0n300k32h43 32 43 254000 90697 4 1000 0 1000000 = true := by
  exact LagoonBluff.certify 0x200000000200000002000000020000000200000002000000020000000200000112000001120000077700000fff 0x0 (by decide +kernel)

private theorem partS11d0n300k32h43_1 : entry true policyS11d0n300k32h43 32 43 90697 0 2 1211306 0 1000000 = true := by
  exact LagoonBluff.certify 0x20000000200000002000000020000000200000002000000020000000200000002000000040000000c 0x0 (by decide +kernel)

private theorem coverS11d0n300k32h43 : Covers true policyS11d0n300k32h43 32 43 :=
  ChainAt.cons partS11d0n300k32h43_0 (ChainAt.endAt partS11d0n300k32h43_1)

theorem rangeS11d0n300k32h43 : Section true 11 0 300 368 32 43 :=
  section_of (R:=11) (δ:=0) (N:=300) (M:=368) (k:=32) (H:=43) (p:=32905) (u:=134186) (P:=75980) coverS11d0n300k32h43 tollS11d0n300k32h43 gainS11d0n300k32h43
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.LagoonCheck
