module

public import Conjectures.Erdos272.LagoonBluff

public import Conjectures.Erdos272.LagoonChain

/-! Refined column bounds for boards 300 to 368, witness sizes 32 to 43. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.LagoonCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyW11d0n300k32h43 : Mid.Policy := ⟨300, 368, 54, 0, 32749, 87891, false⟩

private theorem gainW11d0n300k32h43 : WorstPoint.Gram.checkGain false 32 7834 300 69 = true := by
  decide +kernel

private theorem tollW11d0n300k32h43 : WorstPoint.crestToll policyW11d0n300k32h43 43 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW11d0n300k32h43_0 : entry false policyW11d0n300k32h43 32 43 254000 145283 4 1000 0 1000000 = true := by
  exact LagoonBluff.certify 0x200000000020000000200000002000000020000000200000002000000020000000200000112000001110000077700000fff 0x0 (by decide +kernel)

private theorem partW11d0n300k32h43_1 : entry false policyW11d0n300k32h43 32 43 145283 63710 4 2288181617710638 0 1000000 = true := by
  exact LagoonBluff.certify 0x200000000020000000200000002000000020000000200000002000000020000000200000112000001110000044400000ccc 0x0 (by decide +kernel)

private theorem partW11d0n300k32h43_2 : entry false policyW11d0n300k32h43 32 43 63710 19 3 1016302 0 1000000 = true := by
  exact LagoonBluff.certify 0x200000002000000020000000200000002000000020000000200000002000000020000001200000041000000cc 0x0 (by decide +kernel)

private theorem partW11d0n300k32h43_3 : entry false policyW11d0n300k32h43 32 43 19 0 2 24104 0 1000000 = true := by
  exact LagoonBluff.certify 0x20000000200000002000000020000000200000002000000020000000200000001000000010000000100000005 0x0 (by decide +kernel)

private theorem coverW11d0n300k32h43 : Covers false policyW11d0n300k32h43 32 43 :=
  ChainAt.cons partW11d0n300k32h43_0 (ChainAt.cons partW11d0n300k32h43_1 (ChainAt.cons partW11d0n300k32h43_2 (ChainAt.endAt partW11d0n300k32h43_3)))

theorem rangeW11d0n300k32h43 : Section false 11 0 300 368 32 43 :=
  section_of (R:=11) (δ:=0) (N:=300) (M:=368) (k:=32) (H:=43) (p:=32749) (u:=87891) (P:=7834) coverW11d0n300k32h43 tollW11d0n300k32h43 gainW11d0n300k32h43
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.LagoonCheck
