module

public import Conjectures.Erdos272.FuseCheck

public import Conjectures.Erdos272.TidalChain

/-! Refined column bounds for boards 369 to 399, witness sizes 32 to 43. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.TidalCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS43d0n369k32h43 : Mid.Policy := ⟨369, 399, 43, 0, 25866, 131812, false⟩

private theorem gainS43d0n369k32h43 : WorstPoint.Gram.checkGain true 32 78167 369 31 = true := by
  decide +kernel

private theorem tollS43d0n369k32h43 : WorstPoint.crestToll policyS43d0n369k32h43 44 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS43d0n369k32h43_0 : entry true policyS43d0n369k32h43 32 43 254000 75000 4 1000 0 1000000 = true := by
  exact Fuse.certify 0x20000000020000000200000002000000020000000200000002000000020000000200000112000001110000077700000fff 0x0 (by decide +kernel)

private theorem partS43d0n369k32h43_1 : entry true policyS43d0n369k32h43 32 43 75000 0 2 440000881102554 0 1000000 = true := by
  exact Fuse.certify 0x2000000020000000200000002000000020000000200000002000000020000000200000002000000040000000c 0x0 (by decide +kernel)

private theorem coverS43d0n369k32h43 : Covers true policyS43d0n369k32h43 32 43 :=
  ChainAt.cons partS43d0n369k32h43_0 (ChainAt.endAt partS43d0n369k32h43_1)

theorem rangeS43d0n369k32h43 : Section true 43 0 369 399 32 43 :=
  section_of (R:=43) (δ:=0) (N:=369) (M:=399) (k:=32) (H:=43) (p:=25866) (u:=131812) (P:=78167) coverS43d0n369k32h43 tollS43d0n369k32h43 gainS43d0n369k32h43
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.TidalCheck
