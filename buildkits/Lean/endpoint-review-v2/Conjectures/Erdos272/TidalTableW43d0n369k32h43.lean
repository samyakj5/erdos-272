module

public import Conjectures.Erdos272.FuseCheck

public import Conjectures.Erdos272.TidalChain

/-! Refined column bounds for boards 369 to 399, witness sizes 32 to 43. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.TidalCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyW43d0n369k32h43 : Mid.Policy := ⟨369, 399, 43, 0, 25736, 97000, false⟩

private theorem gainW43d0n369k32h43 : WorstPoint.Gram.checkGain false 32 22607 369 31 = true := by
  decide +kernel

private theorem tollW43d0n369k32h43 : WorstPoint.crestToll policyW43d0n369k32h43 43 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW43d0n369k32h43_0 : entry false policyW43d0n369k32h43 32 43 254000 118223 4 1000 0 1000000 = true := by
  exact Fuse.certify 0x20000000002000000020000000200000002000000020000000200000002000000020000000200000112000001110000077700000fff 0x0 (by decide +kernel)

private theorem partW43d0n369k32h43_1 : entry false policyW43d0n369k32h43 32 43 118223 17404 5 2040004081384052 0 1000000 = true := by
  exact Fuse.certify 0x2000000000200000002000000020000000200000002000000020000000200000002000010020000100200001112000044440000cccc 0x0 (by decide +kernel)

private theorem partW43d0n369k32h43_2 : entry false policyW43d0n369k32h43 32 43 17404 0 2 534366 0 1000000 = true := by
  exact Fuse.certify 0x2000000020000000200000002000000020000000200000002000000020000000200000002000000020000000100000005 0x0 (by decide +kernel)

private theorem coverW43d0n369k32h43 : Covers false policyW43d0n369k32h43 32 43 :=
  ChainAt.cons partW43d0n369k32h43_0 (ChainAt.cons partW43d0n369k32h43_1 (ChainAt.endAt partW43d0n369k32h43_2))

theorem rangeW43d0n369k32h43 : Section false 43 0 369 399 32 43 :=
  section_of (R:=43) (δ:=0) (N:=369) (M:=399) (k:=32) (H:=43) (p:=25736) (u:=97000) (P:=22607) coverW43d0n369k32h43 tollW43d0n369k32h43 gainW43d0n369k32h43
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.TidalCheck
