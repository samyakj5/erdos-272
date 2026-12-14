module

public import Conjectures.Erdos272.FuseCheck

public import Conjectures.Erdos272.TidalChain

/-! Refined column bounds for boards 369 to 399, witness sizes 29 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.TidalCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyW43d0n369k29h31 : Mid.Policy := ⟨369, 399, 43, 0, 22648, 101273, false⟩

private theorem gainW43d0n369k29h31 : WorstPoint.Gram.checkGain false 29 29427 369 31 = true := by
  decide +kernel

private theorem tollW43d0n369k29h31 : WorstPoint.crestToll policyW43d0n369k29h31 31 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW43d0n369k29h31_0 : entry false policyW43d0n369k29h31 29 31 254000 136227 4 1000 0 1000000 = true := by
  exact Fuse.certify 0x200000000200000002000000020000000200000002000000020000000200000002000000020000011200000112000001110000077700000fff 0x0 (by decide +kernel)

private theorem partW43d0n369k29h31_1 : entry false policyW43d0n369k29h31 29 31 136227 48461 4 4210008421487236 0 1000000 = true := by
  exact Fuse.certify 0x200000000200000002000000020000000200000002000000020000000200000002000000020000010200000112000004120000044400000ccc 0x0 (by decide +kernel)

private theorem partW43d0n369k29h31_2 : entry false policyW43d0n369k29h31 29 31 48461 0 2 260000520887484 0 1000000 = true := by
  exact Fuse.certify 0x20000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000010000000c 0x0 (by decide +kernel)

private theorem coverW43d0n369k29h31 : Covers false policyW43d0n369k29h31 29 31 :=
  ChainAt.cons partW43d0n369k29h31_0 (ChainAt.cons partW43d0n369k29h31_1 (ChainAt.endAt partW43d0n369k29h31_2))

theorem rangeW43d0n369k29h31 : Section false 43 0 369 399 29 31 :=
  section_of (R:=43) (δ:=0) (N:=369) (M:=399) (k:=29) (H:=31) (p:=22648) (u:=101273) (P:=29427) coverW43d0n369k29h31 tollW43d0n369k29h31 gainW43d0n369k29h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.TidalCheck
