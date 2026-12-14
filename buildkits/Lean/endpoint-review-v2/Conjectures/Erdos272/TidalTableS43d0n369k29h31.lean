module

public import Conjectures.Erdos272.FuseCheck

public import Conjectures.Erdos272.TidalChain

/-! Refined column bounds for boards 369 to 399, witness sizes 29 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.TidalCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS43d0n369k29h31 : Mid.Policy := ⟨369, 399, 43, 0, 22868, 127337, false⟩

private theorem gainS43d0n369k29h31 : WorstPoint.Gram.checkGain true 29 71025 369 31 = true := by
  decide +kernel

private theorem tollS43d0n369k29h31 : WorstPoint.crestToll policyS43d0n369k29h31 32 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS43d0n369k29h31_0 : entry true policyS43d0n369k29h31 29 31 254000 103285 4 1000 0 1000000 = true := by
  exact Fuse.certify 0x2000000000200000002000000020000000200000002000000020000000200000002000000020000010200000112000001110000077700000fff 0x0 (by decide +kernel)

private theorem partS43d0n369k29h31_1 : entry true policyS43d0n369k29h31 29 31 103285 0 3 2870005741295058 0 1000000 = true := by
  exact Fuse.certify 0x2000000020000000200000002000000020000000200000002000000020000000200000002000000020000001200000044000000cc 0x0 (by decide +kernel)

private theorem coverS43d0n369k29h31 : Covers true policyS43d0n369k29h31 29 31 :=
  ChainAt.cons partS43d0n369k29h31_0 (ChainAt.endAt partS43d0n369k29h31_1)

theorem rangeS43d0n369k29h31 : Section true 43 0 369 399 29 31 :=
  section_of (R:=43) (δ:=0) (N:=369) (M:=399) (k:=29) (H:=31) (p:=22868) (u:=127337) (P:=71025) coverS43d0n369k29h31 tollS43d0n369k29h31 gainS43d0n369k29h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.TidalCheck
