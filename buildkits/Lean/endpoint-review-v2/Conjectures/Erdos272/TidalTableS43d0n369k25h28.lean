module

public import Conjectures.Erdos272.FuseCheck

public import Conjectures.Erdos272.TidalChain

/-! Refined column bounds for boards 369 to 399, witness sizes 25 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.TidalCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS43d0n369k25h28 : Mid.Policy := ⟨369, 399, 43, 0, 21924, 121214, false⟩

private theorem gainS43d0n369k25h28 : WorstPoint.Gram.checkGain true 25 61253 369 31 = true := by
  decide +kernel

private theorem tollS43d0n369k25h28 : WorstPoint.crestToll policyS43d0n369k25h28 29 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS43d0n369k25h28_0 : entry true policyS43d0n369k25h28 25 28 254000 149030 4 1000 0 1000000 = true := by
  exact Fuse.certify 0x2000000002000000002000000020000000200000002000000020000000200000002000000020000000200000002000001020000011200000111000007110000077f00000fff 0x0 (by decide +kernel)

private theorem partS43d0n369k25h28_1 : entry true policyS43d0n369k25h28 25 28 149030 61978 4 5190317939863594 0 1000000 = true := by
  exact Fuse.certify 0x200000000200000000200000002000000020000000200000002000000020000000200000002000000020000000200000102000001120000011200000444000004cc00000ccc 0x0 (by decide +kernel)

private theorem partS43d0n369k25h28_2 : entry true policyS43d0n369k25h28 25 28 61978 1723 2 1720003441004204 0 1000000 = true := by
  exact Fuse.certify 0x200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000040000000c 0x0 (by decide +kernel)

private theorem partS43d0n369k25h28_3 : entry true policyS43d0n369k25h28 25 28 1723 0 2 172706 0 1000000 = true := by
  exact Fuse.certify 0x200000002000000020000000200000002000000020000000200000002000000020000000200000002000000010000000100000001000000010000000d 0x0 (by decide +kernel)

private theorem coverS43d0n369k25h28 : Covers true policyS43d0n369k25h28 25 28 :=
  ChainAt.cons partS43d0n369k25h28_0 (ChainAt.cons partS43d0n369k25h28_1 (ChainAt.cons partS43d0n369k25h28_2 (ChainAt.endAt partS43d0n369k25h28_3)))

theorem rangeS43d0n369k25h28 : Section true 43 0 369 399 25 28 :=
  section_of (R:=43) (δ:=0) (N:=369) (M:=399) (k:=25) (H:=28) (p:=21924) (u:=121214) (P:=61253) coverS43d0n369k25h28 tollS43d0n369k25h28 gainS43d0n369k25h28
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.TidalCheck
