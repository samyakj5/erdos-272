module

public import Conjectures.Erdos272.FuseCheck

public import Conjectures.Erdos272.TidalChain

/-! Refined column bounds for boards 369 to 399, witness sizes 25 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.TidalCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyW43d0n369k25h28 : Mid.Policy := ⟨369, 399, 43, 0, 21463, 104201, false⟩

private theorem gainW43d0n369k25h28 : WorstPoint.Gram.checkGain false 25 34100 369 31 = true := by
  decide +kernel

private theorem tollW43d0n369k25h28 : WorstPoint.crestToll policyW43d0n369k25h28 28 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW43d0n369k25h28_0 : entry false policyW43d0n369k25h28 25 28 254000 176000 5 1000 0 1000000 = true := by
  exact Fuse.certify 0x20000000020000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200001112000011120000111100007711000077ff0000ffff 0x0 (by decide +kernel)

private theorem partW43d0n369k25h28_1 : entry false policyW43d0n369k25h28 25 28 176000 110000 5 4950164435844248 0 1000000 = true := by
  exact Fuse.certify 0x2000000002000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000111200001112000011120000744100007ccc0000fccc 0x0 (by decide +kernel)

private theorem partW43d0n369k25h28_2 : entry false policyW43d0n369k25h28 25 28 110000 39236 5 3442006885336760 0 1000000 = true := by
  exact Fuse.certify 0x20000000020000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200001102000010020000111200004112000044440000cccc 0x0 (by decide +kernel)

private theorem partW43d0n369k25h28_3 : entry false policyW43d0n369k25h28 25 28 39236 0 2 798992 0 1000000 = true := by
  exact Fuse.certify 0x20000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000010000000c 0x0 (by decide +kernel)

private theorem coverW43d0n369k25h28 : Covers false policyW43d0n369k25h28 25 28 :=
  ChainAt.cons partW43d0n369k25h28_0 (ChainAt.cons partW43d0n369k25h28_1 (ChainAt.cons partW43d0n369k25h28_2 (ChainAt.endAt partW43d0n369k25h28_3)))

theorem rangeW43d0n369k25h28 : Section false 43 0 369 399 25 28 :=
  section_of (R:=43) (δ:=0) (N:=369) (M:=399) (k:=25) (H:=28) (p:=21463) (u:=104201) (P:=34100) coverW43d0n369k25h28 tollW43d0n369k25h28 gainW43d0n369k25h28
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.TidalCheck
