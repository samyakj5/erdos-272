module

public import Conjectures.Erdos272.ZipCheck

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 400 to 449, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyW400k27h31 : Mid.Policy := ⟨400, 449, 39, 27, 21390, 102694, false⟩

private theorem gainW400k27h31 : WorstPoint.Gram.checkGain false 27 35183 400 50 = true := by
  decide +kernel

private theorem tollW400k27h31 : WorstPoint.crestToll policyW400k27h31 31 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW400k27h31_0 : entry false policyW400k27h31 27 31 254000 162909 5 1000 0 1000000 = true := by
  exact Zip.certify 0x200000000200000000200000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000011120000111200001111000077110000ffff0000ffff 0x0 (by decide +kernel)

private theorem partW400k27h31_1 : entry false policyW400k27h31 27 31 162909 88117 5 4742207241821978 0 1000000 = true := by
  exact Zip.certify 0x2000000002000000002000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000111200001112000011120000744400007ccc0000fccc 0x0 (by decide +kernel)

private theorem partW400k27h31_2 : entry false policyW400k27h31 27 31 88117 12600 5 2276004553194658 0 1000000 = true := by
  exact Zip.certify 0x20000000020000000020000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200001002000010020000110200001112000044440000cccc 0x0 (by decide +kernel)

private theorem partW400k27h31_3 : entry false policyW400k27h31 27 31 12600 0 2 454000 0 1000000 = true := by
  exact Zip.certify 0x20000000200000002000000020000000200000002000000020000000200000002000000020000000200000001000000010000000100000002000000010000000d 0x0 (by decide +kernel)

private theorem coverW400k27h31 : Covers false policyW400k27h31 27 31 :=
  ChainAt.cons partW400k27h31_0 (ChainAt.cons partW400k27h31_1 (ChainAt.cons partW400k27h31_2 (ChainAt.endAt partW400k27h31_3)))

theorem rangeW400k27h31 : Section false 400 449 27 31 :=
  section_of (N:=400) (M:=449) (k:=27) (H:=31) (p:=21390) (u:=102694) (P:=35183) coverW400k27h31 tollW400k27h31 gainW400k27h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
