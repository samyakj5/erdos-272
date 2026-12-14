module

public import Conjectures.Erdos272.ZipCheck

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 400 to 449, witness sizes 27 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS400k27h31 : Mid.Policy := ⟨400, 449, 39, 27, 21597, 120270, false⟩

private theorem gainS400k27h31 : WorstPoint.Gram.checkGain true 27 66750 400 50 = true := by
  decide +kernel

private theorem tollS400k27h31 : WorstPoint.crestToll policyS400k27h31 32 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS400k27h31_0 : entry true policyS400k27h31 27 31 254000 137719 4 1000 0 1000000 = true := by
  exact Zip.certify 0x20000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000011200000112000001110000071100000fff00000fff 0x0 (by decide +kernel)

private theorem partS400k27h31_1 : entry true policyS400k27h31 27 31 137719 43986 4 4844360435845012 0 1000000 = true := by
  exact Zip.certify 0x20000000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000011200000102000001120000044400000ccc00000ccc 0x0 (by decide +kernel)

private theorem partS400k27h31_2 : entry true policyS400k27h31 27 31 43986 0 2 322000644844236 0 1000000 = true := by
  exact Zip.certify 0x20000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000020000000200000002000000040000000c 0x0 (by decide +kernel)

private theorem coverS400k27h31 : Covers true policyS400k27h31 27 31 :=
  ChainAt.cons partS400k27h31_0 (ChainAt.cons partS400k27h31_1 (ChainAt.endAt partS400k27h31_2))

theorem rangeS400k27h31 : Section true 400 449 27 31 :=
  section_of (N:=400) (M:=449) (k:=27) (H:=31) (p:=21597) (u:=120270) (P:=66750) coverS400k27h31 tollS400k27h31 gainS400k27h31
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
