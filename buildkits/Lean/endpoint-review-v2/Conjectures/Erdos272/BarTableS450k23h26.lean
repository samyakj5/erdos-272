module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 23 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k23h26 : Mid.Policy := ⟨450, 499, 36, 23, 17890, 112058, false⟩

private theorem gainS450k23h26 : WorstPoint.Gram.checkGain true 23 57212 450 50 = true := by
  decide +kernel

private theorem tollS450k23h26 : WorstPoint.crestToll policyS450k23h26 27 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k23h26_0 : entry true policyS450k23h26 23 26 254000 201132 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partS450k23h26_1 : entry true policyS450k23h26 23 26 201132 160579 5 131499930408 0 1000000 = true := by
  decide +kernel

private theorem partS450k23h26_2 : entry true policyS450k23h26 23 26 160579 116007 5 262871870764 0 1000000 = true := by
  decide +kernel

private theorem partS450k23h26_3 : entry true policyS450k23h26 23 26 116007 60218 5 1367394 0 1000000 = true := by
  decide +kernel

private theorem partS450k23h26_4 : entry true policyS450k23h26 23 26 60218 0 4 986576 0 1000000 = true := by
  decide +kernel

private theorem coverS450k23h26 : Covers true policyS450k23h26 23 26 :=
  ChainAt.cons partS450k23h26_0 (ChainAt.cons partS450k23h26_1 (ChainAt.cons partS450k23h26_2 (ChainAt.cons partS450k23h26_3 (ChainAt.endAt partS450k23h26_4))))

theorem rangeS450k23h26 : Section true 450 499 23 26 :=
  section_of (N:=450) (M:=499) (k:=23) (H:=26) (p:=17890) (u:=112058) (P:=57212) coverS450k23h26 tollS450k23h26 gainS450k23h26
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
