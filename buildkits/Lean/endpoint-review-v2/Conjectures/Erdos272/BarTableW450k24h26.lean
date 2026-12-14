module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k24h26 : Mid.Policy := ⟨450, 499, 36, 24, 17469, 103080, false⟩

private theorem gainW450k24h26 : WorstPoint.Gram.checkGain false 24 39292 450 50 = true := by
  decide +kernel

private theorem tollW450k24h26 : WorstPoint.crestToll policyW450k24h26 26 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k24h26_0 : entry false policyW450k24h26 24 26 254000 209588 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW450k24h26_1 : entry false policyW450k24h26 24 26 209588 175845 5 111535947766 0 1000000 = true := by
  decide +kernel

private theorem partW450k24h26_2 : entry false policyW450k24h26 24 26 175845 140927 5 219463901818 0 1000000 = true := by
  decide +kernel

private theorem partW450k24h26_3 : entry false policyW450k24h26 24 26 140927 105285 5 336405843014 0 1000000 = true := by
  decide +kernel

private theorem partW450k24h26_4 : entry false policyW450k24h26 24 26 105285 53672 5 1302908 0 1000000 = true := by
  decide +kernel

private theorem partW450k24h26_5 : entry false policyW450k24h26 24 26 53672 0 4 931690 0 1000000 = true := by
  decide +kernel

private theorem coverW450k24h26 : Covers false policyW450k24h26 24 26 :=
  ChainAt.cons partW450k24h26_0 (ChainAt.cons partW450k24h26_1 (ChainAt.cons partW450k24h26_2 (ChainAt.cons partW450k24h26_3 (ChainAt.cons partW450k24h26_4 (ChainAt.endAt partW450k24h26_5)))))

theorem rangeW450k24h26 : Section false 450 499 24 26 :=
  section_of (N:=450) (M:=499) (k:=24) (H:=26) (p:=17469) (u:=103080) (P:=39292) coverW450k24h26 tollW450k24h26 gainW450k24h26
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
