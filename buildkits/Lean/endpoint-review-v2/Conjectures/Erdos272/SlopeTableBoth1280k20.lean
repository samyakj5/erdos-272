module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1280 through 1319 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1280k20 : Mid.Policy := ⟨1280, 1319, 7, 5, 13657, 94626, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1280k20 : WorstPoint.checkGains 20 50711 1280 40 = true := by decide +kernel

private theorem partBoth1280k20_20_0 : entry policyBoth1280k20 20 20 254000 209281 1 1 = true := by decide +kernel

private theorem partBoth1280k20_20_1 : entry policyBoth1280k20 20 20 209281 116800 2 1 = true := by decide +kernel

private theorem partBoth1280k20_20_2 : entry policyBoth1280k20 20 20 116800 75712 3 1 = true := by decide +kernel

private theorem partBoth1280k20_20_3 : entry policyBoth1280k20 20 20 75712 57378 3 1 = true := by decide +kernel

private theorem partBoth1280k20_20_4 : entry policyBoth1280k20 20 20 57378 39140 4 1 = true := by decide +kernel

private theorem partBoth1280k20_20_5 : entry policyBoth1280k20 20 20 39140 28553 4 1 = true := by decide +kernel

private theorem partBoth1280k20_20_6 : entry policyBoth1280k20 20 20 28553 19480 5 1 = true := by decide +kernel

private theorem partBoth1280k20_20_7 : entry policyBoth1280k20 20 20 19480 10526 5 1 = true := by decide +kernel

private theorem partBoth1280k20_20_8 : entry policyBoth1280k20 20 20 10526 0 3 0 = true := by decide +kernel

theorem cBoth1280k20_20 : Covers policyBoth1280k20 20 20 :=
  ChainAt.cons partBoth1280k20_20_0 (ChainAt.cons partBoth1280k20_20_1 (ChainAt.cons partBoth1280k20_20_2 (ChainAt.cons partBoth1280k20_20_3 (ChainAt.cons partBoth1280k20_20_4 (ChainAt.cons partBoth1280k20_20_5 (ChainAt.cons partBoth1280k20_20_6 (ChainAt.cons partBoth1280k20_20_7 (ChainAt.endAt partBoth1280k20_20_8))))))))

theorem tableBoth1280k20 : Table policyBoth1280k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1280k20_20⟩

end Conjectures.Erdos272.ShortBound.Slope
