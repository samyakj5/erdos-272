module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW500k24h26 : Mid.Policy := ⟨500, 574, 37, 24, 16069, 101959, false⟩

private theorem gainW500k24h26 : WorstPoint.Gram.checkGain false 24 41844 500 75 = true := by
  decide +kernel

private theorem tollW500k24h26 : WorstPoint.crestToll policyW500k24h26 26 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW500k24h26_0 : entry false policyW500k24h26 24 26 254000 225419 5 1000 0 1000000 = true := by
  decide +kernel

private theorem partW500k24h26_1 : entry false policyW500k24h26 24 26 225419 201708 5 1904134 0 1000000 = true := by
  decide +kernel

private theorem partW500k24h26_2 : entry false policyW500k24h26 24 26 201708 184119 5 158557960034 0 1000000 = true := by
  decide +kernel

private theorem partW500k24h26_3 : entry false policyW500k24h26 24 26 184119 162617 5 215301936664 0 1000000 = true := by
  decide +kernel

private theorem partW500k24h26_4 : entry false policyW500k24h26 24 26 162617 139827 5 286507904538 0 1000000 = true := by
  decide +kernel

private theorem partW500k24h26_5 : entry false policyW500k24h26 24 26 139827 115191 5 364381865118 0 1000000 = true := by
  decide +kernel

private theorem partW500k24h26_6 : entry false policyW500k24h26 24 26 115191 76660 5 1362592 0 1000000 = true := by
  decide +kernel

private theorem partW500k24h26_7 : entry false policyW500k24h26 24 26 76660 29186 5 1112502 0 1000000 = true := by
  decide +kernel

private theorem partW500k24h26_8 : entry false policyW500k24h26 24 26 29186 0 2 688358 0 1000000 = true := by
  decide +kernel

private theorem coverW500k24h26 : Covers false policyW500k24h26 24 26 :=
  ChainAt.cons partW500k24h26_0 (ChainAt.cons partW500k24h26_1 (ChainAt.cons partW500k24h26_2 (ChainAt.cons partW500k24h26_3 (ChainAt.cons partW500k24h26_4 (ChainAt.cons partW500k24h26_5 (ChainAt.cons partW500k24h26_6 (ChainAt.cons partW500k24h26_7 (ChainAt.endAt partW500k24h26_8))))))))

theorem rangeW500k24h26 : Section false 500 574 24 26 :=
  section_of (N:=500) (M:=574) (k:=24) (H:=26) (p:=16069) (u:=101959) (P:=41844) coverW500k24h26 tollW500k24h26 gainW500k24h26
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
