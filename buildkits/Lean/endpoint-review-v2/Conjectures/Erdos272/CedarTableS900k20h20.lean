module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 949, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k20h20 : Mid.Policy := ⟨900, 949, 8, 5, 8007, 98663, false⟩

private theorem gainS900k20h20 : WorstPoint.Gram.checkGain true 20 53269 900 50 = true := by
  decide +kernel

private theorem tollS900k20h20 : WorstPoint.hitToll policyS900k20h20 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k20h20_0 : entry true policyS900k20h20 20 20 254000 134281 4 1 = true := by
  decide +kernel

private theorem partS900k20h20_1 : entry true policyS900k20h20 20 20 134281 117571 4 1 = true := by
  decide +kernel

private theorem partS900k20h20_2 : entry true policyS900k20h20 20 20 117571 102354 5 1 = true := by
  decide +kernel

private theorem partS900k20h20_3 : entry true policyS900k20h20 20 20 102354 77380 5 999 = true := by
  decide +kernel

private theorem partS900k20h20_4 : entry true policyS900k20h20 20 20 77380 64551 5 999 = true := by
  decide +kernel

private theorem partS900k20h20_5 : entry true policyS900k20h20 20 20 64551 57749 5 999 = true := by
  decide +kernel

private theorem partS900k20h20_6 : entry true policyS900k20h20 20 20 57749 53988 5 999 = true := by
  decide +kernel

private theorem partS900k20h20_7 : entry true policyS900k20h20 20 20 53988 50366 5 0 = true := by
  decide +kernel

private theorem partS900k20h20_8 : entry true policyS900k20h20 20 20 50366 44537 5 0 = true := by
  decide +kernel

private theorem partS900k20h20_9 : entry true policyS900k20h20 20 20 44537 34938 5 0 = true := by
  decide +kernel

private theorem partS900k20h20_10 : entry true policyS900k20h20 20 20 34938 18527 5 0 = true := by
  decide +kernel

private theorem partS900k20h20_11 : entry true policyS900k20h20 20 20 18527 0 3 0 = true := by
  decide +kernel

private theorem coverS900k20h20 : Covers true policyS900k20h20 20 20 :=
  ChainAt.cons partS900k20h20_0 (ChainAt.cons partS900k20h20_1 (ChainAt.cons partS900k20h20_2 (ChainAt.cons partS900k20h20_3 (ChainAt.cons partS900k20h20_4 (ChainAt.cons partS900k20h20_5 (ChainAt.cons partS900k20h20_6 (ChainAt.cons partS900k20h20_7 (ChainAt.cons partS900k20h20_8 (ChainAt.cons partS900k20h20_9 (ChainAt.cons partS900k20h20_10 (ChainAt.endAt partS900k20h20_11)))))))))))

theorem rangeS900k20h20 : Section true 900 949 20 20 :=
  section_of (p:=8007) (u:=98663) (P:=53269) coverS900k20h20 tollS900k20h20 gainS900k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
