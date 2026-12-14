module

public import Conjectures.Erdos272.MapleChain

/-! Refined column bounds for boards 850 to 899, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.MapleCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS850k20h20 : Mid.Policy := ⟨850, 899, 7, 5, 8471, 99373, false⟩

private theorem gainS850k20h20 : WorstPoint.Gram.checkGain true 20 53292 850 50 = true := by
  decide +kernel

private theorem tollS850k20h20 : WorstPoint.hitToll policyS850k20h20 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS850k20h20_0 : entry true policyS850k20h20 20 20 254000 125892 5 999 = true := by
  decide +kernel

private theorem partS850k20h20_1 : entry true policyS850k20h20 20 20 125892 102096 5 999 = true := by
  decide +kernel

private theorem partS850k20h20_2 : entry true policyS850k20h20 20 20 102096 81806 5 999 = true := by
  decide +kernel

private theorem partS850k20h20_3 : entry true policyS850k20h20 20 20 81806 70880 5 999 = true := by
  decide +kernel

private theorem partS850k20h20_4 : entry true policyS850k20h20 20 20 70880 65013 5 999 = true := by
  decide +kernel

private theorem partS850k20h20_5 : entry true policyS850k20h20 20 20 65013 61834 5 999 = true := by
  decide +kernel

private theorem partS850k20h20_6 : entry true policyS850k20h20 20 20 61834 60046 5 999 = true := by
  decide +kernel

private theorem partS850k20h20_7 : entry true policyS850k20h20 20 20 60046 57762 5 0 = true := by
  decide +kernel

private theorem partS850k20h20_8 : entry true policyS850k20h20 20 20 57762 54228 5 0 = true := by
  decide +kernel

private theorem partS850k20h20_9 : entry true policyS850k20h20 20 20 54228 48745 5 0 = true := by
  decide +kernel

private theorem partS850k20h20_10 : entry true policyS850k20h20 20 20 48745 40001 5 0 = true := by
  decide +kernel

private theorem partS850k20h20_11 : entry true policyS850k20h20 20 20 40001 25845 5 0 = true := by
  decide +kernel

private theorem partS850k20h20_12 : entry true policyS850k20h20 20 20 25845 0 4 0 = true := by
  decide +kernel

private theorem coverS850k20h20 : Covers true policyS850k20h20 20 20 :=
  ChainAt.cons partS850k20h20_0 (ChainAt.cons partS850k20h20_1 (ChainAt.cons partS850k20h20_2 (ChainAt.cons partS850k20h20_3 (ChainAt.cons partS850k20h20_4 (ChainAt.cons partS850k20h20_5 (ChainAt.cons partS850k20h20_6 (ChainAt.cons partS850k20h20_7 (ChainAt.cons partS850k20h20_8 (ChainAt.cons partS850k20h20_9 (ChainAt.cons partS850k20h20_10 (ChainAt.cons partS850k20h20_11 (ChainAt.endAt partS850k20h20_12))))))))))))

theorem rangeS850k20h20 : Section true 850 899 20 20 :=
  section_of (p:=8471) (u:=99373) (P:=53292) coverS850k20h20 tollS850k20h20 gainS850k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.MapleCheck
