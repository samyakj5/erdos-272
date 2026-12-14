module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 950 to 999, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS950k20h20 : Mid.Policy := ⟨950, 999, 8, 5, 7581, 98165, false⟩

private theorem gainS950k20h20 : WorstPoint.Gram.checkGain true 20 53814 950 50 = true := by
  decide +kernel

private theorem tollS950k20h20 : WorstPoint.hitToll policyS950k20h20 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS950k20h20_0 : entry true policyS950k20h20 20 20 254000 128475 4 1 = true := by
  decide +kernel

private theorem partS950k20h20_1 : entry true policyS950k20h20 20 20 128475 110235 4 1 = true := by
  decide +kernel

private theorem partS950k20h20_2 : entry true policyS950k20h20 20 20 110235 92103 5 1 = true := by
  decide +kernel

private theorem partS950k20h20_3 : entry true policyS950k20h20 20 20 92103 66205 5 999 = true := by
  decide +kernel

private theorem partS950k20h20_4 : entry true policyS950k20h20 20 20 66205 52542 5 999 = true := by
  decide +kernel

private theorem partS950k20h20_5 : entry true policyS950k20h20 20 20 52542 45146 5 999 = true := by
  decide +kernel

private theorem partS950k20h20_6 : entry true policyS950k20h20 20 20 45146 37134 5 0 = true := by
  decide +kernel

private theorem partS950k20h20_7 : entry true policyS950k20h20 20 20 37134 23478 5 0 = true := by
  decide +kernel

private theorem partS950k20h20_8 : entry true policyS950k20h20 20 20 23478 0 4 0 = true := by
  decide +kernel

private theorem coverS950k20h20 : Covers true policyS950k20h20 20 20 :=
  ChainAt.cons partS950k20h20_0 (ChainAt.cons partS950k20h20_1 (ChainAt.cons partS950k20h20_2 (ChainAt.cons partS950k20h20_3 (ChainAt.cons partS950k20h20_4 (ChainAt.cons partS950k20h20_5 (ChainAt.cons partS950k20h20_6 (ChainAt.cons partS950k20h20_7 (ChainAt.endAt partS950k20h20_8))))))))

theorem rangeS950k20h20 : Section true 950 999 20 20 :=
  section_of (p:=7581) (u:=98165) (P:=53814) coverS950k20h20 tollS950k20h20 gainS950k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
