module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 949, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k19h19 : Mid.Policy := ⟨900, 949, 8, 5, 7681, 97922, false⟩

private theorem gainS900k19h19 : WorstPoint.Gram.checkGain true 19 50457 900 50 = true := by
  decide +kernel

private theorem tollS900k19h19 : WorstPoint.hitToll policyS900k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k19h19_0 : entry true policyS900k19h19 19 19 254000 130829 4 1 = true := by
  decide +kernel

private theorem partS900k19h19_1 : entry true policyS900k19h19 19 19 130829 113149 4 1 = true := by
  decide +kernel

private theorem partS900k19h19_2 : entry true policyS900k19h19 19 19 113149 95670 4 1 = true := by
  decide +kernel

private theorem partS900k19h19_3 : entry true policyS900k19h19 19 19 95670 70699 5 999 = true := by
  decide +kernel

private theorem partS900k19h19_4 : entry true policyS900k19h19 19 19 70699 56705 5 999 = true := by
  decide +kernel

private theorem partS900k19h19_5 : entry true policyS900k19h19 19 19 56705 48590 5 999 = true := by
  decide +kernel

private theorem partS900k19h19_6 : entry true policyS900k19h19 19 19 48590 43574 5 999 = true := by
  decide +kernel

private theorem partS900k19h19_7 : entry true policyS900k19h19 19 19 43574 40332 5 999 = true := by
  decide +kernel

private theorem partS900k19h19_8 : entry true policyS900k19h19 19 19 40332 36922 5 0 = true := by
  decide +kernel

private theorem partS900k19h19_9 : entry true policyS900k19h19 19 19 36922 30645 5 0 = true := by
  decide +kernel

private theorem partS900k19h19_10 : entry true policyS900k19h19 19 19 30645 18845 5 0 = true := by
  decide +kernel

private theorem partS900k19h19_11 : entry true policyS900k19h19 19 19 18845 0 3 0 = true := by
  decide +kernel

private theorem coverS900k19h19 : Covers true policyS900k19h19 19 19 :=
  ChainAt.cons partS900k19h19_0 (ChainAt.cons partS900k19h19_1 (ChainAt.cons partS900k19h19_2 (ChainAt.cons partS900k19h19_3 (ChainAt.cons partS900k19h19_4 (ChainAt.cons partS900k19h19_5 (ChainAt.cons partS900k19h19_6 (ChainAt.cons partS900k19h19_7 (ChainAt.cons partS900k19h19_8 (ChainAt.cons partS900k19h19_9 (ChainAt.cons partS900k19h19_10 (ChainAt.endAt partS900k19h19_11)))))))))))

theorem rangeS900k19h19 : Section true 900 949 19 19 :=
  section_of (p:=7681) (u:=97922) (P:=50457) coverS900k19h19 tollS900k19h19 gainS900k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
