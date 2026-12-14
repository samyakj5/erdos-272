module

public import Conjectures.Erdos272.CedarChain

/-! Refined column bounds for boards 900 to 999, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CedarCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS900k18h18 : Mid.Policy := ⟨900, 999, 8, 5, 7660, 96617, false⟩

private theorem gainS900k18h18 : WorstPoint.Gram.checkGain true 18 47629 900 100 = true := by
  decide +kernel

private theorem tollS900k18h18 : WorstPoint.hitToll policyS900k18h18 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS900k18h18_0 : entry true policyS900k18h18 18 18 254000 129275 3 1 = true := by
  decide +kernel

private theorem partS900k18h18_1 : entry true policyS900k18h18 18 18 129275 116831 4 1 = true := by
  decide +kernel

private theorem partS900k18h18_2 : entry true policyS900k18h18 18 18 116831 100456 4 1 = true := by
  decide +kernel

private theorem partS900k18h18_3 : entry true policyS900k18h18 18 18 100456 73567 4 999 = true := by
  decide +kernel

private theorem partS900k18h18_4 : entry true policyS900k18h18 18 18 73567 59347 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_5 : entry true policyS900k18h18 18 18 59347 50175 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_6 : entry true policyS900k18h18 18 18 50175 44104 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_7 : entry true policyS900k18h18 18 18 44104 39918 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_8 : entry true policyS900k18h18 18 18 39918 36849 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_9 : entry true policyS900k18h18 18 18 36849 34686 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_10 : entry true policyS900k18h18 18 18 34686 32964 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_11 : entry true policyS900k18h18 18 18 32964 31651 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_12 : entry true policyS900k18h18 18 18 31651 30725 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_13 : entry true policyS900k18h18 18 18 30725 29784 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_14 : entry true policyS900k18h18 18 18 29784 29169 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_15 : entry true policyS900k18h18 18 18 29169 28754 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_16 : entry true policyS900k18h18 18 18 28754 27999 5 999 = true := by
  decide +kernel

private theorem partS900k18h18_17 : entry true policyS900k18h18 18 18 27999 27206 4 0 = true := by
  decide +kernel

private theorem partS900k18h18_18 : entry true policyS900k18h18 18 18 27206 24886 4 0 = true := by
  decide +kernel

private theorem partS900k18h18_19 : entry true policyS900k18h18 18 18 24886 19609 4 0 = true := by
  decide +kernel

private theorem partS900k18h18_20 : entry true policyS900k18h18 18 18 19609 5057 4 0 = true := by
  decide +kernel

private theorem partS900k18h18_21 : entry true policyS900k18h18 18 18 5057 0 2 0 = true := by
  decide +kernel

private theorem coverS900k18h18 : Covers true policyS900k18h18 18 18 :=
  ChainAt.cons partS900k18h18_0 (ChainAt.cons partS900k18h18_1 (ChainAt.cons partS900k18h18_2 (ChainAt.cons partS900k18h18_3 (ChainAt.cons partS900k18h18_4 (ChainAt.cons partS900k18h18_5 (ChainAt.cons partS900k18h18_6 (ChainAt.cons partS900k18h18_7 (ChainAt.cons partS900k18h18_8 (ChainAt.cons partS900k18h18_9 (ChainAt.cons partS900k18h18_10 (ChainAt.cons partS900k18h18_11 (ChainAt.cons partS900k18h18_12 (ChainAt.cons partS900k18h18_13 (ChainAt.cons partS900k18h18_14 (ChainAt.cons partS900k18h18_15 (ChainAt.cons partS900k18h18_16 (ChainAt.cons partS900k18h18_17 (ChainAt.cons partS900k18h18_18 (ChainAt.cons partS900k18h18_19 (ChainAt.cons partS900k18h18_20 (ChainAt.endAt partS900k18h18_21)))))))))))))))))))))

theorem rangeS900k18h18 : Section true 900 999 18 18 :=
  section_of (p:=7660) (u:=96617) (P:=47629) coverS900k18h18 tollS900k18h18 gainS900k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CedarCheck
