module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k13h13 : Mid.Policy := ⟨575, 631, 8, 5, 9497, 96071, false⟩

private theorem gainS575k13h13 : WorstPoint.Gram.checkGain true 13 30621 575 57 = true := by
  decide +kernel

private theorem tollS575k13h13 : WorstPoint.crestToll policyS575k13h13 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k13h13_0 : entry true policyS575k13h13 13 13 254000 144488 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_1 : entry true policyS575k13h13 13 13 144488 118469 3 1523975 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_2 : entry true policyS575k13h13 13 13 118469 96377 3 1380285 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_3 : entry true policyS575k13h13 13 13 96377 80176 3 1245297 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_4 : entry true policyS575k13h13 13 13 80176 68937 3 1136127 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_5 : entry true policyS575k13h13 13 13 68937 61109 3 1053747 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_6 : entry true policyS575k13h13 13 13 61109 55767 3 992321 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_7 : entry true policyS575k13h13 13 13 55767 52053 4 948113 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_8 : entry true policyS575k13h13 13 13 52053 48457 4 916117 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_9 : entry true policyS575k13h13 13 13 48457 45068 4 884031 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_10 : entry true policyS575k13h13 13 13 45068 41698 4 852681 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_11 : entry true policyS575k13h13 13 13 41698 38437 4 820315 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_12 : entry true policyS575k13h13 13 13 38437 35154 4 787727 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_13 : entry true policyS575k13h13 13 13 35154 31787 4 753487 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_14 : entry true policyS575k13h13 13 13 31787 28305 4 716669 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_15 : entry true policyS575k13h13 13 13 28305 24700 4 676475 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_16 : entry true policyS575k13h13 13 13 24700 20949 4 632161 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_17 : entry true policyS575k13h13 13 13 20949 17038 4 582463 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_18 : entry true policyS575k13h13 13 13 17038 12912 4 525631 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_19 : entry true policyS575k13h13 13 13 12912 681 3 458034 0 1000000 = true := by
  decide +kernel

private theorem partS575k13h13_20 : entry true policyS575k13h13 13 13 681 0 2 107894 0 1000000 = true := by
  decide +kernel

private theorem chainS575k13h13_13 : ChainAt true policyS575k13h13 13 13 35154 0 1000000 :=
  ChainAt.cons partS575k13h13_13 (ChainAt.cons partS575k13h13_14 (ChainAt.cons partS575k13h13_15 (ChainAt.cons partS575k13h13_16 (ChainAt.cons partS575k13h13_17 (ChainAt.cons partS575k13h13_18 (ChainAt.cons partS575k13h13_19 (ChainAt.endAt partS575k13h13_20)))))))

private theorem coverS575k13h13 : Covers true policyS575k13h13 13 13 :=
  ChainAt.cons partS575k13h13_0 (ChainAt.cons partS575k13h13_1 (ChainAt.cons partS575k13h13_2 (ChainAt.cons partS575k13h13_3 (ChainAt.cons partS575k13h13_4 (ChainAt.cons partS575k13h13_5 (ChainAt.cons partS575k13h13_6 (ChainAt.cons partS575k13h13_7 (ChainAt.cons partS575k13h13_8 (ChainAt.cons partS575k13h13_9 (ChainAt.cons partS575k13h13_10 (ChainAt.cons partS575k13h13_11 (ChainAt.cons partS575k13h13_12 (chainS575k13h13_13)))))))))))))

theorem rangeS575k13h13 : Section true 575 631 13 13 :=
  section_of (p:=9497) (u:=96071) (P:=30621) coverS575k13h13 tollS575k13h13 gainS575k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
