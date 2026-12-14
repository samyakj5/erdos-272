module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 604 to 631, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP604k15h15 : Mid.Policy := ⟨604, 631, 8, 5, 9331, 96267, false⟩

private theorem gainP604k15h15 : WorstPoint.Gram.checkGain false 15 31116 604 28 = true := by
  decide +kernel

private theorem tollP604k15h15 : WorstPoint.crestToll policyP604k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP604k15h15_0 : entry false policyP604k15h15 15 15 254000 152123 3 999 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_1 : entry false policyP604k15h15 15 15 152123 120232 3 1563629 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_2 : entry false policyP604k15h15 15 15 120232 98294 3 1390491 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_3 : entry false policyP604k15h15 15 15 98294 83553 3 1257587 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_4 : entry false policyP604k15h15 15 15 83553 73307 4 1159733 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_5 : entry false policyP604k15h15 15 15 73307 65206 4 1086523 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_6 : entry false policyP604k15h15 15 15 65206 58327 4 1024931 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_7 : entry false policyP604k15h15 15 15 58327 52833 4 969551 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_8 : entry false policyP604k15h15 15 15 52833 48371 4 922929 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_9 : entry false policyP604k15h15 15 15 48371 44762 4 883249 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_10 : entry false policyP604k15h15 15 15 44762 41652 4 849793 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_11 : entry false policyP604k15h15 15 15 41652 39095 4 819865 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_12 : entry false policyP604k15h15 15 15 39095 36860 4 794411 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_13 : entry false policyP604k15h15 15 15 36860 34985 4 771471 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_14 : entry false policyP604k15h15 15 15 34985 33287 4 751683 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_15 : entry false policyP604k15h15 15 15 33287 31844 4 733301 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_16 : entry false policyP604k15h15 15 15 31844 30577 4 717307 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_17 : entry false policyP604k15h15 15 15 30577 29517 4 702963 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_18 : entry false policyP604k15h15 15 15 29517 28568 4 690733 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_19 : entry false policyP604k15h15 15 15 28568 27744 4 679595 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_20 : entry false policyP604k15h15 15 15 27744 27010 4 669773 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_21 : entry false policyP604k15h15 15 15 27010 26370 4 660901 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_22 : entry false policyP604k15h15 15 15 26370 25853 4 653065 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_23 : entry false policyP604k15h15 15 15 25853 25366 4 646667 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_24 : entry false policyP604k15h15 15 15 25366 24923 4 640581 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_25 : entry false policyP604k15h15 15 15 24923 24443 4 634992 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_26 : entry false policyP604k15h15 15 15 24443 23186 4 628882 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_27 : entry false policyP604k15h15 15 15 23186 19828 4 612588 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_28 : entry false policyP604k15h15 15 15 19828 10660 3 566758 0 1000000 = true := by
  decide +kernel

private theorem partP604k15h15_29 : entry false policyP604k15h15 15 15 10660 0 2 416500 0 1000000 = true := by
  decide +kernel

private theorem chainP604k15h15_27 : ChainAt false policyP604k15h15 15 15 23186 0 1000000 :=
  ChainAt.cons partP604k15h15_27 (ChainAt.cons partP604k15h15_28 (ChainAt.endAt partP604k15h15_29))

private theorem chainP604k15h15_13 : ChainAt false policyP604k15h15 15 15 36860 0 1000000 :=
  ChainAt.cons partP604k15h15_13 (ChainAt.cons partP604k15h15_14 (ChainAt.cons partP604k15h15_15 (ChainAt.cons partP604k15h15_16 (ChainAt.cons partP604k15h15_17 (ChainAt.cons partP604k15h15_18 (ChainAt.cons partP604k15h15_19 (ChainAt.cons partP604k15h15_20 (ChainAt.cons partP604k15h15_21 (ChainAt.cons partP604k15h15_22 (ChainAt.cons partP604k15h15_23 (ChainAt.cons partP604k15h15_24 (ChainAt.cons partP604k15h15_25 (ChainAt.cons partP604k15h15_26 (chainP604k15h15_27))))))))))))))

private theorem coverP604k15h15 : Covers false policyP604k15h15 15 15 :=
  ChainAt.cons partP604k15h15_0 (ChainAt.cons partP604k15h15_1 (ChainAt.cons partP604k15h15_2 (ChainAt.cons partP604k15h15_3 (ChainAt.cons partP604k15h15_4 (ChainAt.cons partP604k15h15_5 (ChainAt.cons partP604k15h15_6 (ChainAt.cons partP604k15h15_7 (ChainAt.cons partP604k15h15_8 (ChainAt.cons partP604k15h15_9 (ChainAt.cons partP604k15h15_10 (ChainAt.cons partP604k15h15_11 (ChainAt.cons partP604k15h15_12 (chainP604k15h15_13)))))))))))))

theorem rangeP604k15h15 : Section false 604 631 15 15 :=
  section_of (p:=9331) (u:=96267) (P:=31116) coverP604k15h15 tollP604k15h15 gainP604k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
