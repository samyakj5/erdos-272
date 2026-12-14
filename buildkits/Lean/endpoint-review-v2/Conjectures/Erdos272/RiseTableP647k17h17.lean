module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 647 to 660, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP647k17h17 : Mid.Policy := ⟨647, 660, 8, 5, 9540, 97692, false⟩

private theorem gainP647k17h17 : WorstPoint.Gram.checkGain false 17 36069 647 14 = true := by
  decide +kernel

private theorem tollP647k17h17 : WorstPoint.hitToll policyP647k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP647k17h17_0 : entry false policyP647k17h17 17 17 254000 150421 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_1 : entry false policyP647k17h17 17 17 150421 123530 4 1554567 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_2 : entry false policyP647k17h17 17 17 123530 104139 4 1409075 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_3 : entry false policyP647k17h17 17 17 104139 89370 4 1294025 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_4 : entry false policyP647k17h17 17 17 89370 79392 4 1198995 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_5 : entry false policyP647k17h17 17 17 79392 72886 4 1130265 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_6 : entry false policyP647k17h17 17 17 72886 68484 4 1083099 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_7 : entry false policyP647k17h17 17 17 68484 65592 4 1049979 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_8 : entry false policyP647k17h17 17 17 65592 63723 4 1027639 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_9 : entry false policyP647k17h17 17 17 63723 62524 4 1012939 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_10 : entry false policyP647k17h17 17 17 62524 61717 4 1003393 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_11 : entry false policyP647k17h17 17 17 61717 61119 4 996919 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_12 : entry false policyP647k17h17 17 17 61119 60753 4 992093 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_13 : entry false policyP647k17h17 17 17 60753 60533 4 989127 0 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_15 : entry false policyP647k17h17 17 17 60533 56831 4 987341 0 64722 = true := by
  decide +kernel

private theorem partP647k17h17_16 : entry false policyP647k17h17 17 17 56831 54765 4 956773 0 64722 = true := by
  decide +kernel

private theorem partP647k17h17_17 : entry false policyP647k17h17 17 17 54765 53710 4 939279 0 64722 = true := by
  decide +kernel

private theorem partP647k17h17_18 : entry false policyP647k17h17 17 17 53710 53136 4 930219 0 64722 = true := by
  decide +kernel

private theorem partP647k17h17_19 : entry false policyP647k17h17 17 17 53136 52851 4 925251 0 64722 = true := by
  decide +kernel

private theorem partP647k17h17_21 : entry false policyP647k17h17 17 17 52851 50827 4 922775 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_22 : entry false policyP647k17h17 17 17 50827 49471 5 904995 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_23 : entry false policyP647k17h17 17 17 49471 48407 5 892885 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_24 : entry false policyP647k17h17 17 17 48407 47616 5 883265 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_25 : entry false policyP647k17h17 17 17 47616 47063 5 876045 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_26 : entry false policyP647k17h17 17 17 47063 46592 5 870963 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_27 : entry false policyP647k17h17 17 17 46592 46009 4 866608 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_28 : entry false policyP647k17h17 17 17 46009 44821 4 861190 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_29 : entry false policyP647k17h17 17 17 44821 42558 4 850040 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_30 : entry false policyP647k17h17 17 17 42558 38139 4 828384 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_31 : entry false policyP647k17h17 17 17 38139 29429 4 784370 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_32 : entry false policyP647k17h17 17 17 29429 11642 4 689396 0 32361 = true := by
  decide +kernel

private theorem partP647k17h17_33 : entry false policyP647k17h17 17 17 11642 0 2 434794 0 32361 = true := by
  decide +kernel

private theorem chainP647k17h17_27 : ChainAt false policyP647k17h17 17 17 46592 0 32361 :=
  ChainAt.cons partP647k17h17_27 (ChainAt.cons partP647k17h17_28 (ChainAt.cons partP647k17h17_29 (ChainAt.cons partP647k17h17_30 (ChainAt.cons partP647k17h17_31 (ChainAt.cons partP647k17h17_32 (ChainAt.endAt partP647k17h17_33))))))

private theorem partP647k17h17_34 : entry false policyP647k17h17 17 17 52851 50377 5 836635 32361 64722 = true := by
  decide +kernel

private theorem partP647k17h17_35 : entry false policyP647k17h17 17 17 50377 48303 5 810441 32361 64722 = true := by
  decide +kernel

private theorem partP647k17h17_36 : entry false policyP647k17h17 17 17 48303 46628 5 787749 32361 64722 = true := by
  decide +kernel

private theorem partP647k17h17_37 : entry false policyP647k17h17 17 17 46628 44709 4 768886 32361 64722 = true := by
  decide +kernel

private theorem partP647k17h17_38 : entry false policyP647k17h17 17 17 44709 40928 4 746632 32361 64722 = true := by
  decide +kernel

private theorem partP647k17h17_39 : entry false policyP647k17h17 17 17 40928 33459 4 700496 32361 64722 = true := by
  decide +kernel

private theorem partP647k17h17_40 : entry false policyP647k17h17 17 17 33459 18172 4 597682 32361 64722 = true := by
  decide +kernel

private theorem partP647k17h17_41 : entry false policyP647k17h17 17 17 18172 0 2 257800 32361 64722 = true := by
  decide +kernel

private theorem chainP647k17h17_40 : ChainAt false policyP647k17h17 17 17 33459 32361 64722 :=
  ChainAt.cons partP647k17h17_40 (ChainAt.endAt partP647k17h17_41)

private theorem chainP647k17h17_20 : ChainAt false policyP647k17h17 17 17 52851 0 64722 :=
  ChainAt.split (mid:=32361) (ChainAt.cons partP647k17h17_21 (ChainAt.cons partP647k17h17_22 (ChainAt.cons partP647k17h17_23 (ChainAt.cons partP647k17h17_24 (ChainAt.cons partP647k17h17_25 (ChainAt.cons partP647k17h17_26 (chainP647k17h17_27))))))) (ChainAt.cons partP647k17h17_34 (ChainAt.cons partP647k17h17_35 (ChainAt.cons partP647k17h17_36 (ChainAt.cons partP647k17h17_37 (ChainAt.cons partP647k17h17_38 (ChainAt.cons partP647k17h17_39 (chainP647k17h17_40)))))))

private theorem partP647k17h17_42 : entry false policyP647k17h17 17 17 60533 56521 4 816391 64722 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_43 : entry false policyP647k17h17 17 17 56521 52819 5 767717 64722 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_44 : entry false policyP647k17h17 17 17 52819 49007 5 719233 64722 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_45 : entry false policyP647k17h17 17 17 49007 44743 5 664709 64722 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_46 : entry false policyP647k17h17 17 17 44743 38062 4 596184 64722 1000000 = true := by
  decide +kernel

private theorem partP647k17h17_47 : entry false policyP647k17h17 17 17 38062 23012 4 461236 64722 1000000 = true := by
  decide +kernel

private theorem chainP647k17h17_48 : ChainAt false policyP647k17h17 17 17 23012 64722 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 23012) < 64722)

private theorem chainP647k17h17_14 : ChainAt false policyP647k17h17 17 17 60533 0 1000000 :=
  ChainAt.split (mid:=64722) (ChainAt.cons partP647k17h17_15 (ChainAt.cons partP647k17h17_16 (ChainAt.cons partP647k17h17_17 (ChainAt.cons partP647k17h17_18 (ChainAt.cons partP647k17h17_19 (chainP647k17h17_20)))))) (ChainAt.cons partP647k17h17_42 (ChainAt.cons partP647k17h17_43 (ChainAt.cons partP647k17h17_44 (ChainAt.cons partP647k17h17_45 (ChainAt.cons partP647k17h17_46 (ChainAt.cons partP647k17h17_47 (chainP647k17h17_48)))))))

private theorem chainP647k17h17_13 : ChainAt false policyP647k17h17 17 17 60753 0 1000000 :=
  ChainAt.cons partP647k17h17_13 (chainP647k17h17_14)

private theorem coverP647k17h17 : Covers false policyP647k17h17 17 17 :=
  ChainAt.cons partP647k17h17_0 (ChainAt.cons partP647k17h17_1 (ChainAt.cons partP647k17h17_2 (ChainAt.cons partP647k17h17_3 (ChainAt.cons partP647k17h17_4 (ChainAt.cons partP647k17h17_5 (ChainAt.cons partP647k17h17_6 (ChainAt.cons partP647k17h17_7 (ChainAt.cons partP647k17h17_8 (ChainAt.cons partP647k17h17_9 (ChainAt.cons partP647k17h17_10 (ChainAt.cons partP647k17h17_11 (ChainAt.cons partP647k17h17_12 (chainP647k17h17_13)))))))))))))

theorem rangeP647k17h17 : Section false 647 660 17 17 :=
  section_of (p:=9540) (u:=97692) (P:=36069) coverP647k17h17 tollP647k17h17 gainP647k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
