module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 660, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS632k19h19 : Mid.Policy := ⟨632, 660, 8, 5, 10814, 102453, false⟩

private theorem gainS632k19h19 : WorstPoint.Gram.checkGain true 19 48636 632 29 = true := by
  decide +kernel

private theorem tollS632k19h19 : WorstPoint.hitToll policyS632k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS632k19h19_0 : entry true policyS632k19h19 19 19 254000 160874 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_1 : entry true policyS632k19h19 19 19 160874 146798 5 1607567 0 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_2 : entry true policyS632k19h19 19 19 146798 139683 5 1535771 0 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_3 : entry true policyS632k19h19 19 19 139683 136003 5 1498169 0 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_4 : entry true policyS632k19h19 19 19 136003 134094 5 1478345 0 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_5 : entry true policyS632k19h19 19 19 134094 133207 5 1467955 0 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_6 : entry true policyS632k19h19 19 19 133207 132546 5 1463103 0 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_7 : entry true policyS632k19h19 19 19 132546 132208 5 1459477 0 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_9 : entry true policyS632k19h19 19 19 132208 123293 5 1457619 0 156792 = true := by
  decide +kernel

private theorem partS632k19h19_10 : entry true policyS632k19h19 19 19 123293 115462 5 1407727 0 156792 = true := by
  decide +kernel

private theorem partS632k19h19_11 : entry true policyS632k19h19 19 19 115462 109814 5 1362389 0 156792 = true := by
  decide +kernel

private theorem partS632k19h19_12 : entry true policyS632k19h19 19 19 109814 106757 5 1328729 0 156792 = true := by
  decide +kernel

private theorem partS632k19h19_13 : entry true policyS632k19h19 19 19 106757 104991 5 1310149 0 156792 = true := by
  decide +kernel

private theorem partS632k19h19_14 : entry true policyS632k19h19 19 19 104991 104016 5 1299295 0 156792 = true := by
  decide +kernel

private theorem partS632k19h19_15 : entry true policyS632k19h19 19 19 104016 103541 5 1293263 0 156792 = true := by
  decide +kernel

private theorem partS632k19h19_17 : entry true policyS632k19h19 19 19 103541 99286 5 1290313 0 78396 = true := by
  decide +kernel

private theorem partS632k19h19_18 : entry true policyS632k19h19 19 19 99286 93979 5 1263588 0 78396 = true := by
  decide +kernel

private theorem partS632k19h19_19 : entry true policyS632k19h19 19 19 93979 86936 5 1229440 0 78396 = true := by
  decide +kernel

private theorem partS632k19h19_20 : entry true policyS632k19h19 19 19 86936 77586 5 1182598 0 78396 = true := by
  decide +kernel

private theorem partS632k19h19_21 : entry true policyS632k19h19 19 19 77586 65014 5 1117372 0 78396 = true := by
  decide +kernel

private theorem partS632k19h19_22 : entry true policyS632k19h19 19 19 65014 48050 5 1023114 0 78396 = true := by
  decide +kernel

private theorem partS632k19h19_23 : entry true policyS632k19h19 19 19 48050 24537 5 880014 0 78396 = true := by
  decide +kernel

private theorem partS632k19h19_24 : entry true policyS632k19h19 19 19 24537 0 3 629772 0 78396 = true := by
  decide +kernel

private theorem partS632k19h19_25 : entry true policyS632k19h19 19 19 103541 100639 5 1186673 78396 156792 = true := by
  decide +kernel

private theorem partS632k19h19_26 : entry true policyS632k19h19 19 19 100639 97570 5 1163806 78396 156792 = true := by
  decide +kernel

private theorem partS632k19h19_27 : entry true policyS632k19h19 19 19 97570 93690 5 1139042 78396 156792 = true := by
  decide +kernel

private theorem partS632k19h19_28 : entry true policyS632k19h19 19 19 93690 88538 5 1106806 78396 156792 = true := by
  decide +kernel

private theorem partS632k19h19_29 : entry true policyS632k19h19 19 19 88538 81692 5 1062226 78396 156792 = true := by
  decide +kernel

private theorem partS632k19h19_30 : entry true policyS632k19h19 19 19 81692 72614 5 999330 78396 156792 = true := by
  decide +kernel

private theorem partS632k19h19_31 : entry true policyS632k19h19 19 19 72614 60533 5 907816 78396 156792 = true := by
  decide +kernel

private theorem partS632k19h19_32 : entry true policyS632k19h19 19 19 60533 41409 5 764926 78396 156792 = true := by
  decide +kernel

private theorem partS632k19h19_33 : entry true policyS632k19h19 19 19 41409 6743 5 404860 78396 156792 = true := by
  decide +kernel

private theorem chainS632k19h19_34 : ChainAt true policyS632k19h19 19 19 6743 78396 156792 :=
  ChainAt.close (by decide +kernel : min 156792 (Maple.exteriorCost 6743) < 78396)

private theorem chainS632k19h19_16 : ChainAt true policyS632k19h19 19 19 103541 0 156792 :=
  ChainAt.split (mid:=78396) (ChainAt.cons partS632k19h19_17 (ChainAt.cons partS632k19h19_18 (ChainAt.cons partS632k19h19_19 (ChainAt.cons partS632k19h19_20 (ChainAt.cons partS632k19h19_21 (ChainAt.cons partS632k19h19_22 (ChainAt.cons partS632k19h19_23 (ChainAt.endAt partS632k19h19_24)))))))) (ChainAt.cons partS632k19h19_25 (ChainAt.cons partS632k19h19_26 (ChainAt.cons partS632k19h19_27 (ChainAt.cons partS632k19h19_28 (ChainAt.cons partS632k19h19_29 (ChainAt.cons partS632k19h19_30 (ChainAt.cons partS632k19h19_31 (ChainAt.cons partS632k19h19_32 (ChainAt.cons partS632k19h19_33 (chainS632k19h19_34))))))))))

private theorem chainS632k19h19_13 : ChainAt true policyS632k19h19 19 19 106757 0 156792 :=
  ChainAt.cons partS632k19h19_13 (ChainAt.cons partS632k19h19_14 (ChainAt.cons partS632k19h19_15 (chainS632k19h19_16)))

private theorem partS632k19h19_35 : entry true policyS632k19h19 19 19 132208 121339 5 1296239 156792 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_36 : entry true policyS632k19h19 19 19 121339 113587 5 1203027 156792 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_37 : entry true policyS632k19h19 19 19 113587 107591 5 1130045 156792 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_38 : entry true policyS632k19h19 19 19 107591 102806 5 1068753 156792 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_39 : entry true policyS632k19h19 19 19 102806 98939 5 1015997 156792 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_40 : entry true policyS632k19h19 19 19 98939 94227 5 970254 156792 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_41 : entry true policyS632k19h19 19 19 94227 87022 5 909770 156792 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_42 : entry true policyS632k19h19 19 19 87022 75316 5 802944 156792 1000000 = true := by
  decide +kernel

private theorem partS632k19h19_43 : entry true policyS632k19h19 19 19 75316 53537 5 538268 156792 1000000 = true := by
  decide +kernel

private theorem chainS632k19h19_44 : ChainAt true policyS632k19h19 19 19 53537 156792 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 53537) < 156792)

private theorem chainS632k19h19_39 : ChainAt true policyS632k19h19 19 19 102806 156792 1000000 :=
  ChainAt.cons partS632k19h19_39 (ChainAt.cons partS632k19h19_40 (ChainAt.cons partS632k19h19_41 (ChainAt.cons partS632k19h19_42 (ChainAt.cons partS632k19h19_43 (chainS632k19h19_44)))))

private theorem chainS632k19h19_8 : ChainAt true policyS632k19h19 19 19 132208 0 1000000 :=
  ChainAt.split (mid:=156792) (ChainAt.cons partS632k19h19_9 (ChainAt.cons partS632k19h19_10 (ChainAt.cons partS632k19h19_11 (ChainAt.cons partS632k19h19_12 (chainS632k19h19_13))))) (ChainAt.cons partS632k19h19_35 (ChainAt.cons partS632k19h19_36 (ChainAt.cons partS632k19h19_37 (ChainAt.cons partS632k19h19_38 (chainS632k19h19_39)))))

private theorem coverS632k19h19 : Covers true policyS632k19h19 19 19 :=
  ChainAt.cons partS632k19h19_0 (ChainAt.cons partS632k19h19_1 (ChainAt.cons partS632k19h19_2 (ChainAt.cons partS632k19h19_3 (ChainAt.cons partS632k19h19_4 (ChainAt.cons partS632k19h19_5 (ChainAt.cons partS632k19h19_6 (ChainAt.cons partS632k19h19_7 (chainS632k19h19_8))))))))

theorem rangeS632k19h19 : Section true 632 660 19 19 :=
  section_of (p:=10814) (u:=102453) (P:=48636) coverS632k19h19 tollS632k19h19 gainS632k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
