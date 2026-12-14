module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 519 to 537, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL519k18h18 : Mid.Policy := ⟨519, 537, 37, 18, 11709, 104872, false⟩

private theorem gainL519k18h18 : WorstPoint.Gram.checkGain true 17 41988 519 19 = true := by
  decide +kernel

private theorem tollL519k18h18 : WorstPoint.crestToll policyL519k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL519k18h18_1 : entry false policyL519k18h18 18 18 254000 235282 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL519k18h18_2 : entry false policyL519k18h18 18 18 235282 229866 4 1945237 0 500000 = true := by
  decide +kernel

private theorem partL519k18h18_3 : entry false policyL519k18h18 18 18 229866 223873 5 1922775 0 500000 = true := by
  decide +kernel

private theorem partL519k18h18_4 : entry false policyL519k18h18 18 18 223873 221648 5 1897611 0 500000 = true := by
  decide +kernel

private theorem partL519k18h18_6 : entry false policyL519k18h18 18 18 221648 206762 5 1888183 0 250000 = true := by
  decide +kernel

private theorem partL519k18h18_7 : entry false policyL519k18h18 18 18 206762 200113 5 1823845 0 250000 = true := by
  decide +kernel

private theorem partL519k18h18_8 : entry false policyL519k18h18 18 18 200113 197033 5 1794361 0 250000 = true := by
  decide +kernel

private theorem partL519k18h18_9 : entry false policyL519k18h18 18 18 197033 195089 4 1780537 0 250000 = true := by
  decide +kernel

private theorem partL519k18h18_11 : entry false policyL519k18h18 18 18 195089 184038 4 1771757 0 125000 = true := by
  decide +kernel

private theorem partL519k18h18_12 : entry false policyL519k18h18 18 18 184038 172830 5 1720989 0 125000 = true := by
  decide +kernel

private theorem partL519k18h18_13 : entry false policyL519k18h18 18 18 172830 165773 5 1667915 0 125000 = true := by
  decide +kernel

private theorem partL519k18h18_14 : entry false policyL519k18h18 18 18 165773 160904 5 1633611 0 125000 = true := by
  decide +kernel

private theorem partL519k18h18_15 : entry false policyL519k18h18 18 18 160904 156625 5 1609515 0 125000 = true := by
  decide +kernel

private theorem partL519k18h18_16 : entry false policyL519k18h18 18 18 156625 153527 5 1588037 0 125000 = true := by
  decide +kernel

private theorem partL519k18h18_17 : entry false policyL519k18h18 18 18 153527 150857 5 1572303 0 125000 = true := by
  decide +kernel

private theorem partL519k18h18_18 : entry false policyL519k18h18 18 18 150857 148676 5 1558615 0 125000 = true := by
  decide +kernel

private theorem partL519k18h18_20 : entry false policyL519k18h18 18 18 148676 138300 5 1547343 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_21 : entry false policyL519k18h18 18 18 138300 130410 5 1492551 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_22 : entry false policyL519k18h18 18 18 130410 124974 5 1449495 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_23 : entry false policyL519k18h18 18 18 124974 120769 5 1419069 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_24 : entry false policyL519k18h18 18 18 120769 115309 5 511025906098 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_25 : entry false policyL519k18h18 18 18 115309 106551 5 531383894670 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_26 : entry false policyL519k18h18 18 18 106551 94191 5 564453875140 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_27 : entry false policyL519k18h18 18 18 94191 77670 5 612027844650 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_28 : entry false policyL519k18h18 18 18 77670 57011 5 677393797166 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_29 : entry false policyL519k18h18 18 18 57011 32495 5 960080 0 62500 = true := by
  decide +kernel

private theorem partL519k18h18_30 : entry false policyL519k18h18 18 18 32495 0 4 726056 0 62500 = true := by
  decide +kernel

private theorem chainL519k18h18_27 : ChainAt false policyL519k18h18 18 18 94191 0 62500 :=
  ChainAt.cons partL519k18h18_27 (ChainAt.cons partL519k18h18_28 (ChainAt.cons partL519k18h18_29 (ChainAt.endAt partL519k18h18_30)))

private theorem partL519k18h18_31 : entry false policyL519k18h18 18 18 148676 135041 5 1506389 62500 125000 = true := by
  decide +kernel

private theorem partL519k18h18_32 : entry false policyL519k18h18 18 18 135041 122395 5 1424715 62500 125000 = true := by
  decide +kernel

private theorem partL519k18h18_33 : entry false policyL519k18h18 18 18 122395 112103 5 1344063 62500 125000 = true := by
  decide +kernel

private theorem partL519k18h18_34 : entry false policyL519k18h18 18 18 112103 103496 5 314313588548 62500 125000 = true := by
  decide +kernel

private theorem partL519k18h18_35 : entry false policyL519k18h18 18 18 103496 92135 5 346047558434 62500 125000 = true := by
  decide +kernel

private theorem partL519k18h18_36 : entry false policyL519k18h18 18 18 92135 77903 5 388665513544 62500 125000 = true := by
  decide +kernel

private theorem partL519k18h18_37 : entry false policyL519k18h18 18 18 77903 61155 5 443297446264 62500 125000 = true := by
  decide +kernel

private theorem partL519k18h18_38 : entry false policyL519k18h18 18 18 61155 38931 5 832928 62500 125000 = true := by
  decide +kernel

private theorem partL519k18h18_39 : entry false policyL519k18h18 18 18 38931 1687 5 502186 62500 125000 = true := by
  decide +kernel

private theorem chainL519k18h18_40 : ChainAt false policyL519k18h18 18 18 1687 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 1687) < 62500)

private theorem chainL519k18h18_38 : ChainAt false policyL519k18h18 18 18 61155 62500 125000 :=
  ChainAt.cons partL519k18h18_38 (ChainAt.cons partL519k18h18_39 (chainL519k18h18_40))

private theorem chainL519k18h18_19 : ChainAt false policyL519k18h18 18 18 148676 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL519k18h18_20 (ChainAt.cons partL519k18h18_21 (ChainAt.cons partL519k18h18_22 (ChainAt.cons partL519k18h18_23 (ChainAt.cons partL519k18h18_24 (ChainAt.cons partL519k18h18_25 (ChainAt.cons partL519k18h18_26 (chainL519k18h18_27)))))))) (ChainAt.cons partL519k18h18_31 (ChainAt.cons partL519k18h18_32 (ChainAt.cons partL519k18h18_33 (ChainAt.cons partL519k18h18_34 (ChainAt.cons partL519k18h18_35 (ChainAt.cons partL519k18h18_36 (ChainAt.cons partL519k18h18_37 (chainL519k18h18_38))))))))

private theorem chainL519k18h18_13 : ChainAt false policyL519k18h18 18 18 172830 0 125000 :=
  ChainAt.cons partL519k18h18_13 (ChainAt.cons partL519k18h18_14 (ChainAt.cons partL519k18h18_15 (ChainAt.cons partL519k18h18_16 (ChainAt.cons partL519k18h18_17 (ChainAt.cons partL519k18h18_18 (chainL519k18h18_19))))))

private theorem partL519k18h18_41 : entry false policyL519k18h18 18 18 195089 176614 5 1732813 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_42 : entry false policyL519k18h18 18 18 176614 162154 5 1629165 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_43 : entry false policyL519k18h18 18 18 162154 152142 5 1542233 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_44 : entry false policyL519k18h18 18 18 152142 141429 5 1478429 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_45 : entry false policyL519k18h18 18 18 141429 130628 5 1406247 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_46 : entry false policyL519k18h18 18 18 130628 122281 5 1328569 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_47 : entry false policyL519k18h18 18 18 122281 115811 5 1264455 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_48 : entry false policyL519k18h18 18 18 115811 110683 5 1211807 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_49 : entry false policyL519k18h18 18 18 110683 107036 5 1167925 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_50 : entry false policyL519k18h18 18 18 107036 104095 5 1135387 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_51 : entry false policyL519k18h18 18 18 104095 100888 5 1108242 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_52 : entry false policyL519k18h18 18 18 100888 96188 5 1077624 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_53 : entry false policyL519k18h18 18 18 96188 88740 5 1030570 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_54 : entry false policyL519k18h18 18 18 88740 76955 5 949508 125000 250000 = true := by
  decide +kernel

private theorem partL519k18h18_55 : entry false policyL519k18h18 18 18 76955 58188 5 797016 125000 250000 = true := by
  decide +kernel

private theorem chainL519k18h18_56 : ChainAt false policyL519k18h18 18 18 58188 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 58188) < 125000)

private theorem chainL519k18h18_43 : ChainAt false policyL519k18h18 18 18 162154 125000 250000 :=
  ChainAt.cons partL519k18h18_43 (ChainAt.cons partL519k18h18_44 (ChainAt.cons partL519k18h18_45 (ChainAt.cons partL519k18h18_46 (ChainAt.cons partL519k18h18_47 (ChainAt.cons partL519k18h18_48 (ChainAt.cons partL519k18h18_49 (ChainAt.cons partL519k18h18_50 (ChainAt.cons partL519k18h18_51 (ChainAt.cons partL519k18h18_52 (ChainAt.cons partL519k18h18_53 (ChainAt.cons partL519k18h18_54 (ChainAt.cons partL519k18h18_55 (chainL519k18h18_56)))))))))))))

private theorem chainL519k18h18_10 : ChainAt false policyL519k18h18 18 18 195089 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL519k18h18_11 (ChainAt.cons partL519k18h18_12 (chainL519k18h18_13))) (ChainAt.cons partL519k18h18_41 (ChainAt.cons partL519k18h18_42 (chainL519k18h18_43)))

private theorem partL519k18h18_57 : entry false policyL519k18h18 18 18 221648 196484 5 1845289 250000 500000 = true := by
  decide +kernel

private theorem partL519k18h18_58 : entry false policyL519k18h18 18 18 196484 181476 5 1685571 250000 500000 = true := by
  decide +kernel

private theorem partL519k18h18_59 : entry false policyL519k18h18 18 18 181476 168069 5 1579067 250000 500000 = true := by
  decide +kernel

private theorem partL519k18h18_60 : entry false policyL519k18h18 18 18 168069 148874 5 1474075 250000 500000 = true := by
  decide +kernel

private theorem partL519k18h18_61 : entry false policyL519k18h18 18 18 148874 129200 5 1299977 250000 500000 = true := by
  decide +kernel

private theorem partL519k18h18_62 : entry false policyL519k18h18 18 18 129200 107855 5 1068207 250000 500000 = true := by
  decide +kernel

private theorem chainL519k18h18_63 : ChainAt false policyL519k18h18 18 18 107855 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 107855) < 250000)

private theorem chainL519k18h18_5 : ChainAt false policyL519k18h18 18 18 221648 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL519k18h18_6 (ChainAt.cons partL519k18h18_7 (ChainAt.cons partL519k18h18_8 (ChainAt.cons partL519k18h18_9 (chainL519k18h18_10))))) (ChainAt.cons partL519k18h18_57 (ChainAt.cons partL519k18h18_58 (ChainAt.cons partL519k18h18_59 (ChainAt.cons partL519k18h18_60 (ChainAt.cons partL519k18h18_61 (ChainAt.cons partL519k18h18_62 (chainL519k18h18_63)))))))

private theorem partL519k18h18_64 : entry false policyL519k18h18 18 18 254000 213730 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL519k18h18_65 : entry false policyL519k18h18 18 18 213730 166421 5 1652829 500000 1000000 = true := by
  decide +kernel

private theorem chainL519k18h18_66 : ChainAt false policyL519k18h18 18 18 166421 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166421) < 500000)

private theorem chainL519k18h18_0 : ChainAt false policyL519k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL519k18h18_1 (ChainAt.cons partL519k18h18_2 (ChainAt.cons partL519k18h18_3 (ChainAt.cons partL519k18h18_4 (chainL519k18h18_5))))) (ChainAt.cons partL519k18h18_64 (ChainAt.cons partL519k18h18_65 (chainL519k18h18_66)))

private theorem coverL519k18h18 : Covers false policyL519k18h18 18 18 :=
  chainL519k18h18_0

theorem rangeL519k18h18 : Section 519 537 18 18 :=
  section_of (N:=519) (M:=537) (k:=18) (H:=18) (p:=11709) (u:=104872) (P:=41988) coverL519k18h18 tollL519k18h18 gainL519k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
