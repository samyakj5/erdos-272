module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 538 to 574, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL538k14h14 : Mid.Policy := ⟨538, 574, 37, 14, 9897, 98627, false⟩

private theorem gainL538k14h14 : WorstPoint.Gram.checkGain true 13 30443 538 37 = true := by
  decide +kernel

private theorem tollL538k14h14 : WorstPoint.crestToll policyL538k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL538k14h14_0 : entry false policyL538k14h14 14 14 254000 244085 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partL538k14h14_1 : entry false policyL538k14h14 14 14 244085 235505 2 1981201 0 1000000 = true := by
  decide +kernel

private theorem partL538k14h14_2 : entry false policyL538k14h14 14 14 235505 228819 2 1946157 0 1000000 = true := by
  decide +kernel

private theorem partL538k14h14_3 : entry false policyL538k14h14 14 14 228819 223729 2 1918403 0 1000000 = true := by
  decide +kernel

private theorem partL538k14h14_4 : entry false policyL538k14h14 14 14 223729 220713 2 1897003 0 1000000 = true := by
  decide +kernel

private theorem partL538k14h14_5 : entry false policyL538k14h14 14 14 220713 218623 2 1884207 0 1000000 = true := by
  decide +kernel

private theorem partL538k14h14_6 : entry false policyL538k14h14 14 14 218623 216925 2 1875287 0 1000000 = true := by
  decide +kernel

private theorem partL538k14h14_8 : entry false policyL538k14h14 14 14 216925 201695 3 1868011 0 318135 = true := by
  decide +kernel

private theorem partL538k14h14_9 : entry false policyL538k14h14 14 14 201695 193556 3 1801421 0 318135 = true := by
  decide +kernel

private theorem partL538k14h14_10 : entry false policyL538k14h14 14 14 193556 189649 3 1764801 0 318135 = true := by
  decide +kernel

private theorem partL538k14h14_11 : entry false policyL538k14h14 14 14 189649 187150 3 1746951 0 318135 = true := by
  decide +kernel

private theorem partL538k14h14_13 : entry false policyL538k14h14 14 14 187150 173794 3 1735435 0 159067 = true := by
  decide +kernel

private theorem partL538k14h14_14 : entry false policyL538k14h14 14 14 173794 160605 3 1672547 0 159067 = true := by
  decide +kernel

private theorem partL538k14h14_15 : entry false policyL538k14h14 14 14 160605 150526 3 1608025 0 159067 = true := by
  decide +kernel

private theorem partL538k14h14_16 : entry false policyL538k14h14 14 14 150526 143810 3 1556909 0 159067 = true := by
  decide +kernel

private theorem partL538k14h14_17 : entry false policyL538k14h14 14 14 143810 138126 3 1521893 0 159067 = true := by
  decide +kernel

private theorem partL538k14h14_18 : entry false policyL538k14h14 14 14 138126 134155 3 1491615 0 159067 = true := by
  decide +kernel

private theorem partL538k14h14_19 : entry false policyL538k14h14 14 14 134155 131308 3 1470089 0 159067 = true := by
  decide +kernel

private theorem partL538k14h14_20 : entry false policyL538k14h14 14 14 131308 128668 3 1454459 0 159067 = true := by
  decide +kernel

private theorem partL538k14h14_21 : entry false policyL538k14h14 14 14 128668 126162 3 1439815 0 159067 = true := by
  decide +kernel

private theorem partL538k14h14_23 : entry false policyL538k14h14 14 14 126162 113152 3 1425773 0 79533 = true := by
  decide +kernel

private theorem partL538k14h14_24 : entry false policyL538k14h14 14 14 113152 96509 4 1350525 0 79533 = true := by
  decide +kernel

private theorem partL538k14h14_25 : entry false policyL538k14h14 14 14 96509 80315 4 1247637 0 79533 = true := by
  decide +kernel

private theorem partL538k14h14_26 : entry false policyL538k14h14 14 14 80315 68241 4 1138599 0 79533 = true := by
  decide +kernel

private theorem partL538k14h14_27 : entry false policyL538k14h14 14 14 68241 59552 4 1049921 0 79533 = true := by
  decide +kernel

private theorem partL538k14h14_28 : entry false policyL538k14h14 14 14 59552 53167 4 981133 0 79533 = true := by
  decide +kernel

private theorem partL538k14h14_29 : entry false policyL538k14h14 14 14 53167 48759 4 927321 0 79533 = true := by
  decide +kernel

private theorem partL538k14h14_30 : entry false policyL538k14h14 14 14 48759 46103 4 888259 0 79533 = true := by
  decide +kernel

private theorem partL538k14h14_31 : entry false policyL538k14h14 14 14 46103 44436 4 863867 0 79533 = true := by
  decide +kernel

private theorem partL538k14h14_33 : entry false policyL538k14h14 14 14 44436 39632 4 848195 0 39766 = true := by
  decide +kernel

private theorem partL538k14h14_34 : entry false policyL538k14h14 14 14 39632 36689 4 801313 0 39766 = true := by
  decide +kernel

private theorem partL538k14h14_35 : entry false policyL538k14h14 14 14 36689 34595 4 771177 0 39766 = true := by
  decide +kernel

private theorem partL538k14h14_37 : entry false policyL538k14h14 14 14 34595 31855 4 748991 0 19883 = true := by
  decide +kernel

private theorem partL538k14h14_38 : entry false policyL538k14h14 14 14 31855 30300 4 718921 0 19883 = true := by
  decide +kernel

private theorem partL538k14h14_40 : entry false policyL538k14h14 14 14 30300 26130 4 964909666184 0 9941 = true := by
  decide +kernel

private theorem partL538k14h14_41 : entry false policyL538k14h14 14 14 26130 17381 4 984627636218 0 9941 = true := by
  decide +kernel

private theorem partL538k14h14_42 : entry false policyL538k14h14 14 14 17381 0 4 1026765559114 0 9941 = true := by
  decide +kernel

private theorem chainL538k14h14_41 : ChainAt false policyL538k14h14 14 14 26130 0 9941 :=
  ChainAt.cons partL538k14h14_41 (ChainAt.endAt partL538k14h14_42)

private theorem partL538k14h14_43 : entry false policyL538k14h14 14 14 30300 25532 4 925533587336 9941 19883 = true := by
  decide +kernel

private theorem partL538k14h14_44 : entry false policyL538k14h14 14 14 25532 15391 4 947925546722 9941 19883 = true := by
  decide +kernel

private theorem partL538k14h14_45 : entry false policyL538k14h14 14 14 15391 0 3 433690 9941 19883 = true := by
  decide +kernel

private theorem chainL538k14h14_44 : ChainAt false policyL538k14h14 14 14 25532 9941 19883 :=
  ChainAt.cons partL538k14h14_44 (ChainAt.endAt partL538k14h14_45)

private theorem chainL538k14h14_39 : ChainAt false policyL538k14h14 14 14 30300 0 19883 :=
  ChainAt.split (mid:=9941) (ChainAt.cons partL538k14h14_40 (chainL538k14h14_41)) (ChainAt.cons partL538k14h14_43 (chainL538k14h14_44))

private theorem partL538k14h14_46 : entry false policyL538k14h14 14 14 34595 30671 4 674083 19883 39766 = true := by
  decide +kernel

private theorem partL538k14h14_47 : entry false policyL538k14h14 14 14 30671 28160 4 884657506704 19883 39766 = true := by
  decide +kernel

private theorem partL538k14h14_48 : entry false policyL538k14h14 14 14 28160 23027 4 896315482448 19883 39766 = true := by
  decide +kernel

private theorem partL538k14h14_49 : entry false policyL538k14h14 14 14 23027 11204 4 504060 19883 39766 = true := by
  decide +kernel

private theorem partL538k14h14_50 : entry false policyL538k14h14 14 14 11204 0 2 192352 19883 39766 = true := by
  decide +kernel

private theorem chainL538k14h14_36 : ChainAt false policyL538k14h14 14 14 34595 0 39766 :=
  ChainAt.split (mid:=19883) (ChainAt.cons partL538k14h14_37 (ChainAt.cons partL538k14h14_38 (chainL538k14h14_39))) (ChainAt.cons partL538k14h14_46 (ChainAt.cons partL538k14h14_47 (ChainAt.cons partL538k14h14_48 (ChainAt.cons partL538k14h14_49 (ChainAt.endAt partL538k14h14_50)))))

private theorem partL538k14h14_51 : entry false policyL538k14h14 14 14 44436 37443 4 716335 39766 79533 = true := by
  decide +kernel

private theorem partL538k14h14_52 : entry false policyL538k14h14 14 14 37443 32954 4 620525 39766 79533 = true := by
  decide +kernel

private theorem partL538k14h14_53 : entry false policyL538k14h14 14 14 32954 28773 4 548713 39766 79533 = true := by
  decide +kernel

private theorem partL538k14h14_54 : entry false policyL538k14h14 14 14 28773 20691 4 469974 39766 79533 = true := by
  decide +kernel

private theorem partL538k14h14_55 : entry false policyL538k14h14 14 14 20691 0 3 900171123460 39766 79533 = true := by
  decide +kernel

private theorem chainL538k14h14_32 : ChainAt false policyL538k14h14 14 14 44436 0 79533 :=
  ChainAt.split (mid:=39766) (ChainAt.cons partL538k14h14_33 (ChainAt.cons partL538k14h14_34 (ChainAt.cons partL538k14h14_35 (chainL538k14h14_36)))) (ChainAt.cons partL538k14h14_51 (ChainAt.cons partL538k14h14_52 (ChainAt.cons partL538k14h14_53 (ChainAt.cons partL538k14h14_54 (ChainAt.endAt partL538k14h14_55)))))

private theorem chainL538k14h14_27 : ChainAt false policyL538k14h14 14 14 68241 0 79533 :=
  ChainAt.cons partL538k14h14_27 (ChainAt.cons partL538k14h14_28 (ChainAt.cons partL538k14h14_29 (ChainAt.cons partL538k14h14_30 (ChainAt.cons partL538k14h14_31 (chainL538k14h14_32)))))

private theorem partL538k14h14_56 : entry false policyL538k14h14 14 14 126162 104340 3 1350503 79533 159067 = true := by
  decide +kernel

private theorem partL538k14h14_57 : entry false policyL538k14h14 14 14 104340 84485 4 1192891 79533 159067 = true := by
  decide +kernel

private theorem partL538k14h14_58 : entry false policyL538k14h14 14 14 84485 68423 4 1024765 79533 159067 = true := by
  decide +kernel

private theorem partL538k14h14_59 : entry false policyL538k14h14 14 14 68423 54964 4 859629 79533 159067 = true := by
  decide +kernel

private theorem partL538k14h14_60 : entry false policyL538k14h14 14 14 54964 42114 4 682201 79533 159067 = true := by
  decide +kernel

private theorem partL538k14h14_61 : entry false policyL538k14h14 14 14 42114 28780 4 414791 79533 159067 = true := by
  decide +kernel

private theorem chainL538k14h14_62 : ChainAt false policyL538k14h14 14 14 28780 79533 159067 :=
  ChainAt.close (by decide +kernel : min 159067 (Maple.exteriorCost 28780) < 79533)

private theorem chainL538k14h14_60 : ChainAt false policyL538k14h14 14 14 54964 79533 159067 :=
  ChainAt.cons partL538k14h14_60 (ChainAt.cons partL538k14h14_61 (chainL538k14h14_62))

private theorem chainL538k14h14_22 : ChainAt false policyL538k14h14 14 14 126162 0 159067 :=
  ChainAt.split (mid:=79533) (ChainAt.cons partL538k14h14_23 (ChainAt.cons partL538k14h14_24 (ChainAt.cons partL538k14h14_25 (ChainAt.cons partL538k14h14_26 (chainL538k14h14_27))))) (ChainAt.cons partL538k14h14_56 (ChainAt.cons partL538k14h14_57 (ChainAt.cons partL538k14h14_58 (ChainAt.cons partL538k14h14_59 (chainL538k14h14_60)))))

private theorem chainL538k14h14_13 : ChainAt false policyL538k14h14 14 14 187150 0 159067 :=
  ChainAt.cons partL538k14h14_13 (ChainAt.cons partL538k14h14_14 (ChainAt.cons partL538k14h14_15 (ChainAt.cons partL538k14h14_16 (ChainAt.cons partL538k14h14_17 (ChainAt.cons partL538k14h14_18 (ChainAt.cons partL538k14h14_19 (ChainAt.cons partL538k14h14_20 (ChainAt.cons partL538k14h14_21 (chainL538k14h14_22)))))))))

private theorem partL538k14h14_63 : entry false policyL538k14h14 14 14 187150 167517 3 1673349 159067 318135 = true := by
  decide +kernel

private theorem partL538k14h14_64 : entry false policyL538k14h14 14 14 167517 149044 3 1551527 159067 318135 = true := by
  decide +kernel

private theorem partL538k14h14_65 : entry false policyL538k14h14 14 14 149044 126973 3 1424671 159067 318135 = true := by
  decide +kernel

private theorem partL538k14h14_66 : entry false policyL538k14h14 14 14 126973 107684 3 1250627 159067 318135 = true := by
  decide +kernel

private theorem partL538k14h14_67 : entry false policyL538k14h14 14 14 107684 85256 4 1065845 159067 318135 = true := by
  decide +kernel

private theorem partL538k14h14_68 : entry false policyL538k14h14 14 14 85256 58885 4 762191 159067 318135 = true := by
  decide +kernel

private theorem chainL538k14h14_69 : ChainAt false policyL538k14h14 14 14 58885 159067 318135 :=
  ChainAt.close (by decide +kernel : min 318135 (Maple.exteriorCost 58885) < 159067)

private theorem chainL538k14h14_63 : ChainAt false policyL538k14h14 14 14 187150 159067 318135 :=
  ChainAt.cons partL538k14h14_63 (ChainAt.cons partL538k14h14_64 (ChainAt.cons partL538k14h14_65 (ChainAt.cons partL538k14h14_66 (ChainAt.cons partL538k14h14_67 (ChainAt.cons partL538k14h14_68 (chainL538k14h14_69))))))

private theorem chainL538k14h14_12 : ChainAt false policyL538k14h14 14 14 187150 0 318135 :=
  ChainAt.split (mid:=159067) (chainL538k14h14_13) (chainL538k14h14_63)

private theorem partL538k14h14_70 : entry false policyL538k14h14 14 14 216925 186380 3 1794771 318135 1000000 = true := by
  decide +kernel

private theorem partL538k14h14_71 : entry false policyL538k14h14 14 14 186380 155012 3 1558791 318135 1000000 = true := by
  decide +kernel

private theorem partL538k14h14_72 : entry false policyL538k14h14 14 14 155012 116128 3 1224325 318135 1000000 = true := by
  decide +kernel

private theorem chainL538k14h14_73 : ChainAt false policyL538k14h14 14 14 116128 318135 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 116128) < 318135)

private theorem chainL538k14h14_7 : ChainAt false policyL538k14h14 14 14 216925 0 1000000 :=
  ChainAt.split (mid:=318135) (ChainAt.cons partL538k14h14_8 (ChainAt.cons partL538k14h14_9 (ChainAt.cons partL538k14h14_10 (ChainAt.cons partL538k14h14_11 (chainL538k14h14_12))))) (ChainAt.cons partL538k14h14_70 (ChainAt.cons partL538k14h14_71 (ChainAt.cons partL538k14h14_72 (chainL538k14h14_73))))

private theorem coverL538k14h14 : Covers false policyL538k14h14 14 14 :=
  ChainAt.cons partL538k14h14_0 (ChainAt.cons partL538k14h14_1 (ChainAt.cons partL538k14h14_2 (ChainAt.cons partL538k14h14_3 (ChainAt.cons partL538k14h14_4 (ChainAt.cons partL538k14h14_5 (ChainAt.cons partL538k14h14_6 (chainL538k14h14_7)))))))

theorem rangeL538k14h14 : Section 538 574 14 14 :=
  section_of (N:=538) (M:=574) (k:=14) (H:=14) (p:=9897) (u:=98627) (P:=30443) coverL538k14h14 tollL538k14h14 gainL538k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
