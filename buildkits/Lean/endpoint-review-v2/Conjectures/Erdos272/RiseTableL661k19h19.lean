module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 661 to 689, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL661k19h19 : Mid.Policy := ⟨661, 689, 8, 5, 10134, 102011, false⟩

private theorem gainL661k19h19 : WorstPoint.Gram.checkGain true 18 45579 661 29 = true := by
  decide +kernel

private theorem tollL661k19h19 : WorstPoint.hitToll policyL661k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL661k19h19_0 : entry false policyL661k19h19 19 19 254000 156937 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_1 : entry false policyL661k19h19 19 19 156937 139880 4 1587813 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_2 : entry false policyL661k19h19 19 19 139880 131811 5 1499223 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_3 : entry false policyL661k19h19 19 19 131811 127267 5 1455433 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_4 : entry false policyL661k19h19 19 19 127267 124689 5 1430183 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_5 : entry false policyL661k19h19 19 19 124689 119245 5 1415655 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_6 : entry false policyL661k19h19 19 19 119245 113831 5 1384477 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_7 : entry false policyL661k19h19 19 19 113831 109416 5 1352757 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_8 : entry false policyL661k19h19 19 19 109416 106197 5 1326325 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_9 : entry false policyL661k19h19 19 19 106197 103860 5 1306717 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_10 : entry false policyL661k19h19 19 19 103860 102394 5 1292295 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_11 : entry false policyL661k19h19 19 19 102394 101188 5 1283165 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_12 : entry false policyL661k19h19 19 19 101188 100406 5 1275605 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_13 : entry false policyL661k19h19 19 19 100406 99940 5 1270679 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_14 : entry false policyL661k19h19 19 19 99940 99433 5 1267733 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_15 : entry false policyL661k19h19 19 19 99433 99093 5 1264521 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_16 : entry false policyL661k19h19 19 19 99093 98872 5 1262363 0 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_18 : entry false policyL661k19h19 19 19 98872 92764 5 1260959 0 111248 = true := by
  decide +kernel

private theorem partL661k19h19_19 : entry false policyL661k19h19 19 19 92764 89154 5 1221489 0 111248 = true := by
  decide +kernel

private theorem partL661k19h19_20 : entry false policyL661k19h19 19 19 89154 87172 5 1197549 0 111248 = true := by
  decide +kernel

private theorem partL661k19h19_21 : entry false policyL661k19h19 19 19 87172 86123 5 1184199 0 111248 = true := by
  decide +kernel

private theorem partL661k19h19_22 : entry false policyL661k19h19 19 19 86123 85560 5 1177071 0 111248 = true := by
  decide +kernel

private theorem partL661k19h19_23 : entry false policyL661k19h19 19 19 85560 85278 5 1173227 0 111248 = true := by
  decide +kernel

private theorem partL661k19h19_24 : entry false policyL661k19h19 19 19 85278 84880 5 1171297 0 111248 = true := by
  decide +kernel

private theorem partL661k19h19_26 : entry false policyL661k19h19 19 19 84880 81530 5 1168569 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_27 : entry false policyL661k19h19 19 19 81530 79617 5 1145341 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_28 : entry false policyL661k19h19 19 19 79617 78569 5 1131861 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_29 : entry false policyL661k19h19 19 19 78569 77916 5 1124409 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_30 : entry false policyL661k19h19 19 19 77916 77483 5 1119738 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_31 : entry false policyL661k19h19 19 19 77483 76772 5 1116632 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_32 : entry false policyL661k19h19 19 19 76772 75727 5 1111512 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_33 : entry false policyL661k19h19 19 19 75727 74212 5 1103942 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_34 : entry false policyL661k19h19 19 19 74212 71995 5 1092876 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_35 : entry false policyL661k19h19 19 19 71995 68717 5 1076476 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_36 : entry false policyL661k19h19 19 19 68717 63807 5 1051758 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_37 : entry false policyL661k19h19 19 19 63807 56421 5 1013602 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_38 : entry false policyL661k19h19 19 19 56421 45383 5 953326 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_39 : entry false policyL661k19h19 19 19 45383 28050 4 855332 0 55624 = true := by
  decide +kernel

private theorem partL661k19h19_40 : entry false policyL661k19h19 19 19 28050 0 4 673126 0 55624 = true := by
  decide +kernel

private theorem chainL661k19h19_27 : ChainAt false policyL661k19h19 19 19 81530 0 55624 :=
  ChainAt.cons partL661k19h19_27 (ChainAt.cons partL661k19h19_28 (ChainAt.cons partL661k19h19_29 (ChainAt.cons partL661k19h19_30 (ChainAt.cons partL661k19h19_31 (ChainAt.cons partL661k19h19_32 (ChainAt.cons partL661k19h19_33 (ChainAt.cons partL661k19h19_34 (ChainAt.cons partL661k19h19_35 (ChainAt.cons partL661k19h19_36 (ChainAt.cons partL661k19h19_37 (ChainAt.cons partL661k19h19_38 (ChainAt.cons partL661k19h19_39 (ChainAt.endAt partL661k19h19_40)))))))))))))

private theorem partL661k19h19_41 : entry false policyL661k19h19 19 19 84880 82169 5 1076461 55624 111248 = true := by
  decide +kernel

private theorem partL661k19h19_42 : entry false policyL661k19h19 19 19 82169 80525 5 1053645 55624 111248 = true := by
  decide +kernel

private theorem partL661k19h19_43 : entry false policyL661k19h19 19 19 80525 79555 5 1039537 55624 111248 = true := by
  decide +kernel

private theorem partL661k19h19_44 : entry false policyL661k19h19 19 19 79555 79003 5 1031109 55624 111248 = true := by
  decide +kernel

private theorem partL661k19h19_45 : entry false policyL661k19h19 19 19 79003 78565 5 1026279 55624 111248 = true := by
  decide +kernel

private theorem partL661k19h19_46 : entry false policyL661k19h19 19 19 78565 78298 5 1022429 55624 111248 = true := by
  decide +kernel

private theorem partL661k19h19_48 : entry false policyL661k19h19 19 19 78298 76409 5 1020073 55624 83436 = true := by
  decide +kernel

private theorem partL661k19h19_49 : entry false policyL661k19h19 19 19 76409 74995 5 1003228 55624 83436 = true := by
  decide +kernel

private theorem partL661k19h19_50 : entry false policyL661k19h19 19 19 74995 72900 5 990408 55624 83436 = true := by
  decide +kernel

private theorem partL661k19h19_51 : entry false policyL661k19h19 19 19 72900 69797 5 971060 55624 83436 = true := by
  decide +kernel

private theorem partL661k19h19_52 : entry false policyL661k19h19 19 19 69797 65186 5 941574 55624 83436 = true := by
  decide +kernel

private theorem partL661k19h19_53 : entry false policyL661k19h19 19 19 65186 58228 5 895704 55624 83436 = true := by
  decide +kernel

private theorem partL661k19h19_54 : entry false policyL661k19h19 19 19 58228 47542 5 820872 55624 83436 = true := by
  decide +kernel

private theorem partL661k19h19_55 : entry false policyL661k19h19 19 19 47542 30627 5 687210 55624 83436 = true := by
  decide +kernel

private theorem partL661k19h19_56 : entry false policyL661k19h19 19 19 30627 0 4 354066 55624 83436 = true := by
  decide +kernel

private theorem partL661k19h19_57 : entry false policyL661k19h19 19 19 78298 76002 5 953097 83436 111248 = true := by
  decide +kernel

private theorem partL661k19h19_58 : entry false policyL661k19h19 19 19 76002 74427 5 929277 83436 111248 = true := by
  decide +kernel

private theorem partL661k19h19_59 : entry false policyL661k19h19 19 19 74427 72537 5 912494 83436 111248 = true := by
  decide +kernel

private theorem partL661k19h19_60 : entry false policyL661k19h19 19 19 72537 69695 5 891842 83436 111248 = true := by
  decide +kernel

private theorem partL661k19h19_61 : entry false policyL661k19h19 19 19 69695 65379 5 859622 83436 111248 = true := by
  decide +kernel

private theorem partL661k19h19_62 : entry false policyL661k19h19 19 19 65379 58817 5 807586 83436 111248 = true := by
  decide +kernel

private theorem partL661k19h19_63 : entry false policyL661k19h19 19 19 58817 48471 5 719100 83436 111248 = true := by
  decide +kernel

private theorem partL661k19h19_64 : entry false policyL661k19h19 19 19 48471 30016 5 538712 83436 111248 = true := by
  decide +kernel

private theorem chainL661k19h19_65 : ChainAt false policyL661k19h19 19 19 30016 83436 111248 :=
  ChainAt.close (by decide +kernel : min 111248 (Maple.exteriorCost 30016) < 83436)

private theorem chainL661k19h19_47 : ChainAt false policyL661k19h19 19 19 78298 55624 111248 :=
  ChainAt.split (mid:=83436) (ChainAt.cons partL661k19h19_48 (ChainAt.cons partL661k19h19_49 (ChainAt.cons partL661k19h19_50 (ChainAt.cons partL661k19h19_51 (ChainAt.cons partL661k19h19_52 (ChainAt.cons partL661k19h19_53 (ChainAt.cons partL661k19h19_54 (ChainAt.cons partL661k19h19_55 (ChainAt.endAt partL661k19h19_56))))))))) (ChainAt.cons partL661k19h19_57 (ChainAt.cons partL661k19h19_58 (ChainAt.cons partL661k19h19_59 (ChainAt.cons partL661k19h19_60 (ChainAt.cons partL661k19h19_61 (ChainAt.cons partL661k19h19_62 (ChainAt.cons partL661k19h19_63 (ChainAt.cons partL661k19h19_64 (chainL661k19h19_65)))))))))

private theorem chainL661k19h19_42 : ChainAt false policyL661k19h19 19 19 82169 55624 111248 :=
  ChainAt.cons partL661k19h19_42 (ChainAt.cons partL661k19h19_43 (ChainAt.cons partL661k19h19_44 (ChainAt.cons partL661k19h19_45 (ChainAt.cons partL661k19h19_46 (chainL661k19h19_47)))))

private theorem chainL661k19h19_25 : ChainAt false policyL661k19h19 19 19 84880 0 111248 :=
  ChainAt.split (mid:=55624) (ChainAt.cons partL661k19h19_26 (chainL661k19h19_27)) (ChainAt.cons partL661k19h19_41 (chainL661k19h19_42))

private theorem partL661k19h19_66 : entry false policyL661k19h19 19 19 98872 93750 5 1086785 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_67 : entry false policyL661k19h19 19 19 93750 89806 5 1037807 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_68 : entry false policyL661k19h19 19 19 89806 86409 5 997979 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_69 : entry false policyL661k19h19 19 19 86409 83645 5 961949 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_70 : entry false policyL661k19h19 19 19 83645 81145 5 931277 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_71 : entry false policyL661k19h19 19 19 81145 79136 5 902337 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_72 : entry false policyL661k19h19 19 19 79136 77308 5 878153 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_73 : entry false policyL661k19h19 19 19 77308 75709 5 855339 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_74 : entry false policyL661k19h19 19 19 75709 74331 5 834685 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_75 : entry false policyL661k19h19 19 19 74331 73041 5 816305 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_76 : entry false policyL661k19h19 19 19 73041 71783 5 798564 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_77 : entry false policyL661k19h19 19 19 71783 69540 5 780718 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_78 : entry false policyL661k19h19 19 19 69540 65548 5 747388 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_79 : entry false policyL661k19h19 19 19 65548 58251 5 682084 111248 1000000 = true := by
  decide +kernel

private theorem partL661k19h19_80 : entry false policyL661k19h19 19 19 58251 43663 5 528246 111248 1000000 = true := by
  decide +kernel

private theorem chainL661k19h19_81 : ChainAt false policyL661k19h19 19 19 43663 111248 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 43663) < 111248)

private theorem chainL661k19h19_75 : ChainAt false policyL661k19h19 19 19 74331 111248 1000000 :=
  ChainAt.cons partL661k19h19_75 (ChainAt.cons partL661k19h19_76 (ChainAt.cons partL661k19h19_77 (ChainAt.cons partL661k19h19_78 (ChainAt.cons partL661k19h19_79 (ChainAt.cons partL661k19h19_80 (chainL661k19h19_81))))))

private theorem chainL661k19h19_17 : ChainAt false policyL661k19h19 19 19 98872 0 1000000 :=
  ChainAt.split (mid:=111248) (ChainAt.cons partL661k19h19_18 (ChainAt.cons partL661k19h19_19 (ChainAt.cons partL661k19h19_20 (ChainAt.cons partL661k19h19_21 (ChainAt.cons partL661k19h19_22 (ChainAt.cons partL661k19h19_23 (ChainAt.cons partL661k19h19_24 (chainL661k19h19_25)))))))) (ChainAt.cons partL661k19h19_66 (ChainAt.cons partL661k19h19_67 (ChainAt.cons partL661k19h19_68 (ChainAt.cons partL661k19h19_69 (ChainAt.cons partL661k19h19_70 (ChainAt.cons partL661k19h19_71 (ChainAt.cons partL661k19h19_72 (ChainAt.cons partL661k19h19_73 (ChainAt.cons partL661k19h19_74 (chainL661k19h19_75))))))))))

private theorem chainL661k19h19_13 : ChainAt false policyL661k19h19 19 19 100406 0 1000000 :=
  ChainAt.cons partL661k19h19_13 (ChainAt.cons partL661k19h19_14 (ChainAt.cons partL661k19h19_15 (ChainAt.cons partL661k19h19_16 (chainL661k19h19_17))))

private theorem coverL661k19h19 : Covers false policyL661k19h19 19 19 :=
  ChainAt.cons partL661k19h19_0 (ChainAt.cons partL661k19h19_1 (ChainAt.cons partL661k19h19_2 (ChainAt.cons partL661k19h19_3 (ChainAt.cons partL661k19h19_4 (ChainAt.cons partL661k19h19_5 (ChainAt.cons partL661k19h19_6 (ChainAt.cons partL661k19h19_7 (ChainAt.cons partL661k19h19_8 (ChainAt.cons partL661k19h19_9 (ChainAt.cons partL661k19h19_10 (ChainAt.cons partL661k19h19_11 (ChainAt.cons partL661k19h19_12 (chainL661k19h19_13)))))))))))))

theorem rangeL661k19h19 : Section 661 689 19 19 :=
  section_of (p:=10134) (u:=102011) (P:=45579) coverL661k19h19 tollL661k19h19 gainL661k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
