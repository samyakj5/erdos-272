module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 590 to 603, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL590k19h19 : Mid.Policy := ⟨590, 603, 8, 5, 10790, 104085, false⟩

private theorem gainL590k19h19 : WorstPoint.Gram.checkGain true 18 45072 590 14 = true := by
  decide +kernel

private theorem tollL590k19h19 : WorstPoint.crestToll policyL590k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL590k19h19_0 : entry false policyL590k19h19 19 19 254000 171568 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_1 : entry false policyL590k19h19 19 19 171568 160193 4 1660343 0 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_2 : entry false policyL590k19h19 19 19 160193 154280 5 1604477 0 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_3 : entry false policyL590k19h19 19 19 154280 150851 5 1574651 0 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_4 : entry false policyL590k19h19 19 19 150851 149070 5 1557093 0 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_5 : entry false policyL590k19h19 19 19 149070 148080 5 1547895 0 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_6 : entry false policyL590k19h19 19 19 148080 147613 5 1542759 0 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_7 : entry false policyL590k19h19 19 19 147613 147380 5 1540329 0 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_9 : entry false policyL590k19h19 19 19 147380 137438 5 1539117 0 179657 = true := by
  decide +kernel

private theorem partL590k19h19_10 : entry false policyL590k19h19 19 19 137438 133465 5 1486417 0 179657 = true := by
  decide +kernel

private theorem partL590k19h19_11 : entry false policyL590k19h19 19 19 133465 131648 5 1464827 0 179657 = true := by
  decide +kernel

private theorem partL590k19h19_12 : entry false policyL590k19h19 19 19 131648 130953 5 1454845 0 179657 = true := by
  decide +kernel

private theorem partL590k19h19_13 : entry false policyL590k19h19 19 19 130953 130705 5 1451009 0 179657 = true := by
  decide +kernel

private theorem partL590k19h19_15 : entry false policyL590k19h19 19 19 130705 123679 5 1449637 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_16 : entry false policyL590k19h19 19 19 123679 118217 5 1410233 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_17 : entry false policyL590k19h19 19 19 118217 114149 5 1378819 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_18 : entry false policyL590k19h19 19 19 114149 111437 5 1354949 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_19 : entry false policyL590k19h19 19 19 111437 109611 5 563345902142 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_20 : entry false policyL590k19h19 19 19 109611 107437 5 570301898114 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_21 : entry false policyL590k19h19 19 19 107437 104919 5 578615893228 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_22 : entry false policyL590k19h19 19 19 104919 101870 5 588285887444 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_23 : entry false policyL590k19h19 19 19 101870 98185 5 600053880246 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_24 : entry false policyL590k19h19 19 19 98185 93849 5 614369871258 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_25 : entry false policyL590k19h19 19 19 93849 88718 5 631341860242 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_26 : entry false policyL590k19h19 19 19 88718 82740 5 651609846542 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_27 : entry false policyL590k19h19 19 19 82740 75635 5 675483829576 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_28 : entry false policyL590k19h19 19 19 75635 67385 5 704237807820 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_29 : entry false policyL590k19h19 19 19 67385 56265 4 1041856 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_30 : entry false policyL590k19h19 19 19 56265 40414 4 952320 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_31 : entry false policyL590k19h19 19 19 40414 16554 4 807640 0 89828 = true := by
  decide +kernel

private theorem partL590k19h19_32 : entry false policyL590k19h19 19 19 16554 0 2 518160 0 89828 = true := by
  decide +kernel

private theorem chainL590k19h19_27 : ChainAt false policyL590k19h19 19 19 82740 0 89828 :=
  ChainAt.cons partL590k19h19_27 (ChainAt.cons partL590k19h19_28 (ChainAt.cons partL590k19h19_29 (ChainAt.cons partL590k19h19_30 (ChainAt.cons partL590k19h19_31 (ChainAt.endAt partL590k19h19_32)))))

private theorem partL590k19h19_33 : entry false policyL590k19h19 19 19 130705 122955 5 1368467 89828 179657 = true := by
  decide +kernel

private theorem partL590k19h19_34 : entry false policyL590k19h19 19 19 122955 118578 5 1314951 89828 179657 = true := by
  decide +kernel

private theorem partL590k19h19_35 : entry false policyL590k19h19 19 19 118578 116072 5 1283577 89828 179657 = true := by
  decide +kernel

private theorem partL590k19h19_36 : entry false policyL590k19h19 19 19 116072 114414 5 1265205 89828 179657 = true := by
  decide +kernel

private theorem partL590k19h19_37 : entry false policyL590k19h19 19 19 114414 113376 5 1252877 89828 179657 = true := by
  decide +kernel

private theorem partL590k19h19_38 : entry false policyL590k19h19 19 19 113376 112825 5 1245085 89828 179657 = true := by
  decide +kernel

private theorem partL590k19h19_39 : entry false policyL590k19h19 19 19 112825 112501 5 1240927 89828 179657 = true := by
  decide +kernel

private theorem partL590k19h19_40 : entry false policyL590k19h19 19 19 112501 112142 5 1238473 89828 179657 = true := by
  decide +kernel

private theorem partL590k19h19_41 : entry false policyL590k19h19 19 19 112142 111911 5 1235747 89828 179657 = true := by
  decide +kernel

private theorem partL590k19h19_43 : entry false policyL590k19h19 19 19 111911 109258 5 1233991 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_44 : entry false policyL590k19h19 19 19 109258 107322 5 243001456594 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_45 : entry false policyL590k19h19 19 19 107322 105054 5 250105448556 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_46 : entry false policyL590k19h19 19 19 105054 102263 5 258455438876 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_47 : entry false policyL590k19h19 19 19 102263 98806 5 268775426548 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_48 : entry false policyL590k19h19 19 19 98806 94648 5 281627410598 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_49 : entry false policyL590k19h19 19 19 94648 89527 5 297187390310 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_50 : entry false policyL590k19h19 19 19 89527 83294 5 316509363436 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_51 : entry false policyL590k19h19 19 19 83294 75652 5 340267327396 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_52 : entry false policyL590k19h19 19 19 75652 66154 5 369773276876 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_53 : entry false policyL590k19h19 19 19 66154 52880 5 793180 89828 134742 = true := by
  decide +kernel

private theorem partL590k19h19_54 : entry false policyL590k19h19 19 19 52880 29978 5 582832 89828 134742 = true := by
  decide +kernel

private theorem chainL590k19h19_55 : ChainAt false policyL590k19h19 19 19 29978 89828 134742 :=
  ChainAt.close (by decide +kernel : min 134742 (Maple.exteriorCost 29978) < 89828)

private theorem chainL590k19h19_45 : ChainAt false policyL590k19h19 19 19 107322 89828 134742 :=
  ChainAt.cons partL590k19h19_45 (ChainAt.cons partL590k19h19_46 (ChainAt.cons partL590k19h19_47 (ChainAt.cons partL590k19h19_48 (ChainAt.cons partL590k19h19_49 (ChainAt.cons partL590k19h19_50 (ChainAt.cons partL590k19h19_51 (ChainAt.cons partL590k19h19_52 (ChainAt.cons partL590k19h19_53 (ChainAt.cons partL590k19h19_54 (chainL590k19h19_55))))))))))

private theorem partL590k19h19_56 : entry false policyL590k19h19 19 19 111911 109450 5 1159145 134742 179657 = true := by
  decide +kernel

private theorem partL590k19h19_57 : entry false policyL590k19h19 19 19 109450 107908 5 1136643 134742 179657 = true := by
  decide +kernel

private theorem partL590k19h19_58 : entry false policyL590k19h19 19 19 107908 106966 5 1122239 134742 179657 = true := by
  decide +kernel

private theorem partL590k19h19_59 : entry false policyL590k19h19 19 19 106966 106388 5 1113319 134742 179657 = true := by
  decide +kernel

private theorem partL590k19h19_60 : entry false policyL590k19h19 19 19 106388 106005 5 1107797 134742 179657 = true := by
  decide +kernel

private theorem partL590k19h19_61 : entry false policyL590k19h19 19 19 106005 105749 5 1104119 134742 179657 = true := by
  decide +kernel

private theorem partL590k19h19_63 : entry false policyL590k19h19 19 19 105749 102008 5 95691197340 134742 157199 = true := by
  decide +kernel

private theorem partL590k19h19_64 : entry false policyL590k19h19 19 19 102008 97250 5 109263173972 134742 157199 = true := by
  decide +kernel

private theorem partL590k19h19_65 : entry false policyL590k19h19 19 19 97250 91245 5 126649141724 134742 157199 = true := by
  decide +kernel

private theorem partL590k19h19_66 : entry false policyL590k19h19 19 19 91245 83490 5 148791096030 134742 157199 = true := by
  decide +kernel

private theorem partL590k19h19_67 : entry false policyL590k19h19 19 19 83490 73226 5 177727025634 134742 157199 = true := by
  decide +kernel

private theorem partL590k19h19_68 : entry false policyL590k19h19 19 19 73226 58783 5 216638897434 134742 157199 = true := by
  decide +kernel

private theorem chainL590k19h19_69 : ChainAt false policyL590k19h19 19 19 58783 134742 157199 :=
  ChainAt.close (by decide +kernel : min 157199 (Maple.exteriorCost 58783) < 134742)

private theorem partL590k19h19_70 : entry false policyL590k19h19 19 19 105749 102977 5 16617064756 157199 179657 = true := by
  decide +kernel

private theorem partL590k19h19_71 : entry false policyL590k19h19 19 19 102977 99374 5 26581043692 157199 179657 = true := by
  decide +kernel

private theorem partL590k19h19_72 : entry false policyL590k19h19 19 19 99374 94674 5 39597014192 157199 179657 = true := by
  decide +kernel

private theorem partL590k19h19_73 : entry false policyL590k19h19 19 19 94674 88398 5 56692971290 157199 179657 = true := by
  decide +kernel

private theorem partL590k19h19_74 : entry false policyL590k19h19 19 19 88398 79858 5 79732903232 157199 179657 = true := by
  decide +kernel

private theorem partL590k19h19_75 : entry false policyL590k19h19 19 19 79858 66081 5 111480774326 157199 179657 = true := by
  decide +kernel

private theorem chainL590k19h19_76 : ChainAt false policyL590k19h19 19 19 66081 157199 179657 :=
  ChainAt.close (by decide +kernel : min 179657 (Maple.exteriorCost 66081) < 157199)

private theorem chainL590k19h19_62 : ChainAt false policyL590k19h19 19 19 105749 134742 179657 :=
  ChainAt.split (mid:=157199) (ChainAt.cons partL590k19h19_63 (ChainAt.cons partL590k19h19_64 (ChainAt.cons partL590k19h19_65 (ChainAt.cons partL590k19h19_66 (ChainAt.cons partL590k19h19_67 (ChainAt.cons partL590k19h19_68 (chainL590k19h19_69))))))) (ChainAt.cons partL590k19h19_70 (ChainAt.cons partL590k19h19_71 (ChainAt.cons partL590k19h19_72 (ChainAt.cons partL590k19h19_73 (ChainAt.cons partL590k19h19_74 (ChainAt.cons partL590k19h19_75 (chainL590k19h19_76)))))))

private theorem chainL590k19h19_58 : ChainAt false policyL590k19h19 19 19 107908 134742 179657 :=
  ChainAt.cons partL590k19h19_58 (ChainAt.cons partL590k19h19_59 (ChainAt.cons partL590k19h19_60 (ChainAt.cons partL590k19h19_61 (chainL590k19h19_62))))

private theorem chainL590k19h19_42 : ChainAt false policyL590k19h19 19 19 111911 89828 179657 :=
  ChainAt.split (mid:=134742) (ChainAt.cons partL590k19h19_43 (ChainAt.cons partL590k19h19_44 (chainL590k19h19_45))) (ChainAt.cons partL590k19h19_56 (ChainAt.cons partL590k19h19_57 (chainL590k19h19_58)))

private theorem chainL590k19h19_14 : ChainAt false policyL590k19h19 19 19 130705 0 179657 :=
  ChainAt.split (mid:=89828) (ChainAt.cons partL590k19h19_15 (ChainAt.cons partL590k19h19_16 (ChainAt.cons partL590k19h19_17 (ChainAt.cons partL590k19h19_18 (ChainAt.cons partL590k19h19_19 (ChainAt.cons partL590k19h19_20 (ChainAt.cons partL590k19h19_21 (ChainAt.cons partL590k19h19_22 (ChainAt.cons partL590k19h19_23 (ChainAt.cons partL590k19h19_24 (ChainAt.cons partL590k19h19_25 (ChainAt.cons partL590k19h19_26 (chainL590k19h19_27))))))))))))) (ChainAt.cons partL590k19h19_33 (ChainAt.cons partL590k19h19_34 (ChainAt.cons partL590k19h19_35 (ChainAt.cons partL590k19h19_36 (ChainAt.cons partL590k19h19_37 (ChainAt.cons partL590k19h19_38 (ChainAt.cons partL590k19h19_39 (ChainAt.cons partL590k19h19_40 (ChainAt.cons partL590k19h19_41 (chainL590k19h19_42))))))))))

private theorem chainL590k19h19_13 : ChainAt false policyL590k19h19 19 19 130953 0 179657 :=
  ChainAt.cons partL590k19h19_13 (chainL590k19h19_14)

private theorem partL590k19h19_77 : entry false policyL590k19h19 19 19 147380 138328 5 1387487 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_78 : entry false policyL590k19h19 19 19 138328 131614 5 1314193 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_79 : entry false policyL590k19h19 19 19 131614 126463 5 1255953 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_80 : entry false policyL590k19h19 19 19 126463 122215 5 1208555 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_81 : entry false policyL590k19h19 19 19 122215 118982 5 1167369 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_82 : entry false policyL590k19h19 19 19 118982 116229 5 1134553 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_83 : entry false policyL590k19h19 19 19 116229 113872 5 1105467 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_84 : entry false policyL590k19h19 19 19 113872 111873 5 1079627 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_85 : entry false policyL590k19h19 19 19 111873 110033 5 1056957 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_86 : entry false policyL590k19h19 19 19 110033 108446 5 1035417 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_87 : entry false policyL590k19h19 19 19 108446 107034 5 1016269 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_88 : entry false policyL590k19h19 19 19 107034 105813 5 998747 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_89 : entry false policyL590k19h19 19 19 105813 104725 5 983195 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_90 : entry false policyL590k19h19 19 19 104725 103557 5 969003 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_91 : entry false policyL590k19h19 19 19 103557 102284 5 953387 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_92 : entry false policyL590k19h19 19 19 102284 101044 5 935883 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_93 : entry false policyL590k19h19 19 19 101044 99864 5 918303 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_94 : entry false policyL590k19h19 19 19 99864 98693 5 901041 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_95 : entry false policyL590k19h19 19 19 98693 96943 5 883342 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_96 : entry false policyL590k19h19 19 19 96943 94011 5 855712 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_97 : entry false policyL590k19h19 19 19 94011 88410 5 805574 179657 1000000 = true := by
  decide +kernel

private theorem partL590k19h19_98 : entry false policyL590k19h19 19 19 88410 76923 5 740689772 179657 1000000 = true := by
  decide +kernel

private theorem chainL590k19h19_99 : ChainAt false policyL590k19h19 19 19 76923 179657 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 76923) < 179657)

private theorem chainL590k19h19_95 : ChainAt false policyL590k19h19 19 19 98693 179657 1000000 :=
  ChainAt.cons partL590k19h19_95 (ChainAt.cons partL590k19h19_96 (ChainAt.cons partL590k19h19_97 (ChainAt.cons partL590k19h19_98 (chainL590k19h19_99))))

private theorem chainL590k19h19_81 : ChainAt false policyL590k19h19 19 19 122215 179657 1000000 :=
  ChainAt.cons partL590k19h19_81 (ChainAt.cons partL590k19h19_82 (ChainAt.cons partL590k19h19_83 (ChainAt.cons partL590k19h19_84 (ChainAt.cons partL590k19h19_85 (ChainAt.cons partL590k19h19_86 (ChainAt.cons partL590k19h19_87 (ChainAt.cons partL590k19h19_88 (ChainAt.cons partL590k19h19_89 (ChainAt.cons partL590k19h19_90 (ChainAt.cons partL590k19h19_91 (ChainAt.cons partL590k19h19_92 (ChainAt.cons partL590k19h19_93 (ChainAt.cons partL590k19h19_94 (chainL590k19h19_95))))))))))))))

private theorem chainL590k19h19_8 : ChainAt false policyL590k19h19 19 19 147380 0 1000000 :=
  ChainAt.split (mid:=179657) (ChainAt.cons partL590k19h19_9 (ChainAt.cons partL590k19h19_10 (ChainAt.cons partL590k19h19_11 (ChainAt.cons partL590k19h19_12 (chainL590k19h19_13))))) (ChainAt.cons partL590k19h19_77 (ChainAt.cons partL590k19h19_78 (ChainAt.cons partL590k19h19_79 (ChainAt.cons partL590k19h19_80 (chainL590k19h19_81)))))

private theorem coverL590k19h19 : Covers false policyL590k19h19 19 19 :=
  ChainAt.cons partL590k19h19_0 (ChainAt.cons partL590k19h19_1 (ChainAt.cons partL590k19h19_2 (ChainAt.cons partL590k19h19_3 (ChainAt.cons partL590k19h19_4 (ChainAt.cons partL590k19h19_5 (ChainAt.cons partL590k19h19_6 (ChainAt.cons partL590k19h19_7 (chainL590k19h19_8))))))))

theorem rangeL590k19h19 : Section 590 603 19 19 :=
  section_of (p:=10790) (u:=104085) (P:=45072) coverL590k19h19 tollL590k19h19 gainL590k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
