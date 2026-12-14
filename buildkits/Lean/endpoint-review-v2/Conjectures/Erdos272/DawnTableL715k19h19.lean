module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 715 to 727, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL715k19h19 : Mid.Policy := ⟨715, 727, 8, 5, 9293, 101330, false⟩

private theorem gainL715k19h19 : WorstPoint.Gram.checkGain true 18 46030 715 13 = true := by
  decide +kernel

private theorem tollL715k19h19 : WorstPoint.hitToll policyL715k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL715k19h19_0 : entry false policyL715k19h19 19 19 254000 142739 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_1 : entry false policyL715k19h19 19 19 142739 122887 4 1514435 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_2 : entry false policyL715k19h19 19 19 122887 109369 5 1405411 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_3 : entry false policyL715k19h19 19 19 109369 98995 5 1326041 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_4 : entry false policyL715k19h19 19 19 98995 92353 5 1261741 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_5 : entry false policyL715k19h19 19 19 92353 88182 5 1218787 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_6 : entry false policyL715k19h19 19 19 88182 85392 5 1191021 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_7 : entry false policyL715k19h19 19 19 85392 83502 5 1172079 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_8 : entry false policyL715k19h19 19 19 83502 82379 5 1159071 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_9 : entry false policyL715k19h19 19 19 82379 81727 5 1151271 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_10 : entry false policyL715k19h19 19 19 81727 81333 5 1146719 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_11 : entry false policyL715k19h19 19 19 81333 80869 5 1143959 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_12 : entry false policyL715k19h19 19 19 80869 80620 5 1140701 0 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_14 : entry false policyL715k19h19 19 19 80620 75907 5 1138949 0 88442 = true := by
  decide +kernel

private theorem partL715k19h19_15 : entry false policyL715k19h19 19 19 75907 73539 5 1105251 0 88442 = true := by
  decide +kernel

private theorem partL715k19h19_16 : entry false policyL715k19h19 19 19 73539 72041 5 1087925 0 88442 = true := by
  decide +kernel

private theorem partL715k19h19_17 : entry false policyL715k19h19 19 19 72041 71299 5 1076821 0 88442 = true := by
  decide +kernel

private theorem partL715k19h19_18 : entry false policyL715k19h19 19 19 71299 70902 5 1071277 0 88442 = true := by
  decide +kernel

private theorem partL715k19h19_19 : entry false policyL715k19h19 19 19 70902 70648 5 1068299 0 88442 = true := by
  decide +kernel

private theorem partL715k19h19_21 : entry false policyL715k19h19 19 19 70648 68078 5 1066389 0 44221 = true := by
  decide +kernel

private theorem partL715k19h19_22 : entry false policyL715k19h19 19 19 68078 64958 4 1046872 0 44221 = true := by
  decide +kernel

private theorem partL715k19h19_23 : entry false policyL715k19h19 19 19 64958 59897 4 1022676 0 44221 = true := by
  decide +kernel

private theorem partL715k19h19_24 : entry false policyL715k19h19 19 19 59897 51613 4 982156 0 44221 = true := by
  decide +kernel

private theorem partL715k19h19_25 : entry false policyL715k19h19 19 19 51613 37811 4 911940 0 44221 = true := by
  decide +kernel

private theorem partL715k19h19_26 : entry false policyL715k19h19 19 19 37811 14210 4 781004 0 44221 = true := by
  decide +kernel

private theorem partL715k19h19_27 : entry false policyL715k19h19 19 19 14210 0 2 480024 0 44221 = true := by
  decide +kernel

private theorem partL715k19h19_28 : entry false policyL715k19h19 19 19 70648 69938 5 1066389 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_29 : entry false policyL715k19h19 19 19 69938 69574 5 1061033 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_30 : entry false policyL715k19h19 19 19 69574 69192 4 1058276 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_31 : entry false policyL715k19h19 19 19 69192 68601 4 1055376 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_32 : entry false policyL715k19h19 19 19 68601 67501 4 1050872 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_33 : entry false policyL715k19h19 19 19 67501 65800 4 1042440 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_34 : entry false policyL715k19h19 19 19 65800 63055 4 1029262 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_35 : entry false policyL715k19h19 19 19 63055 58682 4 1007632 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_36 : entry false policyL715k19h19 19 19 58682 51666 4 972176 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_37 : entry false policyL715k19h19 19 19 51666 40172 4 912408 44221 88442 = true := by
  decide +kernel

private theorem partL715k19h19_38 : entry false policyL715k19h19 19 19 40172 20760 4 804920 44221 88442 = true := by
  decide +kernel

private theorem chainL715k19h19_39 : ChainAt false policyL715k19h19 19 19 20760 44221 88442 :=
  ChainAt.close (by decide +kernel : min 88442 (Maple.exteriorCost 20760) < 44221)

private theorem chainL715k19h19_34 : ChainAt false policyL715k19h19 19 19 65800 44221 88442 :=
  ChainAt.cons partL715k19h19_34 (ChainAt.cons partL715k19h19_35 (ChainAt.cons partL715k19h19_36 (ChainAt.cons partL715k19h19_37 (ChainAt.cons partL715k19h19_38 (chainL715k19h19_39)))))

private theorem chainL715k19h19_20 : ChainAt false policyL715k19h19 19 19 70648 0 88442 :=
  ChainAt.split (mid:=44221) (ChainAt.cons partL715k19h19_21 (ChainAt.cons partL715k19h19_22 (ChainAt.cons partL715k19h19_23 (ChainAt.cons partL715k19h19_24 (ChainAt.cons partL715k19h19_25 (ChainAt.cons partL715k19h19_26 (ChainAt.endAt partL715k19h19_27))))))) (ChainAt.cons partL715k19h19_28 (ChainAt.cons partL715k19h19_29 (ChainAt.cons partL715k19h19_30 (ChainAt.cons partL715k19h19_31 (ChainAt.cons partL715k19h19_32 (ChainAt.cons partL715k19h19_33 (chainL715k19h19_34)))))))

private theorem partL715k19h19_40 : entry false policyL715k19h19 19 19 80620 79292 5 1138949 88442 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_41 : entry false policyL715k19h19 19 19 79292 78404 5 1129555 88442 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_42 : entry false policyL715k19h19 19 19 78404 77674 5 1123231 88442 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_43 : entry false policyL715k19h19 19 19 77674 77257 5 1118005 88442 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_44 : entry false policyL715k19h19 19 19 77257 76977 5 1115007 88442 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_46 : entry false policyL715k19h19 19 19 76977 74716 5 1112991 88442 128261 = true := by
  decide +kernel

private theorem partL715k19h19_47 : entry false policyL715k19h19 19 19 74716 73390 5 1096571 88442 128261 = true := by
  decide +kernel

private theorem partL715k19h19_48 : entry false policyL715k19h19 19 19 73390 72495 5 1086825 88442 128261 = true := by
  decide +kernel

private theorem partL715k19h19_49 : entry false policyL715k19h19 19 19 72495 71962 5 1080197 88442 128261 = true := by
  decide +kernel

private theorem partL715k19h19_50 : entry false policyL715k19h19 19 19 71962 71632 5 1076231 88442 128261 = true := by
  decide +kernel

private theorem partL715k19h19_52 : entry false policyL715k19h19 19 19 71632 70101 5 1073769 88442 108351 = true := by
  decide +kernel

private theorem partL715k19h19_53 : entry false policyL715k19h19 19 19 70101 69075 5 1062265 88442 108351 = true := by
  decide +kernel

private theorem partL715k19h19_54 : entry false policyL715k19h19 19 19 69075 68234 4 1054486 88442 108351 = true := by
  decide +kernel

private theorem partL715k19h19_55 : entry false policyL715k19h19 19 19 68234 66795 4 1048066 88442 108351 = true := by
  decide +kernel

private theorem partL715k19h19_56 : entry false policyL715k19h19 19 19 66795 64472 4 1036990 88442 108351 = true := by
  decide +kernel

private theorem partL715k19h19_57 : entry false policyL715k19h19 19 19 64472 60773 4 1018854 88442 108351 = true := by
  decide +kernel

private theorem partL715k19h19_58 : entry false policyL715k19h19 19 19 60773 54719 4 989288 88442 108351 = true := by
  decide +kernel

private theorem partL715k19h19_59 : entry false policyL715k19h19 19 19 54719 44721 4 938884 88442 108351 = true := by
  decide +kernel

private theorem partL715k19h19_60 : entry false policyL715k19h19 19 19 44721 25553 4 849094 88442 108351 = true := by
  decide +kernel

private theorem chainL715k19h19_61 : ChainAt false policyL715k19h19 19 19 25553 88442 108351 :=
  ChainAt.close (by decide +kernel : min 108351 (Maple.exteriorCost 25553) < 88442)

private theorem chainL715k19h19_53 : ChainAt false policyL715k19h19 19 19 70101 88442 108351 :=
  ChainAt.cons partL715k19h19_53 (ChainAt.cons partL715k19h19_54 (ChainAt.cons partL715k19h19_55 (ChainAt.cons partL715k19h19_56 (ChainAt.cons partL715k19h19_57 (ChainAt.cons partL715k19h19_58 (ChainAt.cons partL715k19h19_59 (ChainAt.cons partL715k19h19_60 (chainL715k19h19_61))))))))

private theorem partL715k19h19_62 : entry false policyL715k19h19 19 19 71632 70217 5 1073769 108351 128261 = true := by
  decide +kernel

private theorem partL715k19h19_63 : entry false policyL715k19h19 19 19 70217 69220 5 1063141 108351 128261 = true := by
  decide +kernel

private theorem partL715k19h19_64 : entry false policyL715k19h19 19 19 69220 68521 5 1055589 108351 128261 = true := by
  decide +kernel

private theorem partL715k19h19_65 : entry false policyL715k19h19 19 19 68521 67380 4 1050262 108351 128261 = true := by
  decide +kernel

private theorem partL715k19h19_66 : entry false policyL715k19h19 19 19 67380 65564 4 1041508 108351 128261 = true := by
  decide +kernel

private theorem partL715k19h19_67 : entry false policyL715k19h19 19 19 65564 62608 4 1027420 108351 128261 = true := by
  decide +kernel

private theorem partL715k19h19_68 : entry false policyL715k19h19 19 19 62608 57734 4 1004064 108351 128261 = true := by
  decide +kernel

private theorem partL715k19h19_69 : entry false policyL715k19h19 19 19 57734 48982 4 964318 108351 128261 = true := by
  decide +kernel

private theorem chainL715k19h19_70 : ChainAt false policyL715k19h19 19 19 48982 108351 128261 :=
  ChainAt.close (by decide +kernel : min 128261 (Maple.exteriorCost 48982) < 108351)

private theorem chainL715k19h19_63 : ChainAt false policyL715k19h19 19 19 70217 108351 128261 :=
  ChainAt.cons partL715k19h19_63 (ChainAt.cons partL715k19h19_64 (ChainAt.cons partL715k19h19_65 (ChainAt.cons partL715k19h19_66 (ChainAt.cons partL715k19h19_67 (ChainAt.cons partL715k19h19_68 (ChainAt.cons partL715k19h19_69 (chainL715k19h19_70)))))))

private theorem chainL715k19h19_51 : ChainAt false policyL715k19h19 19 19 71632 88442 128261 :=
  ChainAt.split (mid:=108351) (ChainAt.cons partL715k19h19_52 (chainL715k19h19_53)) (ChainAt.cons partL715k19h19_62 (chainL715k19h19_63))

private theorem partL715k19h19_71 : entry false policyL715k19h19 19 19 76977 74908 5 1112991 128261 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_72 : entry false policyL715k19h19 19 19 74908 73175 5 1097975 128261 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_73 : entry false policyL715k19h19 19 19 73175 71595 5 1085237 128261 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_74 : entry false policyL715k19h19 19 19 71595 70140 5 1073491 128261 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_75 : entry false policyL715k19h19 19 19 70140 68718 5 1062561 128261 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_76 : entry false policyL715k19h19 19 19 68718 67136 5 1051767 128261 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_77 : entry false policyL715k19h19 19 19 67136 64503 4 1039626 128261 1000000 = true := by
  decide +kernel

private theorem partL715k19h19_78 : entry false policyL715k19h19 19 19 64503 59515 5 1019098 128261 1000000 = true := by
  decide +kernel

private theorem chainL715k19h19_79 : ChainAt false policyL715k19h19 19 19 59515 128261 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 59515) < 128261)

private theorem chainL715k19h19_78 : ChainAt false policyL715k19h19 19 19 64503 128261 1000000 :=
  ChainAt.cons partL715k19h19_78 (chainL715k19h19_79)

private theorem chainL715k19h19_45 : ChainAt false policyL715k19h19 19 19 76977 88442 1000000 :=
  ChainAt.split (mid:=128261) (ChainAt.cons partL715k19h19_46 (ChainAt.cons partL715k19h19_47 (ChainAt.cons partL715k19h19_48 (ChainAt.cons partL715k19h19_49 (ChainAt.cons partL715k19h19_50 (chainL715k19h19_51)))))) (ChainAt.cons partL715k19h19_71 (ChainAt.cons partL715k19h19_72 (ChainAt.cons partL715k19h19_73 (ChainAt.cons partL715k19h19_74 (ChainAt.cons partL715k19h19_75 (ChainAt.cons partL715k19h19_76 (ChainAt.cons partL715k19h19_77 (chainL715k19h19_78))))))))

private theorem chainL715k19h19_13 : ChainAt false policyL715k19h19 19 19 80620 0 1000000 :=
  ChainAt.split (mid:=88442) (ChainAt.cons partL715k19h19_14 (ChainAt.cons partL715k19h19_15 (ChainAt.cons partL715k19h19_16 (ChainAt.cons partL715k19h19_17 (ChainAt.cons partL715k19h19_18 (ChainAt.cons partL715k19h19_19 (chainL715k19h19_20))))))) (ChainAt.cons partL715k19h19_40 (ChainAt.cons partL715k19h19_41 (ChainAt.cons partL715k19h19_42 (ChainAt.cons partL715k19h19_43 (ChainAt.cons partL715k19h19_44 (chainL715k19h19_45))))))

private theorem coverL715k19h19 : Covers false policyL715k19h19 19 19 :=
  ChainAt.cons partL715k19h19_0 (ChainAt.cons partL715k19h19_1 (ChainAt.cons partL715k19h19_2 (ChainAt.cons partL715k19h19_3 (ChainAt.cons partL715k19h19_4 (ChainAt.cons partL715k19h19_5 (ChainAt.cons partL715k19h19_6 (ChainAt.cons partL715k19h19_7 (ChainAt.cons partL715k19h19_8 (ChainAt.cons partL715k19h19_9 (ChainAt.cons partL715k19h19_10 (ChainAt.cons partL715k19h19_11 (ChainAt.cons partL715k19h19_12 (chainL715k19h19_13)))))))))))))

theorem rangeL715k19h19 : Section 715 727 19 19 :=
  section_of (p:=9293) (u:=101330) (P:=46030) coverL715k19h19 tollL715k19h19 gainL715k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
