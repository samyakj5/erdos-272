module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 690 to 702, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL690k20h20 : Mid.Policy := ⟨690, 702, 8, 5, 9832, 102962, false⟩

private theorem gainL690k20h20 : WorstPoint.Gram.checkGain true 19 49082 690 13 = true := by
  decide +kernel

private theorem tollL690k20h20 : WorstPoint.hitToll policyL690k20h20 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL690k20h20_0 : entry false policyL690k20h20 20 20 254000 150492 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_1 : entry false policyL690k20h20 20 20 150492 134724 5 1554933 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_2 : entry false policyL690k20h20 20 20 134724 128180 5 1471393 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_3 : entry false policyL690k20h20 20 20 128180 125375 5 1435291 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_4 : entry false policyL690k20h20 20 20 125375 123982 5 1419535 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_5 : entry false policyL690k20h20 20 20 123982 118273 5 1411645 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_6 : entry false policyL690k20h20 20 20 118273 113507 5 1378835 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_7 : entry false policyL690k20h20 20 20 113507 110328 5 1350833 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_8 : entry false policyL690k20h20 20 20 110328 108098 5 1331829 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_9 : entry false policyL690k20h20 20 20 108098 106701 5 1318333 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_10 : entry false policyL690k20h20 20 20 106701 105885 5 1309807 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_11 : entry false policyL690k20h20 20 20 105885 105466 5 1304801 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_12 : entry false policyL690k20h20 20 20 105466 105213 5 1302223 0 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_14 : entry false policyL690k20h20 20 20 105213 99207 5 1300665 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_15 : entry false policyL690k20h20 20 20 99207 96390 5 1263087 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_16 : entry false policyL690k20h20 20 20 96390 95165 5 1245071 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_17 : entry false policyL690k20h20 20 20 95165 94243 5 1237155 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_18 : entry false policyL690k20h20 20 20 94243 93155 5 1231162 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_19 : entry false policyL690k20h20 20 20 93155 91824 5 1224054 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_20 : entry false policyL690k20h20 20 20 91824 90182 5 1215300 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_21 : entry false policyL690k20h20 20 20 90182 88095 5 1204414 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_22 : entry false policyL690k20h20 20 20 88095 85346 5 1190434 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_23 : entry false policyL690k20h20 20 20 85346 81793 5 1171762 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_24 : entry false policyL690k20h20 20 20 81793 77386 5 1147180 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_25 : entry false policyL690k20h20 20 20 77386 71440 5 1115934 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_26 : entry false policyL690k20h20 20 20 71440 63720 5 1072332 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_27 : entry false policyL690k20h20 20 20 63720 53420 5 1012914 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_28 : entry false policyL690k20h20 20 20 53420 38878 4 927712 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_29 : entry false policyL690k20h20 20 20 38878 13817 4 791902 0 119491 = true := by
  decide +kernel

private theorem partL690k20h20_30 : entry false policyL690k20h20 20 20 13817 0 2 473384 0 119491 = true := by
  decide +kernel

private theorem chainL690k20h20_27 : ChainAt false policyL690k20h20 20 20 63720 0 119491 :=
  ChainAt.cons partL690k20h20_27 (ChainAt.cons partL690k20h20_28 (ChainAt.cons partL690k20h20_29 (ChainAt.endAt partL690k20h20_30)))

private theorem partL690k20h20_31 : entry false policyL690k20h20 20 20 105213 104098 5 1300665 119491 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_32 : entry false policyL690k20h20 20 20 104098 103492 5 1293771 119491 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_33 : entry false policyL690k20h20 20 20 103492 102957 5 1290009 119491 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_34 : entry false policyL690k20h20 20 20 102957 102660 5 1286679 119491 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_36 : entry false policyL690k20h20 20 20 102660 99734 5 1284825 119491 175897 = true := by
  decide +kernel

private theorem partL690k20h20_37 : entry false policyL690k20h20 20 20 99734 98281 5 1266429 119491 175897 = true := by
  decide +kernel

private theorem partL690k20h20_38 : entry false policyL690k20h20 20 20 98281 97627 5 1257195 119491 175897 = true := by
  decide +kernel

private theorem partL690k20h20_39 : entry false policyL690k20h20 20 20 97627 97299 5 1253015 119491 175897 = true := by
  decide +kernel

private theorem partL690k20h20_41 : entry false policyL690k20h20 20 20 97299 95431 5 1250913 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_42 : entry false policyL690k20h20 20 20 95431 94523 5 1238879 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_43 : entry false policyL690k20h20 20 20 94523 93801 5 1232984 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_44 : entry false policyL690k20h20 20 20 93801 92921 5 1228278 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_45 : entry false policyL690k20h20 20 20 92921 91808 5 1222518 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_46 : entry false policyL690k20h20 20 20 91808 90404 5 1215194 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_47 : entry false policyL690k20h20 20 20 90404 88607 5 1205892 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_48 : entry false policyL690k20h20 20 20 88607 86251 5 1193878 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_49 : entry false policyL690k20h20 20 20 86251 83198 5 1177942 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_50 : entry false policyL690k20h20 20 20 83198 79298 5 1156964 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_51 : entry false policyL690k20h20 20 20 79298 74151 5 1129598 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_52 : entry false policyL690k20h20 20 20 74151 66791 5 1092428 119491 147694 = true := by
  decide +kernel

private theorem partL690k20h20_53 : entry false policyL690k20h20 20 20 66791 55906 5 1036960 119491 147694 = true := by
  decide +kernel

private theorem chainL690k20h20_54 : ChainAt false policyL690k20h20 20 20 55906 119491 147694 :=
  ChainAt.close (by decide +kernel : min 147694 (Maple.exteriorCost 55906) < 119491)

private theorem chainL690k20h20_44 : ChainAt false policyL690k20h20 20 20 93801 119491 147694 :=
  ChainAt.cons partL690k20h20_44 (ChainAt.cons partL690k20h20_45 (ChainAt.cons partL690k20h20_46 (ChainAt.cons partL690k20h20_47 (ChainAt.cons partL690k20h20_48 (ChainAt.cons partL690k20h20_49 (ChainAt.cons partL690k20h20_50 (ChainAt.cons partL690k20h20_51 (ChainAt.cons partL690k20h20_52 (ChainAt.cons partL690k20h20_53 (chainL690k20h20_54))))))))))

private theorem partL690k20h20_55 : entry false policyL690k20h20 20 20 97299 96260 5 1250913 147694 175897 = true := by
  decide +kernel

private theorem partL690k20h20_56 : entry false policyL690k20h20 20 20 96260 95709 5 1244233 147694 175897 = true := by
  decide +kernel

private theorem partL690k20h20_57 : entry false policyL690k20h20 20 20 95709 95414 5 1240677 147694 175897 = true := by
  decide +kernel

private theorem partL690k20h20_58 : entry false policyL690k20h20 20 20 95414 94909 5 1238769 147694 175897 = true := by
  decide +kernel

private theorem partL690k20h20_60 : entry false policyL690k20h20 20 20 94909 93654 5 1235495 147694 161795 = true := by
  decide +kernel

private theorem partL690k20h20_61 : entry false policyL690k20h20 20 20 93654 92538 5 1227318 147694 161795 = true := by
  decide +kernel

private theorem partL690k20h20_62 : entry false policyL690k20h20 20 20 92538 91083 5 1220004 147694 161795 = true := by
  decide +kernel

private theorem partL690k20h20_63 : entry false policyL690k20h20 20 20 91083 89184 5 1210400 147694 161795 = true := by
  decide +kernel

private theorem partL690k20h20_64 : entry false policyL690k20h20 20 20 89184 86679 5 1197748 147694 161795 = true := by
  decide +kernel

private theorem partL690k20h20_65 : entry false policyL690k20h20 20 20 86679 83324 5 1180852 147694 161795 = true := by
  decide +kernel

private theorem partL690k20h20_66 : entry false policyL690k20h20 20 20 83324 78863 5 1157836 147694 161795 = true := by
  decide +kernel

private theorem partL690k20h20_67 : entry false policyL690k20h20 20 20 78863 72626 5 1126504 147694 161795 = true := by
  decide +kernel

private theorem partL690k20h20_68 : entry false policyL690k20h20 20 20 72626 62486 5 1081170 147694 161795 = true := by
  decide +kernel

private theorem chainL690k20h20_69 : ChainAt false policyL690k20h20 20 20 62486 147694 161795 :=
  ChainAt.close (by decide +kernel : min 161795 (Maple.exteriorCost 62486) < 147694)

private theorem partL690k20h20_70 : entry false policyL690k20h20 20 20 94909 93800 5 1235495 161795 175897 = true := by
  decide +kernel

private theorem partL690k20h20_71 : entry false policyL690k20h20 20 20 93800 93027 5 1228272 161795 175897 = true := by
  decide +kernel

private theorem partL690k20h20_72 : entry false policyL690k20h20 20 20 93027 92014 5 1223214 161795 175897 = true := by
  decide +kernel

private theorem partL690k20h20_73 : entry false policyL690k20h20 20 20 92014 90675 5 1216554 161795 175897 = true := by
  decide +kernel

private theorem partL690k20h20_74 : entry false policyL690k20h20 20 20 90675 88885 5 1207692 161795 175897 = true := by
  decide +kernel

private theorem partL690k20h20_75 : entry false policyL690k20h20 20 20 88885 86443 5 1195744 161795 175897 = true := by
  decide +kernel

private theorem partL690k20h20_76 : entry false policyL690k20h20 20 20 86443 83017 5 1179248 161795 175897 = true := by
  decide +kernel

private theorem partL690k20h20_77 : entry false policyL690k20h20 20 20 83017 78227 5 1155708 161795 175897 = true := by
  decide +kernel

private theorem partL690k20h20_78 : entry false policyL690k20h20 20 20 78227 70663 5 1121964 161795 175897 = true := by
  decide +kernel

private theorem chainL690k20h20_79 : ChainAt false policyL690k20h20 20 20 70663 161795 175897 :=
  ChainAt.close (by decide +kernel : min 175897 (Maple.exteriorCost 70663) < 161795)

private theorem chainL690k20h20_59 : ChainAt false policyL690k20h20 20 20 94909 147694 175897 :=
  ChainAt.split (mid:=161795) (ChainAt.cons partL690k20h20_60 (ChainAt.cons partL690k20h20_61 (ChainAt.cons partL690k20h20_62 (ChainAt.cons partL690k20h20_63 (ChainAt.cons partL690k20h20_64 (ChainAt.cons partL690k20h20_65 (ChainAt.cons partL690k20h20_66 (ChainAt.cons partL690k20h20_67 (ChainAt.cons partL690k20h20_68 (chainL690k20h20_69)))))))))) (ChainAt.cons partL690k20h20_70 (ChainAt.cons partL690k20h20_71 (ChainAt.cons partL690k20h20_72 (ChainAt.cons partL690k20h20_73 (ChainAt.cons partL690k20h20_74 (ChainAt.cons partL690k20h20_75 (ChainAt.cons partL690k20h20_76 (ChainAt.cons partL690k20h20_77 (ChainAt.cons partL690k20h20_78 (chainL690k20h20_79))))))))))

private theorem chainL690k20h20_58 : ChainAt false policyL690k20h20 20 20 95414 147694 175897 :=
  ChainAt.cons partL690k20h20_58 (chainL690k20h20_59)

private theorem chainL690k20h20_40 : ChainAt false policyL690k20h20 20 20 97299 119491 175897 :=
  ChainAt.split (mid:=147694) (ChainAt.cons partL690k20h20_41 (ChainAt.cons partL690k20h20_42 (ChainAt.cons partL690k20h20_43 (chainL690k20h20_44)))) (ChainAt.cons partL690k20h20_55 (ChainAt.cons partL690k20h20_56 (ChainAt.cons partL690k20h20_57 (chainL690k20h20_58))))

private theorem partL690k20h20_80 : entry false policyL690k20h20 20 20 102660 100871 5 1284825 175897 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_81 : entry false policyL690k20h20 20 20 100871 99528 5 1273609 175897 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_82 : entry false policyL690k20h20 20 20 99528 98688 5 1265125 175897 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_83 : entry false policyL690k20h20 20 20 98688 98118 5 1259787 175897 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_84 : entry false policyL690k20h20 20 20 98118 97724 5 1256153 175897 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_85 : entry false policyL690k20h20 20 20 97724 97452 5 1253635 175897 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_86 : entry false policyL690k20h20 20 20 97452 97229 5 1251895 175897 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_88 : entry false policyL690k20h20 20 20 97229 95896 5 1250465 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_89 : entry false policyL690k20h20 20 20 95896 95158 5 1241885 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_90 : entry false policyL690k20h20 20 20 95158 94266 5 1237109 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_91 : entry false policyL690k20h20 20 20 94266 93776 5 1231313 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_92 : entry false policyL690k20h20 20 20 93776 93456 5 1228117 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_93 : entry false policyL690k20h20 20 20 93456 93122 5 1226024 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_94 : entry false policyL690k20h20 20 20 93122 92675 5 1223836 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_95 : entry false policyL690k20h20 20 20 92675 92073 5 1220904 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_96 : entry false policyL690k20h20 20 20 92073 91283 5 1216942 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_97 : entry false policyL690k20h20 20 20 91283 90160 5 1211724 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_98 : entry false policyL690k20h20 20 20 90160 88643 5 1204268 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_99 : entry false policyL690k20h20 20 20 88643 86391 5 1194120 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_100 : entry false policyL690k20h20 20 20 86391 82543 5 1178894 175897 197089 = true := by
  decide +kernel

private theorem partL690k20h20_101 : entry false policyL690k20h20 20 20 82543 75929 5 1152412 175897 197089 = true := by
  decide +kernel

private theorem chainL690k20h20_102 : ChainAt false policyL690k20h20 20 20 75929 175897 197089 :=
  ChainAt.close (by decide +kernel : min 197089 (Maple.exteriorCost 75929) < 175897)

private theorem chainL690k20h20_88 : ChainAt false policyL690k20h20 20 20 97229 175897 197089 :=
  ChainAt.cons partL690k20h20_88 (ChainAt.cons partL690k20h20_89 (ChainAt.cons partL690k20h20_90 (ChainAt.cons partL690k20h20_91 (ChainAt.cons partL690k20h20_92 (ChainAt.cons partL690k20h20_93 (ChainAt.cons partL690k20h20_94 (ChainAt.cons partL690k20h20_95 (ChainAt.cons partL690k20h20_96 (ChainAt.cons partL690k20h20_97 (ChainAt.cons partL690k20h20_98 (ChainAt.cons partL690k20h20_99 (ChainAt.cons partL690k20h20_100 (ChainAt.cons partL690k20h20_101 (chainL690k20h20_102))))))))))))))

private theorem partL690k20h20_103 : entry false policyL690k20h20 20 20 97229 95139 5 1250465 197089 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_104 : entry false policyL690k20h20 20 20 95139 92852 5 1236987 197089 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_105 : entry false policyL690k20h20 20 20 92852 90642 5 1222066 197089 1000000 = true := by
  decide +kernel

private theorem partL690k20h20_106 : entry false policyL690k20h20 20 20 90642 86614 5 1207474 197089 1000000 = true := by
  decide +kernel

private theorem chainL690k20h20_107 : ChainAt false policyL690k20h20 20 20 86614 197089 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 86614) < 197089)

private theorem chainL690k20h20_103 : ChainAt false policyL690k20h20 20 20 97229 197089 1000000 :=
  ChainAt.cons partL690k20h20_103 (ChainAt.cons partL690k20h20_104 (ChainAt.cons partL690k20h20_105 (ChainAt.cons partL690k20h20_106 (chainL690k20h20_107))))

private theorem chainL690k20h20_87 : ChainAt false policyL690k20h20 20 20 97229 175897 1000000 :=
  ChainAt.split (mid:=197089) (chainL690k20h20_88) (chainL690k20h20_103)

private theorem chainL690k20h20_35 : ChainAt false policyL690k20h20 20 20 102660 119491 1000000 :=
  ChainAt.split (mid:=175897) (ChainAt.cons partL690k20h20_36 (ChainAt.cons partL690k20h20_37 (ChainAt.cons partL690k20h20_38 (ChainAt.cons partL690k20h20_39 (chainL690k20h20_40))))) (ChainAt.cons partL690k20h20_80 (ChainAt.cons partL690k20h20_81 (ChainAt.cons partL690k20h20_82 (ChainAt.cons partL690k20h20_83 (ChainAt.cons partL690k20h20_84 (ChainAt.cons partL690k20h20_85 (ChainAt.cons partL690k20h20_86 (chainL690k20h20_87))))))))

private theorem chainL690k20h20_13 : ChainAt false policyL690k20h20 20 20 105213 0 1000000 :=
  ChainAt.split (mid:=119491) (ChainAt.cons partL690k20h20_14 (ChainAt.cons partL690k20h20_15 (ChainAt.cons partL690k20h20_16 (ChainAt.cons partL690k20h20_17 (ChainAt.cons partL690k20h20_18 (ChainAt.cons partL690k20h20_19 (ChainAt.cons partL690k20h20_20 (ChainAt.cons partL690k20h20_21 (ChainAt.cons partL690k20h20_22 (ChainAt.cons partL690k20h20_23 (ChainAt.cons partL690k20h20_24 (ChainAt.cons partL690k20h20_25 (ChainAt.cons partL690k20h20_26 (chainL690k20h20_27)))))))))))))) (ChainAt.cons partL690k20h20_31 (ChainAt.cons partL690k20h20_32 (ChainAt.cons partL690k20h20_33 (ChainAt.cons partL690k20h20_34 (chainL690k20h20_35)))))

private theorem coverL690k20h20 : Covers false policyL690k20h20 20 20 :=
  ChainAt.cons partL690k20h20_0 (ChainAt.cons partL690k20h20_1 (ChainAt.cons partL690k20h20_2 (ChainAt.cons partL690k20h20_3 (ChainAt.cons partL690k20h20_4 (ChainAt.cons partL690k20h20_5 (ChainAt.cons partL690k20h20_6 (ChainAt.cons partL690k20h20_7 (ChainAt.cons partL690k20h20_8 (ChainAt.cons partL690k20h20_9 (ChainAt.cons partL690k20h20_10 (ChainAt.cons partL690k20h20_11 (ChainAt.cons partL690k20h20_12 (chainL690k20h20_13)))))))))))))

theorem rangeL690k20h20 : Section 690 702 20 20 :=
  section_of (p:=9832) (u:=102962) (P:=49082) coverL690k20h20 tollL690k20h20 gainL690k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
