module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 587 to 589, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL587k17h17 : Mid.Policy := ⟨587, 589, 8, 5, 9908, 102302, false⟩

private theorem gainL587k17h17 : WorstPoint.Gram.checkGain true 16 39859 587 3 = true := by
  decide +kernel

private theorem tollL587k17h17 : WorstPoint.crestToll policyL587k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL587k17h17_0 : entry false policyL587k17h17 17 17 254000 158091 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_1 : entry false policyL587k17h17 17 17 158091 138709 4 1593939 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_2 : entry false policyL587k17h17 17 17 138709 128585 4 1493259 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_3 : entry false policyL587k17h17 17 17 128585 122931 4 1437863 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_4 : entry false policyL587k17h17 17 17 122931 114973 4 1405973 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_5 : entry false policyL587k17h17 17 17 114973 108399 4 1359819 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_6 : entry false policyL587k17h17 17 17 108399 103718 4 1320473 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_7 : entry false policyL587k17h17 17 17 103718 100594 4 1291723 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_8 : entry false policyL587k17h17 17 17 100594 98659 4 1272175 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_9 : entry false policyL587k17h17 17 17 98659 97327 4 1259913 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_10 : entry false policyL587k17h17 17 17 97327 96502 4 1251403 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_11 : entry false policyL587k17h17 17 17 96502 95966 4 1246103 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_12 : entry false policyL587k17h17 17 17 95966 95628 4 1242647 0 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_14 : entry false policyL587k17h17 17 17 95628 89694 4 1240463 0 107098 = true := by
  decide +kernel

private theorem partL587k17h17_15 : entry false policyL587k17h17 17 17 89694 86545 4 1201471 0 107098 = true := by
  decide +kernel

private theorem partL587k17h17_16 : entry false policyL587k17h17 17 17 86545 85016 4 1180253 0 107098 = true := by
  decide +kernel

private theorem partL587k17h17_17 : entry false policyL587k17h17 17 17 85016 83990 4 1169813 0 107098 = true := by
  decide +kernel

private theorem partL587k17h17_18 : entry false policyL587k17h17 17 17 83990 83477 4 1162753 0 107098 = true := by
  decide +kernel

private theorem partL587k17h17_19 : entry false policyL587k17h17 17 17 83477 83231 4 1159207 0 107098 = true := by
  decide +kernel

private theorem partL587k17h17_21 : entry false policyL587k17h17 17 17 83231 80178 4 1157503 0 53549 = true := by
  decide +kernel

private theorem partL587k17h17_22 : entry false policyL587k17h17 17 17 80178 78651 4 1136141 0 53549 = true := by
  decide +kernel

private theorem partL587k17h17_23 : entry false policyL587k17h17 17 17 78651 77868 4 1125303 0 53549 = true := by
  decide +kernel

private theorem partL587k17h17_24 : entry false policyL587k17h17 17 17 77868 77514 4 1119705 0 53549 = true := by
  decide +kernel

private theorem partL587k17h17_26 : entry false policyL587k17h17 17 17 77514 75645 4 1117165 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_27 : entry false policyL587k17h17 17 17 75645 74701 4 1103657 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_28 : entry false policyL587k17h17 17 17 74701 73401 4 767431864200 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_29 : entry false policyL587k17h17 17 17 73401 71519 4 772915860130 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_30 : entry false policyL587k17h17 17 17 71519 68720 4 780881854112 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_31 : entry false policyL587k17h17 17 17 68720 64530 4 792793844882 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_32 : entry false policyL587k17h17 17 17 64530 58296 4 810767830388 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_33 : entry false policyL587k17h17 17 17 58296 48984 4 837837807130 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_34 : entry false policyL587k17h17 17 17 48984 34909 4 879035767838 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_35 : entry false policyL587k17h17 17 17 34909 13138 4 943175694044 0 26774 = true := by
  decide +kernel

private theorem partL587k17h17_36 : entry false policyL587k17h17 17 17 13138 0 2 461996 0 26774 = true := by
  decide +kernel

private theorem chainL587k17h17_27 : ChainAt false policyL587k17h17 17 17 75645 0 26774 :=
  ChainAt.cons partL587k17h17_27 (ChainAt.cons partL587k17h17_28 (ChainAt.cons partL587k17h17_29 (ChainAt.cons partL587k17h17_30 (ChainAt.cons partL587k17h17_31 (ChainAt.cons partL587k17h17_32 (ChainAt.cons partL587k17h17_33 (ChainAt.cons partL587k17h17_34 (ChainAt.cons partL587k17h17_35 (ChainAt.endAt partL587k17h17_36)))))))))

private theorem partL587k17h17_37 : entry false policyL587k17h17 17 17 77514 76201 4 1071407 26774 53549 = true := by
  decide +kernel

private theorem partL587k17h17_38 : entry false policyL587k17h17 17 17 76201 75534 4 1060997 26774 53549 = true := by
  decide +kernel

private theorem partL587k17h17_39 : entry false policyL587k17h17 17 17 75534 75189 4 1055669 26774 53549 = true := by
  decide +kernel

private theorem partL587k17h17_41 : entry false policyL587k17h17 17 17 75189 72981 4 663353716252 26774 40161 = true := by
  decide +kernel

private theorem partL587k17h17_42 : entry false policyL587k17h17 17 17 72981 69647 4 672517707518 26774 40161 = true := by
  decide +kernel

private theorem partL587k17h17_43 : entry false policyL587k17h17 17 17 69647 64668 4 686439693774 26774 40161 = true := by
  decide +kernel

private theorem partL587k17h17_44 : entry false policyL587k17h17 17 17 64668 57189 4 707421671872 26774 40161 = true := by
  decide +kernel

private theorem partL587k17h17_45 : entry false policyL587k17h17 17 17 57189 45835 4 739385635310 26774 40161 = true := by
  decide +kernel

private theorem partL587k17h17_46 : entry false policyL587k17h17 17 17 45835 28320 4 788991568570 26774 40161 = true := by
  decide +kernel

private theorem partL587k17h17_47 : entry false policyL587k17h17 17 17 28320 0 4 548786 26774 40161 = true := by
  decide +kernel

private theorem partL587k17h17_48 : entry false policyL587k17h17 17 17 75189 74001 4 612827639096 40161 53549 = true := by
  decide +kernel

private theorem partL587k17h17_49 : entry false policyL587k17h17 17 17 74001 72205 4 617715633846 40161 53549 = true := by
  decide +kernel

private theorem partL587k17h17_50 : entry false policyL587k17h17 17 17 72205 69548 4 625129625718 40161 53549 = true := by
  decide +kernel

private theorem partL587k17h17_51 : entry false policyL587k17h17 17 17 69548 65550 4 636147613250 40161 53549 = true := by
  decide +kernel

private theorem partL587k17h17_52 : entry false policyL587k17h17 17 17 65550 59537 4 652849593398 40161 53549 = true := by
  decide +kernel

private theorem partL587k17h17_53 : entry false policyL587k17h17 17 17 59537 50437 4 678247560676 40161 53549 = true := by
  decide +kernel

private theorem partL587k17h17_54 : entry false policyL587k17h17 17 17 50437 36489 4 717349502720 40161 53549 = true := by
  decide +kernel

private theorem partL587k17h17_55 : entry false policyL587k17h17 17 17 36489 14270 4 778949381422 40161 53549 = true := by
  decide +kernel

private theorem chainL587k17h17_56 : ChainAt false policyL587k17h17 17 17 14270 40161 53549 :=
  ChainAt.close (by decide +kernel : min 53549 (Maple.exteriorCost 14270) < 40161)

private theorem chainL587k17h17_40 : ChainAt false policyL587k17h17 17 17 75189 26774 53549 :=
  ChainAt.split (mid:=40161) (ChainAt.cons partL587k17h17_41 (ChainAt.cons partL587k17h17_42 (ChainAt.cons partL587k17h17_43 (ChainAt.cons partL587k17h17_44 (ChainAt.cons partL587k17h17_45 (ChainAt.cons partL587k17h17_46 (ChainAt.endAt partL587k17h17_47))))))) (ChainAt.cons partL587k17h17_48 (ChainAt.cons partL587k17h17_49 (ChainAt.cons partL587k17h17_50 (ChainAt.cons partL587k17h17_51 (ChainAt.cons partL587k17h17_52 (ChainAt.cons partL587k17h17_53 (ChainAt.cons partL587k17h17_54 (ChainAt.cons partL587k17h17_55 (chainL587k17h17_56)))))))))

private theorem chainL587k17h17_38 : ChainAt false policyL587k17h17 17 17 76201 26774 53549 :=
  ChainAt.cons partL587k17h17_38 (ChainAt.cons partL587k17h17_39 (chainL587k17h17_40))

private theorem chainL587k17h17_25 : ChainAt false policyL587k17h17 17 17 77514 0 53549 :=
  ChainAt.split (mid:=26774) (ChainAt.cons partL587k17h17_26 (chainL587k17h17_27)) (ChainAt.cons partL587k17h17_37 (chainL587k17h17_38))

private theorem partL587k17h17_57 : entry false policyL587k17h17 17 17 83231 81123 4 1067049 53549 107098 = true := by
  decide +kernel

private theorem partL587k17h17_58 : entry false policyL587k17h17 17 17 81123 80003 4 1049251 53549 107098 = true := by
  decide +kernel

private theorem partL587k17h17_59 : entry false policyL587k17h17 17 17 80003 79439 4 1039655 53549 107098 = true := by
  decide +kernel

private theorem partL587k17h17_60 : entry false policyL587k17h17 17 17 79439 79121 4 1034787 53549 107098 = true := by
  decide +kernel

private theorem partL587k17h17_62 : entry false policyL587k17h17 17 17 79121 77422 4 1032029 53549 80323 = true := by
  decide +kernel

private theorem partL587k17h17_63 : entry false policyL587k17h17 17 17 77422 76463 4 1017159 53549 80323 = true := by
  decide +kernel

private theorem partL587k17h17_64 : entry false policyL587k17h17 17 17 76463 75960 4 1008655 53549 80323 = true := by
  decide +kernel

private theorem partL587k17h17_65 : entry false policyL587k17h17 17 17 75960 75698 4 1004163 53549 80323 = true := by
  decide +kernel

private theorem partL587k17h17_67 : entry false policyL587k17h17 17 17 75698 74655 4 1001815 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_68 : entry false policyL587k17h17 17 17 74655 74064 4 992403 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_69 : entry false policyL587k17h17 17 17 74064 73246 4 567207554230 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_70 : entry false policyL587k17h17 17 17 73246 72058 4 570555550078 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_71 : entry false policyL587k17h17 17 17 72058 70279 4 575427543942 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_72 : entry false policyL587k17h17 17 17 70279 67581 4 582745534508 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_73 : entry false policyL587k17h17 17 17 67581 63521 4 593895519594 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_74 : entry false policyL587k17h17 17 17 63521 57448 4 610799495626 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_75 : entry false policyL587k17h17 17 17 57448 48214 4 636365455666 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_76 : entry false policyL587k17h17 17 17 48214 33867 4 675917381926 53549 66936 = true := by
  decide +kernel

private theorem partL587k17h17_77 : entry false policyL587k17h17 17 17 33867 9291 4 464092 53549 66936 = true := by
  decide +kernel

private theorem chainL587k17h17_78 : ChainAt false policyL587k17h17 17 17 9291 53549 66936 :=
  ChainAt.close (by decide +kernel : min 66936 (Maple.exteriorCost 9291) < 53549)

private theorem chainL587k17h17_77 : ChainAt false policyL587k17h17 17 17 33867 53549 66936 :=
  ChainAt.cons partL587k17h17_77 (chainL587k17h17_78)

private theorem partL587k17h17_79 : entry false policyL587k17h17 17 17 75698 74616 4 970211 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_80 : entry false policyL587k17h17 17 17 74616 73995 4 959753 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_81 : entry false policyL587k17h17 17 17 73995 73659 4 953689 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_82 : entry false policyL587k17h17 17 17 73659 73395 5 950389 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_83 : entry false policyL587k17h17 17 17 73395 73129 4 519991467776 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_84 : entry false policyL587k17h17 17 17 73129 72735 4 521073466228 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_85 : entry false policyL587k17h17 17 17 72735 72105 4 522675463918 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_86 : entry false policyL587k17h17 17 17 72105 71189 4 525241460190 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_87 : entry false policyL587k17h17 17 17 71189 69813 4 528977454684 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_88 : entry false policyL587k17h17 17 17 69813 67762 4 534605446224 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_89 : entry false policyL587k17h17 17 17 67762 64670 4 543021433148 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_90 : entry false policyL587k17h17 17 17 64670 60007 4 555781412298 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_91 : entry false policyL587k17h17 17 17 60007 52882 4 575183377806 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_92 : entry false policyL587k17h17 17 17 52882 41856 4 605215315786 66936 80323 = true := by
  decide +kernel

private theorem partL587k17h17_93 : entry false policyL587k17h17 17 17 41856 23952 4 652657180078 66936 80323 = true := by
  decide +kernel

private theorem chainL587k17h17_94 : ChainAt false policyL587k17h17 17 17 23952 66936 80323 :=
  ChainAt.close (by decide +kernel : min 80323 (Maple.exteriorCost 23952) < 66936)

private theorem chainL587k17h17_89 : ChainAt false policyL587k17h17 17 17 67762 66936 80323 :=
  ChainAt.cons partL587k17h17_89 (ChainAt.cons partL587k17h17_90 (ChainAt.cons partL587k17h17_91 (ChainAt.cons partL587k17h17_92 (ChainAt.cons partL587k17h17_93 (chainL587k17h17_94)))))

private theorem chainL587k17h17_66 : ChainAt false policyL587k17h17 17 17 75698 53549 80323 :=
  ChainAt.split (mid:=66936) (ChainAt.cons partL587k17h17_67 (ChainAt.cons partL587k17h17_68 (ChainAt.cons partL587k17h17_69 (ChainAt.cons partL587k17h17_70 (ChainAt.cons partL587k17h17_71 (ChainAt.cons partL587k17h17_72 (ChainAt.cons partL587k17h17_73 (ChainAt.cons partL587k17h17_74 (ChainAt.cons partL587k17h17_75 (ChainAt.cons partL587k17h17_76 (chainL587k17h17_77))))))))))) (ChainAt.cons partL587k17h17_79 (ChainAt.cons partL587k17h17_80 (ChainAt.cons partL587k17h17_81 (ChainAt.cons partL587k17h17_82 (ChainAt.cons partL587k17h17_83 (ChainAt.cons partL587k17h17_84 (ChainAt.cons partL587k17h17_85 (ChainAt.cons partL587k17h17_86 (ChainAt.cons partL587k17h17_87 (ChainAt.cons partL587k17h17_88 (chainL587k17h17_89)))))))))))

private theorem chainL587k17h17_63 : ChainAt false policyL587k17h17 17 17 77422 53549 80323 :=
  ChainAt.cons partL587k17h17_63 (ChainAt.cons partL587k17h17_64 (ChainAt.cons partL587k17h17_65 (chainL587k17h17_66)))

private theorem partL587k17h17_95 : entry false policyL587k17h17 17 17 79121 77419 4 969863 80323 107098 = true := by
  decide +kernel

private theorem partL587k17h17_96 : entry false policyL587k17h17 17 17 77419 76391 4 952781 80323 107098 = true := by
  decide +kernel

private theorem partL587k17h17_97 : entry false policyL587k17h17 17 17 76391 75839 4 942283 80323 107098 = true := by
  decide +kernel

private theorem partL587k17h17_98 : entry false policyL587k17h17 17 17 75839 75506 4 936587 80323 107098 = true := by
  decide +kernel

private theorem partL587k17h17_100 : entry false policyL587k17h17 17 17 75506 74395 4 933131 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_101 : entry false policyL587k17h17 17 17 74395 73503 5 921485 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_102 : entry false policyL587k17h17 17 17 73503 72768 5 912003 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_103 : entry false policyL587k17h17 17 17 72768 72161 5 904097 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_104 : entry false policyL587k17h17 17 17 72161 71676 5 897505 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_105 : entry false policyL587k17h17 17 17 71676 71274 5 892195 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_106 : entry false policyL587k17h17 17 17 71274 70668 4 478917366680 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_107 : entry false policyL587k17h17 17 17 70668 69756 4 481375362406 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_108 : entry false policyL587k17h17 17 17 69756 68385 4 485081355862 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_109 : entry false policyL587k17h17 17 17 68385 66314 4 490663345748 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_110 : entry false policyL587k17h17 17 17 66314 63150 4 499127329802 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_111 : entry false policyL587k17h17 17 17 63150 58284 4 512127303676 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_112 : entry false policyL587k17h17 17 17 58284 50783 4 532295258382 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_113 : entry false policyL587k17h17 17 17 50783 38733 4 563805170398 80323 93710 = true := by
  decide +kernel

private theorem partL587k17h17_114 : entry false policyL587k17h17 17 17 38733 11976 4 615554834036 80323 93710 = true := by
  decide +kernel

private theorem chainL587k17h17_115 : ChainAt false policyL587k17h17 17 17 11976 80323 93710 :=
  ChainAt.close (by decide +kernel : min 93710 (Maple.exteriorCost 11976) < 80323)

private theorem chainL587k17h17_110 : ChainAt false policyL587k17h17 17 17 66314 80323 93710 :=
  ChainAt.cons partL587k17h17_110 (ChainAt.cons partL587k17h17_111 (ChainAt.cons partL587k17h17_112 (ChainAt.cons partL587k17h17_113 (ChainAt.cons partL587k17h17_114 (chainL587k17h17_115)))))

private theorem partL587k17h17_116 : entry false policyL587k17h17 17 17 75506 73731 5 893457 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_117 : entry false policyL587k17h17 17 17 73731 72170 5 872945 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_118 : entry false policyL587k17h17 17 17 72170 70825 5 854383 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_119 : entry false policyL587k17h17 17 17 70825 69726 5 837961 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_120 : entry false policyL587k17h17 17 17 69726 68660 5 824227 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_121 : entry false policyL587k17h17 17 17 68660 67264 4 440055250668 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_122 : entry false policyL587k17h17 17 17 67264 65111 4 445713238034 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_123 : entry false policyL587k17h17 17 17 65111 61762 4 454471217434 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_124 : entry false policyL587k17h17 17 17 61762 56480 4 468173182208 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_125 : entry false policyL587k17h17 17 17 56480 48024 4 489979115796 93710 107098 = true := by
  decide +kernel

private theorem partL587k17h17_126 : entry false policyL587k17h17 17 17 48024 31346 4 525414948358 93710 107098 = true := by
  decide +kernel

private theorem chainL587k17h17_127 : ChainAt false policyL587k17h17 17 17 31346 93710 107098 :=
  ChainAt.close (by decide +kernel : min 107098 (Maple.exteriorCost 31346) < 93710)

private theorem chainL587k17h17_126 : ChainAt false policyL587k17h17 17 17 48024 93710 107098 :=
  ChainAt.cons partL587k17h17_126 (chainL587k17h17_127)

private theorem chainL587k17h17_99 : ChainAt false policyL587k17h17 17 17 75506 80323 107098 :=
  ChainAt.split (mid:=93710) (ChainAt.cons partL587k17h17_100 (ChainAt.cons partL587k17h17_101 (ChainAt.cons partL587k17h17_102 (ChainAt.cons partL587k17h17_103 (ChainAt.cons partL587k17h17_104 (ChainAt.cons partL587k17h17_105 (ChainAt.cons partL587k17h17_106 (ChainAt.cons partL587k17h17_107 (ChainAt.cons partL587k17h17_108 (ChainAt.cons partL587k17h17_109 (chainL587k17h17_110))))))))))) (ChainAt.cons partL587k17h17_116 (ChainAt.cons partL587k17h17_117 (ChainAt.cons partL587k17h17_118 (ChainAt.cons partL587k17h17_119 (ChainAt.cons partL587k17h17_120 (ChainAt.cons partL587k17h17_121 (ChainAt.cons partL587k17h17_122 (ChainAt.cons partL587k17h17_123 (ChainAt.cons partL587k17h17_124 (ChainAt.cons partL587k17h17_125 (chainL587k17h17_126)))))))))))

private theorem chainL587k17h17_96 : ChainAt false policyL587k17h17 17 17 77419 80323 107098 :=
  ChainAt.cons partL587k17h17_96 (ChainAt.cons partL587k17h17_97 (ChainAt.cons partL587k17h17_98 (chainL587k17h17_99)))

private theorem chainL587k17h17_61 : ChainAt false policyL587k17h17 17 17 79121 53549 107098 :=
  ChainAt.split (mid:=80323) (ChainAt.cons partL587k17h17_62 (chainL587k17h17_63)) (ChainAt.cons partL587k17h17_95 (chainL587k17h17_96))

private theorem chainL587k17h17_20 : ChainAt false policyL587k17h17 17 17 83231 0 107098 :=
  ChainAt.split (mid:=53549) (ChainAt.cons partL587k17h17_21 (ChainAt.cons partL587k17h17_22 (ChainAt.cons partL587k17h17_23 (ChainAt.cons partL587k17h17_24 (chainL587k17h17_25))))) (ChainAt.cons partL587k17h17_57 (ChainAt.cons partL587k17h17_58 (ChainAt.cons partL587k17h17_59 (ChainAt.cons partL587k17h17_60 (chainL587k17h17_61)))))

private theorem partL587k17h17_128 : entry false policyL587k17h17 17 17 95628 91427 4 1065731 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_129 : entry false policyL587k17h17 17 17 91427 88186 4 1025129 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_130 : entry false policyL587k17h17 17 17 88186 85925 4 992351 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_131 : entry false policyL587k17h17 17 17 85925 84079 4 968639 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_132 : entry false policyL587k17h17 17 17 84079 82738 4 948707 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_133 : entry false policyL587k17h17 17 17 82738 81746 4 933881 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_134 : entry false policyL587k17h17 17 17 81746 81046 4 922713 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_135 : entry false policyL587k17h17 17 17 81046 80524 4 914725 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_136 : entry false policyL587k17h17 17 17 80524 80160 4 908707 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_137 : entry false policyL587k17h17 17 17 80160 79848 4 904481 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_138 : entry false policyL587k17h17 17 17 79848 79619 4 900837 107098 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_140 : entry false policyL587k17h17 17 17 79619 77634 4 898149 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_141 : entry false policyL587k17h17 17 17 77634 76371 4 874397 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_142 : entry false policyL587k17h17 17 17 76371 75185 5 858825 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_143 : entry false policyL587k17h17 17 17 75185 74163 5 843851 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_144 : entry false policyL587k17h17 17 17 74163 73188 5 830655 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_145 : entry false policyL587k17h17 17 17 73188 72301 5 817795 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_146 : entry false policyL587k17h17 17 17 72301 71478 5 805851 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_147 : entry false policyL587k17h17 17 17 71478 70771 5 794547 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_148 : entry false policyL587k17h17 17 17 70771 70084 5 784657 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_149 : entry false policyL587k17h17 17 17 70084 69128 5 774879 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_150 : entry false policyL587k17h17 17 17 69128 68280 5 760979 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_151 : entry false policyL587k17h17 17 17 68280 67313 5 748345 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_152 : entry false policyL587k17h17 17 17 67313 66385 5 733561 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_153 : entry false policyL587k17h17 17 17 66385 65433 5 718963 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_154 : entry false policyL587k17h17 17 17 65433 64411 5 703531 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_155 : entry false policyL587k17h17 17 17 64411 63212 5 686399 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_156 : entry false policyL587k17h17 17 17 63212 61565 5 665467 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_157 : entry false policyL587k17h17 17 17 61565 58663 4 635002 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_158 : entry false policyL587k17h17 17 17 58663 52514 4 431459006522 107098 140777 = true := by
  decide +kernel

private theorem partL587k17h17_159 : entry false policyL587k17h17 17 17 52514 36981 4 456854845792 107098 140777 = true := by
  decide +kernel

private theorem chainL587k17h17_160 : ChainAt false policyL587k17h17 17 17 36981 107098 140777 :=
  ChainAt.close (by decide +kernel : min 140777 (Maple.exteriorCost 36981) < 107098)

private theorem chainL587k17h17_155 : ChainAt false policyL587k17h17 17 17 64411 107098 140777 :=
  ChainAt.cons partL587k17h17_155 (ChainAt.cons partL587k17h17_156 (ChainAt.cons partL587k17h17_157 (ChainAt.cons partL587k17h17_158 (ChainAt.cons partL587k17h17_159 (chainL587k17h17_160)))))

private theorem chainL587k17h17_141 : ChainAt false policyL587k17h17 17 17 77634 107098 140777 :=
  ChainAt.cons partL587k17h17_141 (ChainAt.cons partL587k17h17_142 (ChainAt.cons partL587k17h17_143 (ChainAt.cons partL587k17h17_144 (ChainAt.cons partL587k17h17_145 (ChainAt.cons partL587k17h17_146 (ChainAt.cons partL587k17h17_147 (ChainAt.cons partL587k17h17_148 (ChainAt.cons partL587k17h17_149 (ChainAt.cons partL587k17h17_150 (ChainAt.cons partL587k17h17_151 (ChainAt.cons partL587k17h17_152 (ChainAt.cons partL587k17h17_153 (ChainAt.cons partL587k17h17_154 (chainL587k17h17_155))))))))))))))

private theorem partL587k17h17_161 : entry false policyL587k17h17 17 17 79619 74403 5 761469 140777 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_162 : entry false policyL587k17h17 17 17 74403 67173 5 663887 140777 1000000 = true := by
  decide +kernel

private theorem partL587k17h17_163 : entry false policyL587k17h17 17 17 67173 54135 5 451873 140777 1000000 = true := by
  decide +kernel

private theorem chainL587k17h17_164 : ChainAt false policyL587k17h17 17 17 54135 140777 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 54135) < 140777)

private theorem chainL587k17h17_162 : ChainAt false policyL587k17h17 17 17 74403 140777 1000000 :=
  ChainAt.cons partL587k17h17_162 (ChainAt.cons partL587k17h17_163 (chainL587k17h17_164))

private theorem chainL587k17h17_139 : ChainAt false policyL587k17h17 17 17 79619 107098 1000000 :=
  ChainAt.split (mid:=140777) (ChainAt.cons partL587k17h17_140 (chainL587k17h17_141)) (ChainAt.cons partL587k17h17_161 (chainL587k17h17_162))

private theorem chainL587k17h17_13 : ChainAt false policyL587k17h17 17 17 95628 0 1000000 :=
  ChainAt.split (mid:=107098) (ChainAt.cons partL587k17h17_14 (ChainAt.cons partL587k17h17_15 (ChainAt.cons partL587k17h17_16 (ChainAt.cons partL587k17h17_17 (ChainAt.cons partL587k17h17_18 (ChainAt.cons partL587k17h17_19 (chainL587k17h17_20))))))) (ChainAt.cons partL587k17h17_128 (ChainAt.cons partL587k17h17_129 (ChainAt.cons partL587k17h17_130 (ChainAt.cons partL587k17h17_131 (ChainAt.cons partL587k17h17_132 (ChainAt.cons partL587k17h17_133 (ChainAt.cons partL587k17h17_134 (ChainAt.cons partL587k17h17_135 (ChainAt.cons partL587k17h17_136 (ChainAt.cons partL587k17h17_137 (ChainAt.cons partL587k17h17_138 (chainL587k17h17_139))))))))))))

private theorem coverL587k17h17 : Covers false policyL587k17h17 17 17 :=
  ChainAt.cons partL587k17h17_0 (ChainAt.cons partL587k17h17_1 (ChainAt.cons partL587k17h17_2 (ChainAt.cons partL587k17h17_3 (ChainAt.cons partL587k17h17_4 (ChainAt.cons partL587k17h17_5 (ChainAt.cons partL587k17h17_6 (ChainAt.cons partL587k17h17_7 (ChainAt.cons partL587k17h17_8 (ChainAt.cons partL587k17h17_9 (ChainAt.cons partL587k17h17_10 (ChainAt.cons partL587k17h17_11 (ChainAt.cons partL587k17h17_12 (chainL587k17h17_13)))))))))))))

theorem rangeL587k17h17 : Section 587 589 17 17 :=
  section_of (p:=9908) (u:=102302) (P:=39859) coverL587k17h17 tollL587k17h17 gainL587k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
