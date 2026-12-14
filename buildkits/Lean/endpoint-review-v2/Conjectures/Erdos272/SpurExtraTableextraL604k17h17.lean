module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 604 to 631, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL604k17h17 : Mid.Policy := ⟨604, 631, 29, 17, 10027, 101157, false⟩

private theorem gainextraL604k17h17 : WorstPoint.Gram.checkGain true 16 39707 604 28 = true := by
  decide +kernel

private theorem tollextraL604k17h17 : WorstPoint.crestToll policyextraL604k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL604k17h17_0 : entry false policyextraL604k17h17 17 17 254000 161883 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_1 : entry false policyextraL604k17h17 17 17 161883 141887 4 1613389 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_2 : entry false policyextraL604k17h17 17 17 141887 131167 4 1510717 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_3 : entry false policyextraL604k17h17 17 17 131167 125129 4 1452681 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_4 : entry false policyextraL604k17h17 17 17 125129 121955 4 1418945 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_5 : entry false policyextraL604k17h17 17 17 121955 113164 4 1400885 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_6 : entry false policyextraL604k17h17 17 17 113164 105326 4 1349597 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_7 : entry false policyextraL604k17h17 17 17 105326 99717 4 1302161 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_8 : entry false policyextraL604k17h17 17 17 99717 95786 4 1267121 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_9 : entry false policyextraL604k17h17 17 17 95786 93282 4 1241975 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_10 : entry false policyextraL604k17h17 17 17 93282 91646 4 1225687 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_11 : entry false policyextraL604k17h17 17 17 91646 90531 4 1214925 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_12 : entry false policyextraL604k17h17 17 17 90531 89809 4 1207537 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_13 : entry false policyextraL604k17h17 17 17 89809 89257 4 1202727 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_14 : entry false policyextraL604k17h17 17 17 89257 88868 4 1199039 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_15 : entry false policyextraL604k17h17 17 17 88868 88627 4 1196431 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_17 : entry false policyextraL604k17h17 17 17 88627 83002 4 1194813 0 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_18 : entry false policyextraL604k17h17 17 17 83002 80160 4 1156405 0 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_19 : entry false policyextraL604k17h17 17 17 80160 78744 4 1136503 0 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_20 : entry false policyextraL604k17h17 17 17 78744 77848 5 1126457 0 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_21 : entry false policyextraL604k17h17 17 17 77848 77204 5 1120053 0 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_22 : entry false policyextraL604k17h17 17 17 77204 76833 5 1115427 0 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_23 : entry false policyextraL604k17h17 17 17 76833 76586 5 1112753 0 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_25 : entry false policyextraL604k17h17 17 17 76586 73303 5 1110969 0 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_26 : entry false policyextraL604k17h17 17 17 73303 71183 5 1086983 0 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_27 : entry false policyextraL604k17h17 17 17 71183 69801 5 1071207 0 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_28 : entry false policyextraL604k17h17 17 17 69801 68849 5 1060797 0 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_29 : entry false policyextraL604k17h17 17 17 68849 68203 5 1053565 0 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_30 : entry false policyextraL604k17h17 17 17 68203 67800 5 1048631 0 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_31 : entry false policyextraL604k17h17 17 17 67800 67558 5 1045539 0 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_33 : entry false policyextraL604k17h17 17 17 67558 65550 5 1043679 0 24572 = true := by
  decide +kernel

private theorem partextraL604k17h17_34 : entry false policyextraL604k17h17 17 17 65550 64262 5 1028111 0 24572 = true := by
  decide +kernel

private theorem partextraL604k17h17_35 : entry false policyextraL604k17h17 17 17 64262 62774 4 809871827870 0 24572 = true := by
  decide +kernel

private theorem partextraL604k17h17_36 : entry false policyextraL604k17h17 17 17 62774 60461 4 816293822482 0 24572 = true := by
  decide +kernel

private theorem partextraL604k17h17_37 : entry false policyextraL604k17h17 17 17 60461 57006 4 826321813874 0 24572 = true := by
  decide +kernel

private theorem partextraL604k17h17_38 : entry false policyextraL604k17h17 17 17 57006 51619 4 841401800438 0 24572 = true := by
  decide +kernel

private theorem partextraL604k17h17_39 : entry false policyextraL604k17h17 17 17 51619 43203 4 865167777960 0 24572 = true := by
  decide +kernel

private theorem partextraL604k17h17_40 : entry false policyextraL604k17h17 17 17 43203 30037 4 902935738348 0 24572 = true := by
  decide +kernel

private theorem partextraL604k17h17_41 : entry false policyextraL604k17h17 17 17 30037 8500 4 697248 0 24572 = true := by
  decide +kernel

private theorem partextraL604k17h17_42 : entry false policyextraL604k17h17 17 17 8500 0 2 372782 0 24572 = true := by
  decide +kernel

private theorem chainextraL604k17h17_41 : ChainAt false policyextraL604k17h17 17 17 30037 0 24572 :=
  ChainAt.cons partextraL604k17h17_41 (ChainAt.endAt partextraL604k17h17_42)

private theorem partextraL604k17h17_43 : entry false policyextraL604k17h17 17 17 67558 65908 5 994829 24572 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_44 : entry false policyextraL604k17h17 17 17 65908 64781 5 980705 24572 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_45 : entry false policyextraL604k17h17 17 17 64781 63984 5 970935 24572 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_46 : entry false policyextraL604k17h17 17 17 63984 63404 5 963961 24572 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_47 : entry false policyextraL604k17h17 17 17 63404 63041 5 958851 24572 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_49 : entry false policyextraL604k17h17 17 17 63041 59775 4 720711676348 24572 36858 = true := by
  decide +kernel

private theorem partextraL604k17h17_50 : entry false policyextraL604k17h17 17 17 59775 54737 4 734657660864 24572 36858 = true := by
  decide +kernel

private theorem partextraL604k17h17_51 : entry false policyextraL604k17h17 17 17 54737 46876 4 756377635130 24572 36858 = true := by
  decide +kernel

private theorem partextraL604k17h17_52 : entry false policyextraL604k17h17 17 17 46876 34392 4 790787589488 24572 36858 = true := by
  decide +kernel

private theorem partextraL604k17h17_53 : entry false policyextraL604k17h17 17 17 34392 14107 4 846821496716 24572 36858 = true := by
  decide +kernel

private theorem partextraL604k17h17_54 : entry false policyextraL604k17h17 17 17 14107 0 2 230772 24572 36858 = true := by
  decide +kernel

private theorem chainextraL604k17h17_51 : ChainAt false policyextraL604k17h17 17 17 54737 24572 36858 :=
  ChainAt.cons partextraL604k17h17_51 (ChainAt.cons partextraL604k17h17_52 (ChainAt.cons partextraL604k17h17_53 (ChainAt.endAt partextraL604k17h17_54)))

private theorem partextraL604k17h17_55 : entry false policyextraL604k17h17 17 17 63041 60849 4 673929599716 36858 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_56 : entry false policyextraL604k17h17 17 17 60849 57513 4 683207588060 36858 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_57 : entry false policyextraL604k17h17 17 17 57513 52312 4 697417569348 36858 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_58 : entry false policyextraL604k17h17 17 17 52312 44161 4 719791537482 36858 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_59 : entry false policyextraL604k17h17 17 17 44161 31218 4 755407478992 36858 49144 = true := by
  decide +kernel

private theorem partextraL604k17h17_60 : entry false policyextraL604k17h17 17 17 31218 9849 4 813449349486 36858 49144 = true := by
  decide +kernel

private theorem chainextraL604k17h17_61 : ChainAt false policyextraL604k17h17 17 17 9849 36858 49144 :=
  ChainAt.close (by decide +kernel : min 49144 (Maple.exteriorCost 9849) < 36858)

private theorem chainextraL604k17h17_57 : ChainAt false policyextraL604k17h17 17 17 57513 36858 49144 :=
  ChainAt.cons partextraL604k17h17_57 (ChainAt.cons partextraL604k17h17_58 (ChainAt.cons partextraL604k17h17_59 (ChainAt.cons partextraL604k17h17_60 (chainextraL604k17h17_61))))

private theorem chainextraL604k17h17_48 : ChainAt false policyextraL604k17h17 17 17 63041 24572 49144 :=
  ChainAt.split (mid:=36858) (ChainAt.cons partextraL604k17h17_49 (ChainAt.cons partextraL604k17h17_50 (chainextraL604k17h17_51))) (ChainAt.cons partextraL604k17h17_55 (ChainAt.cons partextraL604k17h17_56 (chainextraL604k17h17_57)))

private theorem chainextraL604k17h17_32 : ChainAt false policyextraL604k17h17 17 17 67558 0 49144 :=
  ChainAt.split (mid:=24572) (ChainAt.cons partextraL604k17h17_33 (ChainAt.cons partextraL604k17h17_34 (ChainAt.cons partextraL604k17h17_35 (ChainAt.cons partextraL604k17h17_36 (ChainAt.cons partextraL604k17h17_37 (ChainAt.cons partextraL604k17h17_38 (ChainAt.cons partextraL604k17h17_39 (ChainAt.cons partextraL604k17h17_40 (chainextraL604k17h17_41))))))))) (ChainAt.cons partextraL604k17h17_43 (ChainAt.cons partextraL604k17h17_44 (ChainAt.cons partextraL604k17h17_45 (ChainAt.cons partextraL604k17h17_46 (ChainAt.cons partextraL604k17h17_47 (chainextraL604k17h17_48))))))

private theorem chainextraL604k17h17_27 : ChainAt false policyextraL604k17h17 17 17 71183 0 49144 :=
  ChainAt.cons partextraL604k17h17_27 (ChainAt.cons partextraL604k17h17_28 (ChainAt.cons partextraL604k17h17_29 (ChainAt.cons partextraL604k17h17_30 (ChainAt.cons partextraL604k17h17_31 (chainextraL604k17h17_32)))))

private theorem partextraL604k17h17_62 : entry false policyextraL604k17h17 17 17 76586 73920 5 1019833 49144 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_63 : entry false policyextraL604k17h17 17 17 73920 72031 5 996285 49144 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_64 : entry false policyextraL604k17h17 17 17 72031 70737 5 979219 49144 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_65 : entry false policyextraL604k17h17 17 17 70737 69838 5 967333 49144 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_66 : entry false policyextraL604k17h17 17 17 69838 69117 5 958979 49144 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_67 : entry false policyextraL604k17h17 17 17 69117 68593 5 952219 49144 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_68 : entry false policyextraL604k17h17 17 17 68593 68255 5 947273 49144 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_70 : entry false policyextraL604k17h17 17 17 68255 66356 5 944067 49144 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_71 : entry false policyextraL604k17h17 17 17 66356 65018 5 925821 49144 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_72 : entry false policyextraL604k17h17 17 17 65018 64013 5 912719 49144 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_73 : entry false policyextraL604k17h17 17 17 64013 63262 5 902737 49144 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_74 : entry false policyextraL604k17h17 17 17 63262 62754 5 895197 49144 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_75 : entry false policyextraL604k17h17 17 17 62754 62351 5 890055 49144 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_76 : entry false policyextraL604k17h17 17 17 62351 62093 5 885951 49144 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_78 : entry false policyextraL604k17h17 17 17 62093 60402 4 631401514712 49144 61430 = true := by
  decide +kernel

private theorem partextraL604k17h17_79 : entry false policyextraL604k17h17 17 17 60402 57858 4 638519504312 49144 61430 = true := by
  decide +kernel

private theorem partextraL604k17h17_80 : entry false policyextraL604k17h17 17 17 57858 53870 4 649277487932 49144 61430 = true := by
  decide +kernel

private theorem partextraL604k17h17_81 : entry false policyextraL604k17h17 17 17 53870 47667 4 666267460240 49144 61430 = true := by
  decide +kernel

private theorem partextraL604k17h17_82 : entry false policyextraL604k17h17 17 17 47667 37855 4 693005411070 49144 61430 = true := by
  decide +kernel

private theorem partextraL604k17h17_83 : entry false policyextraL604k17h17 17 17 37855 21848 4 736109309766 49144 61430 = true := by
  decide +kernel

private theorem chainextraL604k17h17_84 : ChainAt false policyextraL604k17h17 17 17 21848 49144 61430 :=
  ChainAt.close (by decide +kernel : min 61430 (Maple.exteriorCost 21848) < 49144)

private theorem chainextraL604k17h17_78 : ChainAt false policyextraL604k17h17 17 17 62093 49144 61430 :=
  ChainAt.cons partextraL604k17h17_78 (ChainAt.cons partextraL604k17h17_79 (ChainAt.cons partextraL604k17h17_80 (ChainAt.cons partextraL604k17h17_81 (ChainAt.cons partextraL604k17h17_82 (ChainAt.cons partextraL604k17h17_83 (chainextraL604k17h17_84))))))

private theorem partextraL604k17h17_85 : entry false policyextraL604k17h17 17 17 62093 60518 5 845989 61430 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_86 : entry false policyextraL604k17h17 17 17 60518 58971 4 591723419970 61430 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_87 : entry false policyextraL604k17h17 17 17 58971 56505 4 598209408582 61430 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_88 : entry false policyextraL604k17h17 17 17 56505 52721 4 608595389470 61430 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_89 : entry false policyextraL604k17h17 17 17 52721 46758 4 624645357468 61430 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_90 : entry false policyextraL604k17h17 17 17 46758 37230 4 650217298404 61430 73716 = true := by
  decide +kernel

private theorem partextraL604k17h17_91 : entry false policyextraL604k17h17 17 17 37230 20777 4 472310 61430 73716 = true := by
  decide +kernel

private theorem chainextraL604k17h17_92 : ChainAt false policyextraL604k17h17 17 17 20777 61430 73716 :=
  ChainAt.close (by decide +kernel : min 73716 (Maple.exteriorCost 20777) < 61430)

private theorem chainextraL604k17h17_85 : ChainAt false policyextraL604k17h17 17 17 62093 61430 73716 :=
  ChainAt.cons partextraL604k17h17_85 (ChainAt.cons partextraL604k17h17_86 (ChainAt.cons partextraL604k17h17_87 (ChainAt.cons partextraL604k17h17_88 (ChainAt.cons partextraL604k17h17_89 (ChainAt.cons partextraL604k17h17_90 (ChainAt.cons partextraL604k17h17_91 (chainextraL604k17h17_92)))))))

private theorem chainextraL604k17h17_77 : ChainAt false policyextraL604k17h17 17 17 62093 49144 73716 :=
  ChainAt.split (mid:=61430) (chainextraL604k17h17_78) (chainextraL604k17h17_85)

private theorem partextraL604k17h17_93 : entry false policyextraL604k17h17 17 17 68255 65857 5 875373 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_94 : entry false policyextraL604k17h17 17 17 65857 64006 5 848371 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_95 : entry false policyextraL604k17h17 17 17 64006 62534 5 826789 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_96 : entry false policyextraL604k17h17 17 17 62534 61407 5 809121 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_97 : entry false policyextraL604k17h17 17 17 61407 60513 5 795267 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_98 : entry false policyextraL604k17h17 17 17 60513 59853 5 784061 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_99 : entry false policyextraL604k17h17 17 17 59853 59327 5 775659 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_100 : entry false policyextraL604k17h17 17 17 59327 58753 5 768881 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_101 : entry false policyextraL604k17h17 17 17 58753 58322 5 761399 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_102 : entry false policyextraL604k17h17 17 17 58322 57945 5 755719 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_103 : entry false policyextraL604k17h17 17 17 57945 57591 5 750707 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_104 : entry false policyextraL604k17h17 17 17 57591 57300 5 745963 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_105 : entry false policyextraL604k17h17 17 17 57300 57074 5 742033 73716 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_107 : entry false policyextraL604k17h17 17 17 57074 54375 4 560057299020 73716 86002 = true := by
  decide +kernel

private theorem partextraL604k17h17_108 : entry false policyextraL604k17h17 17 17 54375 50133 4 571397272382 73716 86002 = true := by
  decide +kernel

private theorem partextraL604k17h17_109 : entry false policyextraL604k17h17 17 17 50133 43278 4 589355224664 73716 86002 = true := by
  decide +kernel

private theorem partextraL604k17h17_110 : entry false policyextraL604k17h17 17 17 43278 31757 4 618743122958 73716 86002 = true := by
  decide +kernel

private theorem chainextraL604k17h17_111 : ChainAt false policyextraL604k17h17 17 17 31757 73716 86002 :=
  ChainAt.close (by decide +kernel : min 86002 (Maple.exteriorCost 31757) < 73716)

private theorem partextraL604k17h17_112 : entry false policyextraL604k17h17 17 17 57074 54906 5 680737 86002 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_113 : entry false policyextraL604k17h17 17 17 54906 51445 4 523227168342 86002 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_114 : entry false policyextraL604k17h17 17 17 51445 45629 4 537747119570 86002 98288 = true := by
  decide +kernel

private theorem partextraL604k17h17_115 : entry false policyextraL604k17h17 17 17 45629 34693 4 562401006050 86002 98288 = true := by
  decide +kernel

private theorem chainextraL604k17h17_116 : ChainAt false policyextraL604k17h17 17 17 34693 86002 98288 :=
  ChainAt.close (by decide +kernel : min 98288 (Maple.exteriorCost 34693) < 86002)

private theorem chainextraL604k17h17_106 : ChainAt false policyextraL604k17h17 17 17 57074 73716 98288 :=
  ChainAt.split (mid:=86002) (ChainAt.cons partextraL604k17h17_107 (ChainAt.cons partextraL604k17h17_108 (ChainAt.cons partextraL604k17h17_109 (ChainAt.cons partextraL604k17h17_110 (chainextraL604k17h17_111))))) (ChainAt.cons partextraL604k17h17_112 (ChainAt.cons partextraL604k17h17_113 (ChainAt.cons partextraL604k17h17_114 (ChainAt.cons partextraL604k17h17_115 (chainextraL604k17h17_116)))))

private theorem chainextraL604k17h17_101 : ChainAt false policyextraL604k17h17 17 17 58753 73716 98288 :=
  ChainAt.cons partextraL604k17h17_101 (ChainAt.cons partextraL604k17h17_102 (ChainAt.cons partextraL604k17h17_103 (ChainAt.cons partextraL604k17h17_104 (ChainAt.cons partextraL604k17h17_105 (chainextraL604k17h17_106)))))

private theorem chainextraL604k17h17_69 : ChainAt false policyextraL604k17h17 17 17 68255 49144 98288 :=
  ChainAt.split (mid:=73716) (ChainAt.cons partextraL604k17h17_70 (ChainAt.cons partextraL604k17h17_71 (ChainAt.cons partextraL604k17h17_72 (ChainAt.cons partextraL604k17h17_73 (ChainAt.cons partextraL604k17h17_74 (ChainAt.cons partextraL604k17h17_75 (ChainAt.cons partextraL604k17h17_76 (chainextraL604k17h17_77)))))))) (ChainAt.cons partextraL604k17h17_93 (ChainAt.cons partextraL604k17h17_94 (ChainAt.cons partextraL604k17h17_95 (ChainAt.cons partextraL604k17h17_96 (ChainAt.cons partextraL604k17h17_97 (ChainAt.cons partextraL604k17h17_98 (ChainAt.cons partextraL604k17h17_99 (ChainAt.cons partextraL604k17h17_100 (chainextraL604k17h17_101)))))))))

private theorem chainextraL604k17h17_64 : ChainAt false policyextraL604k17h17 17 17 72031 49144 98288 :=
  ChainAt.cons partextraL604k17h17_64 (ChainAt.cons partextraL604k17h17_65 (ChainAt.cons partextraL604k17h17_66 (ChainAt.cons partextraL604k17h17_67 (ChainAt.cons partextraL604k17h17_68 (chainextraL604k17h17_69)))))

private theorem chainextraL604k17h17_24 : ChainAt false policyextraL604k17h17 17 17 76586 0 98288 :=
  ChainAt.split (mid:=49144) (ChainAt.cons partextraL604k17h17_25 (ChainAt.cons partextraL604k17h17_26 (chainextraL604k17h17_27))) (ChainAt.cons partextraL604k17h17_62 (ChainAt.cons partextraL604k17h17_63 (chainextraL604k17h17_64)))

private theorem partextraL604k17h17_117 : entry false policyextraL604k17h17 17 17 88627 84775 4 1019339 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_118 : entry false policyextraL604k17h17 17 17 84775 81836 5 980795 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_119 : entry false policyextraL604k17h17 17 17 81836 79210 5 950053 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_120 : entry false policyextraL604k17h17 17 17 79210 76701 5 921479 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_121 : entry false policyextraL604k17h17 17 17 76701 74375 5 893077 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_122 : entry false policyextraL604k17h17 17 17 74375 72174 5 865663 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_123 : entry false policyextraL604k17h17 17 17 72174 70055 5 838639 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_124 : entry false policyextraL604k17h17 17 17 70055 67932 5 811493 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_125 : entry false policyextraL604k17h17 17 17 67932 65859 5 783029 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_126 : entry false policyextraL604k17h17 17 17 65859 63721 5 753825 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_127 : entry false policyextraL604k17h17 17 17 63721 61494 5 721993 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_128 : entry false policyextraL604k17h17 17 17 61494 59105 5 686625 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_129 : entry false policyextraL604k17h17 17 17 59105 56381 5 645571 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_130 : entry false policyextraL604k17h17 17 17 56381 53214 5 593559 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_131 : entry false policyextraL604k17h17 17 17 53214 49097 5 522699 98288 1000000 = true := by
  decide +kernel

private theorem partextraL604k17h17_132 : entry false policyextraL604k17h17 17 17 49097 38520 4 501826897056 98288 1000000 = true := by
  decide +kernel

private theorem chainextraL604k17h17_133 : ChainAt false policyextraL604k17h17 17 17 38520 98288 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 38520) < 98288)

private theorem chainextraL604k17h17_127 : ChainAt false policyextraL604k17h17 17 17 63721 98288 1000000 :=
  ChainAt.cons partextraL604k17h17_127 (ChainAt.cons partextraL604k17h17_128 (ChainAt.cons partextraL604k17h17_129 (ChainAt.cons partextraL604k17h17_130 (ChainAt.cons partextraL604k17h17_131 (ChainAt.cons partextraL604k17h17_132 (chainextraL604k17h17_133))))))

private theorem chainextraL604k17h17_16 : ChainAt false policyextraL604k17h17 17 17 88627 0 1000000 :=
  ChainAt.split (mid:=98288) (ChainAt.cons partextraL604k17h17_17 (ChainAt.cons partextraL604k17h17_18 (ChainAt.cons partextraL604k17h17_19 (ChainAt.cons partextraL604k17h17_20 (ChainAt.cons partextraL604k17h17_21 (ChainAt.cons partextraL604k17h17_22 (ChainAt.cons partextraL604k17h17_23 (chainextraL604k17h17_24)))))))) (ChainAt.cons partextraL604k17h17_117 (ChainAt.cons partextraL604k17h17_118 (ChainAt.cons partextraL604k17h17_119 (ChainAt.cons partextraL604k17h17_120 (ChainAt.cons partextraL604k17h17_121 (ChainAt.cons partextraL604k17h17_122 (ChainAt.cons partextraL604k17h17_123 (ChainAt.cons partextraL604k17h17_124 (ChainAt.cons partextraL604k17h17_125 (ChainAt.cons partextraL604k17h17_126 (chainextraL604k17h17_127)))))))))))

private theorem chainextraL604k17h17_13 : ChainAt false policyextraL604k17h17 17 17 89809 0 1000000 :=
  ChainAt.cons partextraL604k17h17_13 (ChainAt.cons partextraL604k17h17_14 (ChainAt.cons partextraL604k17h17_15 (chainextraL604k17h17_16)))

private theorem coverextraL604k17h17 : Covers false policyextraL604k17h17 17 17 :=
  ChainAt.cons partextraL604k17h17_0 (ChainAt.cons partextraL604k17h17_1 (ChainAt.cons partextraL604k17h17_2 (ChainAt.cons partextraL604k17h17_3 (ChainAt.cons partextraL604k17h17_4 (ChainAt.cons partextraL604k17h17_5 (ChainAt.cons partextraL604k17h17_6 (ChainAt.cons partextraL604k17h17_7 (ChainAt.cons partextraL604k17h17_8 (ChainAt.cons partextraL604k17h17_9 (ChainAt.cons partextraL604k17h17_10 (ChainAt.cons partextraL604k17h17_11 (ChainAt.cons partextraL604k17h17_12 (chainextraL604k17h17_13)))))))))))))

theorem rangeextraL604k17h17 : Section 604 631 17 17 :=
  section_of (k:=17) (H:=17) (N:=604) (M:=631) (p:=10027) (u:=101157) (P:=39707) coverextraL604k17h17 tollextraL604k17h17 gainextraL604k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
