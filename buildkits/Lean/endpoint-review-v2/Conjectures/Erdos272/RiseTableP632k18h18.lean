module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 632 to 646, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP632k18h18 : Mid.Policy := ⟨632, 646, 8, 5, 10010, 98700, false⟩

private theorem gainP632k18h18 : WorstPoint.Gram.checkGain false 18 38018 632 15 = true := by
  decide +kernel

private theorem tollP632k18h18 : WorstPoint.hitToll policyP632k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP632k18h18_0 : entry false policyP632k18h18 18 18 254000 158867 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_1 : entry false policyP632k18h18 18 18 158867 135480 4 1597527 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_2 : entry false policyP632k18h18 18 18 135480 123941 4 1475507 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_3 : entry false policyP632k18h18 18 18 123941 113118 4 1411413 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_4 : entry false policyP632k18h18 18 18 113118 104539 4 1348523 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_5 : entry false policyP632k18h18 18 18 104539 99077 4 1296501 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_6 : entry false policyP632k18h18 18 18 99077 95757 4 1262261 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_7 : entry false policyP632k18h18 18 18 95757 93529 4 1240987 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_8 : entry false policyP632k18h18 18 18 93529 92208 4 1226503 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_9 : entry false policyP632k18h18 18 18 92208 91483 4 1217833 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_10 : entry false policyP632k18h18 18 18 91483 91055 4 1213049 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_11 : entry false policyP632k18h18 18 18 91055 90807 4 1210215 0 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_13 : entry false policyP632k18h18 18 18 90807 85149 5 1208569 0 101010 = true := by
  decide +kernel

private theorem partP632k18h18_14 : entry false policyP632k18h18 18 18 85149 81654 5 1170415 0 101010 = true := by
  decide +kernel

private theorem partP632k18h18_15 : entry false policyP632k18h18 18 18 81654 79369 5 1146209 0 101010 = true := by
  decide +kernel

private theorem partP632k18h18_16 : entry false policyP632k18h18 18 18 79369 78070 5 1130103 0 101010 = true := by
  decide +kernel

private theorem partP632k18h18_17 : entry false policyP632k18h18 18 18 78070 77209 5 1120843 0 101010 = true := by
  decide +kernel

private theorem partP632k18h18_18 : entry false policyP632k18h18 18 18 77209 76463 5 1114663 0 101010 = true := by
  decide +kernel

private theorem partP632k18h18_19 : entry false policyP632k18h18 18 18 76463 75963 5 1109279 0 101010 = true := by
  decide +kernel

private theorem partP632k18h18_20 : entry false policyP632k18h18 18 18 75963 75661 5 1105657 0 101010 = true := by
  decide +kernel

private theorem partP632k18h18_22 : entry false policyP632k18h18 18 18 75661 72498 5 1103463 0 50505 = true := by
  decide +kernel

private theorem partP632k18h18_23 : entry false policyP632k18h18 18 18 72498 70586 5 1080221 0 50505 = true := by
  decide +kernel

private theorem partP632k18h18_24 : entry false policyP632k18h18 18 18 70586 69282 5 1065923 0 50505 = true := by
  decide +kernel

private theorem partP632k18h18_25 : entry false policyP632k18h18 18 18 69282 68458 5 1056061 0 50505 = true := by
  decide +kernel

private theorem partP632k18h18_26 : entry false policyP632k18h18 18 18 68458 67937 5 1049781 0 50505 = true := by
  decide +kernel

private theorem partP632k18h18_27 : entry false policyP632k18h18 18 18 67937 67615 5 1045791 0 50505 = true := by
  decide +kernel

private theorem partP632k18h18_29 : entry false policyP632k18h18 18 18 67615 65757 5 1043317 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_30 : entry false policyP632k18h18 18 18 65757 64641 5 1028927 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_31 : entry false policyP632k18h18 18 18 64641 63905 5 1020185 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_32 : entry false policyP632k18h18 18 18 63905 63480 5 1014379 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_33 : entry false policyP632k18h18 18 18 63480 63139 4 1011010 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_34 : entry false policyP632k18h18 18 18 63139 62537 4 1008300 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_35 : entry false policyP632k18h18 18 18 62537 61526 4 1003496 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_36 : entry false policyP632k18h18 18 18 61526 59819 4 995378 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_37 : entry false policyP632k18h18 18 18 59819 57000 4 981518 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_38 : entry false policyP632k18h18 18 18 57000 52222 4 958188 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_39 : entry false policyP632k18h18 18 18 52222 44124 4 917286 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_40 : entry false policyP632k18h18 18 18 44124 30014 4 843430 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_41 : entry false policyP632k18h18 18 18 30014 4724 4 696182 0 25252 = true := by
  decide +kernel

private theorem partP632k18h18_42 : entry false policyP632k18h18 18 18 4724 0 2 278126 0 25252 = true := by
  decide +kernel

private theorem chainP632k18h18_41 : ChainAt false policyP632k18h18 18 18 30014 0 25252 :=
  ChainAt.cons partP632k18h18_41 (ChainAt.endAt partP632k18h18_42)

private theorem partP632k18h18_43 : entry false policyP632k18h18 18 18 67615 65876 5 993053 25252 50505 = true := by
  decide +kernel

private theorem partP632k18h18_44 : entry false policyP632k18h18 18 18 65876 64757 5 978125 25252 50505 = true := by
  decide +kernel

private theorem partP632k18h18_45 : entry false policyP632k18h18 18 18 64757 64018 5 968389 25252 50505 = true := by
  decide +kernel

private theorem partP632k18h18_46 : entry false policyP632k18h18 18 18 64018 63531 5 961903 25252 50505 = true := by
  decide +kernel

private theorem partP632k18h18_47 : entry false policyP632k18h18 18 18 63531 63235 5 957603 25252 50505 = true := by
  decide +kernel

private theorem partP632k18h18_49 : entry false policyP632k18h18 18 18 63235 62097 5 954979 25252 37878 = true := by
  decide +kernel

private theorem partP632k18h18_50 : entry false policyP632k18h18 18 18 62097 60617 4 944820 25252 37878 = true := by
  decide +kernel

private theorem partP632k18h18_51 : entry false policyP632k18h18 18 18 60617 58125 4 931434 25252 37878 = true := by
  decide +kernel

private theorem partP632k18h18_52 : entry false policyP632k18h18 18 18 58125 53928 4 908418 25252 37878 = true := by
  decide +kernel

private theorem partP632k18h18_53 : entry false policyP632k18h18 18 18 53928 46854 4 868188 25252 37878 = true := by
  decide +kernel

private theorem partP632k18h18_54 : entry false policyP632k18h18 18 18 46854 34605 4 795458 25252 37878 = true := by
  decide +kernel

private theorem partP632k18h18_55 : entry false policyP632k18h18 18 18 34605 12833 4 648864 25252 37878 = true := by
  decide +kernel

private theorem partP632k18h18_56 : entry false policyP632k18h18 18 18 12833 0 2 130272 25252 37878 = true := by
  decide +kernel

private theorem chainP632k18h18_55 : ChainAt false policyP632k18h18 18 18 34605 25252 37878 :=
  ChainAt.cons partP632k18h18_55 (ChainAt.endAt partP632k18h18_56)

private theorem partP632k18h18_57 : entry false policyP632k18h18 18 18 63235 61902 5 924225 37878 50505 = true := by
  decide +kernel

private theorem partP632k18h18_58 : entry false policyP632k18h18 18 18 61902 60569 4 911512 37878 50505 = true := by
  decide +kernel

private theorem partP632k18h18_59 : entry false policyP632k18h18 18 18 60569 58328 4 898602 37878 50505 = true := by
  decide +kernel

private theorem partP632k18h18_60 : entry false policyP632k18h18 18 18 58328 54537 4 876430 37878 50505 = true := by
  decide +kernel

private theorem partP632k18h18_61 : entry false policyP632k18h18 18 18 54537 48127 4 837446 37878 50505 = true := by
  decide +kernel

private theorem partP632k18h18_62 : entry false policyP632k18h18 18 18 48127 37152 4 766522 37878 50505 = true := by
  decide +kernel

private theorem partP632k18h18_63 : entry false policyP632k18h18 18 18 37152 17644 4 624068 37878 50505 = true := by
  decide +kernel

private theorem chainP632k18h18_64 : ChainAt false policyP632k18h18 18 18 17644 37878 50505 :=
  ChainAt.close (by decide +kernel : min 50505 (Maple.exteriorCost 17644) < 37878)

private theorem chainP632k18h18_63 : ChainAt false policyP632k18h18 18 18 37152 37878 50505 :=
  ChainAt.cons partP632k18h18_63 (chainP632k18h18_64)

private theorem chainP632k18h18_48 : ChainAt false policyP632k18h18 18 18 63235 25252 50505 :=
  ChainAt.split (mid:=37878) (ChainAt.cons partP632k18h18_49 (ChainAt.cons partP632k18h18_50 (ChainAt.cons partP632k18h18_51 (ChainAt.cons partP632k18h18_52 (ChainAt.cons partP632k18h18_53 (ChainAt.cons partP632k18h18_54 (chainP632k18h18_55))))))) (ChainAt.cons partP632k18h18_57 (ChainAt.cons partP632k18h18_58 (ChainAt.cons partP632k18h18_59 (ChainAt.cons partP632k18h18_60 (ChainAt.cons partP632k18h18_61 (ChainAt.cons partP632k18h18_62 (chainP632k18h18_63)))))))

private theorem chainP632k18h18_28 : ChainAt false policyP632k18h18 18 18 67615 0 50505 :=
  ChainAt.split (mid:=25252) (ChainAt.cons partP632k18h18_29 (ChainAt.cons partP632k18h18_30 (ChainAt.cons partP632k18h18_31 (ChainAt.cons partP632k18h18_32 (ChainAt.cons partP632k18h18_33 (ChainAt.cons partP632k18h18_34 (ChainAt.cons partP632k18h18_35 (ChainAt.cons partP632k18h18_36 (ChainAt.cons partP632k18h18_37 (ChainAt.cons partP632k18h18_38 (ChainAt.cons partP632k18h18_39 (ChainAt.cons partP632k18h18_40 (chainP632k18h18_41))))))))))))) (ChainAt.cons partP632k18h18_43 (ChainAt.cons partP632k18h18_44 (ChainAt.cons partP632k18h18_45 (ChainAt.cons partP632k18h18_46 (ChainAt.cons partP632k18h18_47 (chainP632k18h18_48))))))

private theorem chainP632k18h18_27 : ChainAt false policyP632k18h18 18 18 67937 0 50505 :=
  ChainAt.cons partP632k18h18_27 (chainP632k18h18_28)

private theorem partP632k18h18_65 : entry false policyP632k18h18 18 18 75661 72759 5 1007949 50505 101010 = true := by
  decide +kernel

private theorem partP632k18h18_66 : entry false policyP632k18h18 18 18 72759 70836 5 981883 50505 101010 = true := by
  decide +kernel

private theorem partP632k18h18_67 : entry false policyP632k18h18 18 18 70836 69599 5 964177 50505 101010 = true := by
  decide +kernel

private theorem partP632k18h18_68 : entry false policyP632k18h18 18 18 69599 68449 5 952591 50505 101010 = true := by
  decide +kernel

private theorem partP632k18h18_69 : entry false policyP632k18h18 18 18 68449 67703 5 941677 50505 101010 = true := by
  decide +kernel

private theorem partP632k18h18_70 : entry false policyP632k18h18 18 18 67703 67221 5 934519 50505 101010 = true := by
  decide +kernel

private theorem partP632k18h18_71 : entry false policyP632k18h18 18 18 67221 66904 5 929863 50505 101010 = true := by
  decide +kernel

private theorem partP632k18h18_73 : entry false policyP632k18h18 18 18 66904 65130 5 926785 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_74 : entry false policyP632k18h18 18 18 65130 63876 5 909347 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_75 : entry false policyP632k18h18 18 18 63876 63018 5 896789 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_76 : entry false policyP632k18h18 18 18 63018 62422 5 888081 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_77 : entry false policyP632k18h18 18 18 62422 62021 5 881975 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_78 : entry false policyP632k18h18 18 18 62021 61720 5 877839 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_79 : entry false policyP632k18h18 18 18 61720 61429 4 874720 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_80 : entry false policyP632k18h18 18 18 61429 60953 4 871692 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_81 : entry false policyP632k18h18 18 18 60953 60182 4 866714 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_82 : entry false policyP632k18h18 18 18 60182 58906 4 858582 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_83 : entry false policyP632k18h18 18 18 58906 56802 4 844926 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_84 : entry false policyP632k18h18 18 18 56802 53247 4 821842 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_85 : entry false policyP632k18h18 18 18 53247 47270 4 781052 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_86 : entry false policyP632k18h18 18 18 47270 37007 4 706276 50505 75757 = true := by
  decide +kernel

private theorem partP632k18h18_87 : entry false policyP632k18h18 18 18 37007 18676 4 549492 50505 75757 = true := by
  decide +kernel

private theorem chainP632k18h18_88 : ChainAt false policyP632k18h18 18 18 18676 50505 75757 :=
  ChainAt.close (by decide +kernel : min 75757 (Maple.exteriorCost 18676) < 50505)

private theorem chainP632k18h18_84 : ChainAt false policyP632k18h18 18 18 56802 50505 75757 :=
  ChainAt.cons partP632k18h18_84 (ChainAt.cons partP632k18h18_85 (ChainAt.cons partP632k18h18_86 (ChainAt.cons partP632k18h18_87 (chainP632k18h18_88))))

private theorem partP632k18h18_89 : entry false policyP632k18h18 18 18 66904 64190 5 852831 75757 101010 = true := by
  decide +kernel

private theorem partP632k18h18_90 : entry false policyP632k18h18 18 18 64190 62118 5 821005 75757 101010 = true := by
  decide +kernel

private theorem partP632k18h18_91 : entry false policyP632k18h18 18 18 62118 60552 5 795643 75757 101010 = true := by
  decide +kernel

private theorem partP632k18h18_92 : entry false policyP632k18h18 18 18 60552 59266 5 775789 75757 101010 = true := by
  decide +kernel

private theorem partP632k18h18_93 : entry false policyP632k18h18 18 18 59266 57397 4 758996 75757 101010 = true := by
  decide +kernel

private theorem partP632k18h18_94 : entry false policyP632k18h18 18 18 57397 54149 4 733724 75757 101010 = true := by
  decide +kernel

private theorem partP632k18h18_95 : entry false policyP632k18h18 18 18 54149 48572 4 686960 75757 101010 = true := by
  decide +kernel

private theorem partP632k18h18_96 : entry false policyP632k18h18 18 18 48572 38797 4 595228 75757 101010 = true := by
  decide +kernel

private theorem partP632k18h18_97 : entry false policyP632k18h18 18 18 38797 17695 5 348758 75757 101010 = true := by
  decide +kernel

private theorem chainP632k18h18_98 : ChainAt false policyP632k18h18 18 18 17695 75757 101010 :=
  ChainAt.close (by decide +kernel : min 101010 (Maple.exteriorCost 17695) < 75757)

private theorem chainP632k18h18_72 : ChainAt false policyP632k18h18 18 18 66904 50505 101010 :=
  ChainAt.split (mid:=75757) (ChainAt.cons partP632k18h18_73 (ChainAt.cons partP632k18h18_74 (ChainAt.cons partP632k18h18_75 (ChainAt.cons partP632k18h18_76 (ChainAt.cons partP632k18h18_77 (ChainAt.cons partP632k18h18_78 (ChainAt.cons partP632k18h18_79 (ChainAt.cons partP632k18h18_80 (ChainAt.cons partP632k18h18_81 (ChainAt.cons partP632k18h18_82 (ChainAt.cons partP632k18h18_83 (chainP632k18h18_84)))))))))))) (ChainAt.cons partP632k18h18_89 (ChainAt.cons partP632k18h18_90 (ChainAt.cons partP632k18h18_91 (ChainAt.cons partP632k18h18_92 (ChainAt.cons partP632k18h18_93 (ChainAt.cons partP632k18h18_94 (ChainAt.cons partP632k18h18_95 (ChainAt.cons partP632k18h18_96 (ChainAt.cons partP632k18h18_97 (chainP632k18h18_98))))))))))

private theorem chainP632k18h18_70 : ChainAt false policyP632k18h18 18 18 67703 50505 101010 :=
  ChainAt.cons partP632k18h18_70 (ChainAt.cons partP632k18h18_71 (chainP632k18h18_72))

private theorem chainP632k18h18_21 : ChainAt false policyP632k18h18 18 18 75661 0 101010 :=
  ChainAt.split (mid:=50505) (ChainAt.cons partP632k18h18_22 (ChainAt.cons partP632k18h18_23 (ChainAt.cons partP632k18h18_24 (ChainAt.cons partP632k18h18_25 (ChainAt.cons partP632k18h18_26 (chainP632k18h18_27)))))) (ChainAt.cons partP632k18h18_65 (ChainAt.cons partP632k18h18_66 (ChainAt.cons partP632k18h18_67 (ChainAt.cons partP632k18h18_68 (ChainAt.cons partP632k18h18_69 (chainP632k18h18_70))))))

private theorem chainP632k18h18_13 : ChainAt false policyP632k18h18 18 18 90807 0 101010 :=
  ChainAt.cons partP632k18h18_13 (ChainAt.cons partP632k18h18_14 (ChainAt.cons partP632k18h18_15 (ChainAt.cons partP632k18h18_16 (ChainAt.cons partP632k18h18_17 (ChainAt.cons partP632k18h18_18 (ChainAt.cons partP632k18h18_19 (ChainAt.cons partP632k18h18_20 (chainP632k18h18_21))))))))

private theorem partP632k18h18_99 : entry false policyP632k18h18 18 18 90807 85412 5 1033259 101010 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_100 : entry false policyP632k18h18 18 18 85412 80784 5 979383 101010 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_101 : entry false policyP632k18h18 18 18 80784 76571 5 929981 101010 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_102 : entry false policyP632k18h18 18 18 76571 72596 5 881881 101010 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_103 : entry false policyP632k18h18 18 18 72596 68945 5 833129 101010 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_104 : entry false policyP632k18h18 18 18 68945 65355 5 784749 101010 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_105 : entry false policyP632k18h18 18 18 65355 61747 5 732869 101010 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_106 : entry false policyP632k18h18 18 18 61747 57951 5 674993 101010 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_107 : entry false policyP632k18h18 18 18 57951 53394 5 605156 101010 1000000 = true := by
  decide +kernel

private theorem partP632k18h18_108 : entry false policyP632k18h18 18 18 53394 43611 5 500240 101010 1000000 = true := by
  decide +kernel

private theorem chainP632k18h18_109 : ChainAt false policyP632k18h18 18 18 43611 101010 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 43611) < 101010)

private theorem chainP632k18h18_99 : ChainAt false policyP632k18h18 18 18 90807 101010 1000000 :=
  ChainAt.cons partP632k18h18_99 (ChainAt.cons partP632k18h18_100 (ChainAt.cons partP632k18h18_101 (ChainAt.cons partP632k18h18_102 (ChainAt.cons partP632k18h18_103 (ChainAt.cons partP632k18h18_104 (ChainAt.cons partP632k18h18_105 (ChainAt.cons partP632k18h18_106 (ChainAt.cons partP632k18h18_107 (ChainAt.cons partP632k18h18_108 (chainP632k18h18_109))))))))))

private theorem chainP632k18h18_12 : ChainAt false policyP632k18h18 18 18 90807 0 1000000 :=
  ChainAt.split (mid:=101010) (chainP632k18h18_13) (chainP632k18h18_99)

private theorem coverP632k18h18 : Covers false policyP632k18h18 18 18 :=
  ChainAt.cons partP632k18h18_0 (ChainAt.cons partP632k18h18_1 (ChainAt.cons partP632k18h18_2 (ChainAt.cons partP632k18h18_3 (ChainAt.cons partP632k18h18_4 (ChainAt.cons partP632k18h18_5 (ChainAt.cons partP632k18h18_6 (ChainAt.cons partP632k18h18_7 (ChainAt.cons partP632k18h18_8 (ChainAt.cons partP632k18h18_9 (ChainAt.cons partP632k18h18_10 (ChainAt.cons partP632k18h18_11 (chainP632k18h18_12))))))))))))

theorem rangeP632k18h18 : Section false 632 646 18 18 :=
  section_of (p:=10010) (u:=98700) (P:=38018) coverP632k18h18 tollP632k18h18 gainP632k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
