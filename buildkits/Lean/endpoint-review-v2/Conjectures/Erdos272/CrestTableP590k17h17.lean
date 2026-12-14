module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 590 to 596, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP590k17h17 : Mid.Policy := ⟨590, 596, 8, 5, 9908, 98798, false⟩

private theorem gainP590k17h17 : WorstPoint.Gram.checkGain false 17 35711 590 7 = true := by
  decide +kernel

private theorem tollP590k17h17 : WorstPoint.crestToll policyP590k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP590k17h17_0 : entry false policyP590k17h17 17 17 254000 160974 4 999 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_1 : entry false policyP590k17h17 17 17 160974 136345 4 1608375 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_2 : entry false policyP590k17h17 17 17 136345 123130 4 1480509 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_3 : entry false policyP590k17h17 17 17 123130 111272 4 1407107 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_4 : entry false policyP590k17h17 17 17 111272 101801 4 1337811 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_5 : entry false policyP590k17h17 17 17 101801 95425 4 1279763 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_6 : entry false policyP590k17h17 17 17 95425 91314 4 1239149 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_7 : entry false policyP590k17h17 17 17 91314 88627 4 1212241 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_8 : entry false policyP590k17h17 17 17 88627 86838 4 1194323 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_9 : entry false policyP590k17h17 17 17 86838 85800 4 1182243 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_10 : entry false policyP590k17h17 17 17 85800 85121 4 1175177 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_11 : entry false policyP590k17h17 17 17 85121 84384 4 1170533 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_12 : entry false policyP590k17h17 17 17 84384 83944 4 1165469 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_13 : entry false policyP590k17h17 17 17 83944 83657 4 1162435 0 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_15 : entry false policyP590k17h17 17 17 83657 78526 4 1160453 0 92149 = true := by
  decide +kernel

private theorem partP590k17h17_16 : entry false policyP590k17h17 17 17 78526 76036 4 1124411 0 92149 = true := by
  decide +kernel

private theorem partP590k17h17_17 : entry false policyP590k17h17 17 17 76036 74769 4 1106497 0 92149 = true := by
  decide +kernel

private theorem partP590k17h17_18 : entry false policyP590k17h17 17 17 74769 74110 4 1097269 0 92149 = true := by
  decide +kernel

private theorem partP590k17h17_19 : entry false policyP590k17h17 17 17 74110 73751 4 1092439 0 92149 = true := by
  decide +kernel

private theorem partP590k17h17_20 : entry false policyP590k17h17 17 17 73751 73498 4 1089797 0 92149 = true := by
  decide +kernel

private theorem partP590k17h17_22 : entry false policyP590k17h17 17 17 73498 70860 4 1087933 0 46074 = true := by
  decide +kernel

private theorem partP590k17h17_23 : entry false policyP590k17h17 17 17 70860 69568 4 1068293 0 46074 = true := by
  decide +kernel

private theorem partP590k17h17_24 : entry false policyP590k17h17 17 17 69568 68842 4 1058541 0 46074 = true := by
  decide +kernel

private theorem partP590k17h17_25 : entry false policyP590k17h17 17 17 68842 68469 4 1053023 0 46074 = true := by
  decide +kernel

private theorem partP590k17h17_27 : entry false policyP590k17h17 17 17 68469 66889 4 1050175 0 23037 = true := by
  decide +kernel

private theorem partP590k17h17_28 : entry false policyP590k17h17 17 17 66889 65209 4 800627838654 0 23037 = true := by
  decide +kernel

private theorem partP590k17h17_29 : entry false policyP590k17h17 17 17 65209 62672 4 807843832796 0 23037 = true := by
  decide +kernel

private theorem partP590k17h17_30 : entry false policyP590k17h17 17 17 62672 58874 4 818793823678 0 23037 = true := by
  decide +kernel

private theorem partP590k17h17_31 : entry false policyP590k17h17 17 17 58874 53038 4 835311809380 0 23037 = true := by
  decide +kernel

private theorem partP590k17h17_32 : entry false policyP590k17h17 17 17 53038 44212 4 860983785692 0 23037 = true := by
  decide +kernel

private theorem partP590k17h17_33 : entry false policyP590k17h17 17 17 44212 30469 4 900519745094 0 23037 = true := by
  decide +kernel

private theorem partP590k17h17_34 : entry false policyP590k17h17 17 17 30469 8823 4 963909665634 0 23037 = true := by
  decide +kernel

private theorem partP590k17h17_35 : entry false policyP590k17h17 17 17 8823 0 2 379234 0 23037 = true := by
  decide +kernel

private theorem chainP590k17h17_27 : ChainAt false policyP590k17h17 17 17 68469 0 23037 :=
  ChainAt.cons partP590k17h17_27 (ChainAt.cons partP590k17h17_28 (ChainAt.cons partP590k17h17_29 (ChainAt.cons partP590k17h17_30 (ChainAt.cons partP590k17h17_31 (ChainAt.cons partP590k17h17_32 (ChainAt.cons partP590k17h17_33 (ChainAt.cons partP590k17h17_34 (ChainAt.endAt partP590k17h17_35))))))))

private theorem partP590k17h17_36 : entry false policyP590k17h17 17 17 68469 67279 4 1005269 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_37 : entry false policyP590k17h17 17 17 67279 66620 4 995255 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_38 : entry false policyP590k17h17 17 17 66620 66278 4 989665 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_39 : entry false policyP590k17h17 17 17 66278 66056 4 714855701602 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_40 : entry false policyP590k17h17 17 17 66056 65719 4 715795700646 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_41 : entry false policyP590k17h17 17 17 65719 65199 4 717223699186 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_42 : entry false policyP590k17h17 17 17 65199 64431 4 719427696918 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_43 : entry false policyP590k17h17 17 17 64431 63279 4 722689693534 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_44 : entry false policyP590k17h17 17 17 63279 61613 4 727591688378 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_45 : entry false policyP590k17h17 17 17 61613 59080 4 734703680744 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_46 : entry false policyP590k17h17 17 17 59080 55264 4 745567668710 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_47 : entry false policyP590k17h17 17 17 55264 49550 4 762055649524 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_48 : entry false policyP590k17h17 17 17 49550 40898 4 787025618036 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_49 : entry false policyP590k17h17 17 17 40898 27581 4 825501562250 23037 46074 = true := by
  decide +kernel

private theorem partP590k17h17_50 : entry false policyP590k17h17 17 17 27581 3321 4 558626 23037 46074 = true := by
  decide +kernel

private theorem chainP590k17h17_51 : ChainAt false policyP590k17h17 17 17 3321 23037 46074 :=
  ChainAt.close (by decide +kernel : min 46074 (Maple.exteriorCost 3321) < 23037)

private theorem chainP590k17h17_50 : ChainAt false policyP590k17h17 17 17 27581 23037 46074 :=
  ChainAt.cons partP590k17h17_50 (chainP590k17h17_51)

private theorem chainP590k17h17_36 : ChainAt false policyP590k17h17 17 17 68469 23037 46074 :=
  ChainAt.cons partP590k17h17_36 (ChainAt.cons partP590k17h17_37 (ChainAt.cons partP590k17h17_38 (ChainAt.cons partP590k17h17_39 (ChainAt.cons partP590k17h17_40 (ChainAt.cons partP590k17h17_41 (ChainAt.cons partP590k17h17_42 (ChainAt.cons partP590k17h17_43 (ChainAt.cons partP590k17h17_44 (ChainAt.cons partP590k17h17_45 (ChainAt.cons partP590k17h17_46 (ChainAt.cons partP590k17h17_47 (ChainAt.cons partP590k17h17_48 (ChainAt.cons partP590k17h17_49 (chainP590k17h17_50))))))))))))))

private theorem chainP590k17h17_26 : ChainAt false policyP590k17h17 17 17 68469 0 46074 :=
  ChainAt.split (mid:=23037) (chainP590k17h17_27) (chainP590k17h17_36)

private theorem partP590k17h17_52 : entry false policyP590k17h17 17 17 73498 71517 4 998913 46074 92149 = true := by
  decide +kernel

private theorem partP590k17h17_53 : entry false policyP590k17h17 17 17 71517 70488 4 981195 46074 92149 = true := by
  decide +kernel

private theorem partP590k17h17_54 : entry false policyP590k17h17 17 17 70488 69950 4 971849 46074 92149 = true := by
  decide +kernel

private theorem partP590k17h17_55 : entry false policyP590k17h17 17 17 69950 69660 4 966923 46074 92149 = true := by
  decide +kernel

private theorem partP590k17h17_57 : entry false policyP590k17h17 17 17 69660 68109 4 964257 46074 69111 = true := by
  decide +kernel

private theorem partP590k17h17_58 : entry false policyP590k17h17 17 17 68109 67227 4 949851 46074 69111 = true := by
  decide +kernel

private theorem partP590k17h17_59 : entry false policyP590k17h17 17 17 67227 66757 4 941551 46074 69111 = true := by
  decide +kernel

private theorem partP590k17h17_60 : entry false policyP590k17h17 17 17 66757 66463 4 937095 46074 69111 = true := by
  decide +kernel

private theorem partP590k17h17_62 : entry false policyP590k17h17 17 17 66463 65176 4 626685560978 46074 57592 = true := by
  decide +kernel

private theorem partP590k17h17_63 : entry false policyP590k17h17 17 17 65176 63215 4 632063553986 46074 57592 = true := by
  decide +kernel

private theorem partP590k17h17_64 : entry false policyP590k17h17 17 17 63215 60267 4 640287543000 46074 57592 = true := by
  decide +kernel

private theorem partP590k17h17_65 : entry false policyP590k17h17 17 17 60267 55729 4 652717525660 46074 57592 = true := by
  decide +kernel

private theorem partP590k17h17_66 : entry false policyP590k17h17 17 17 55729 48743 4 672013496754 46074 57592 = true := by
  decide +kernel

private theorem partP590k17h17_67 : entry false policyP590k17h17 17 17 48743 37878 4 702113445680 46074 57592 = true := by
  decide +kernel

private theorem partP590k17h17_68 : entry false policyP590k17h17 17 17 37878 20320 4 749929341518 46074 57592 = true := by
  decide +kernel

private theorem chainP590k17h17_69 : ChainAt false policyP590k17h17 17 17 20320 46074 57592 :=
  ChainAt.close (by decide +kernel : min 57592 (Maple.exteriorCost 20320) < 46074)

private theorem partP590k17h17_70 : entry false policyP590k17h17 17 17 66463 65131 5 903515 57592 69111 = true := by
  decide +kernel

private theorem partP590k17h17_71 : entry false policyP590k17h17 17 17 65131 63937 4 588883478698 57592 69111 = true := by
  decide +kernel

private theorem partP590k17h17_72 : entry false policyP590k17h17 17 17 63937 62121 4 593853471180 57592 69111 = true := by
  decide +kernel

private theorem partP590k17h17_73 : entry false policyP590k17h17 17 17 62121 59336 4 601437459366 57592 69111 = true := by
  decide +kernel

private theorem partP590k17h17_74 : entry false policyP590k17h17 17 17 59336 55058 4 613129440278 57592 69111 = true := by
  decide +kernel

private theorem partP590k17h17_75 : entry false policyP590k17h17 17 17 55058 48426 4 631227408298 57592 69111 = true := by
  decide +kernel

private theorem partP590k17h17_76 : entry false policyP590k17h17 17 17 48426 38023 4 659635350472 57592 69111 = true := by
  decide +kernel

private theorem partP590k17h17_77 : entry false policyP590k17h17 17 17 38023 20846 4 705095224912 57592 69111 = true := by
  decide +kernel

private theorem chainP590k17h17_78 : ChainAt false policyP590k17h17 17 17 20846 57592 69111 :=
  ChainAt.close (by decide +kernel : min 69111 (Maple.exteriorCost 20846) < 57592)

private theorem chainP590k17h17_61 : ChainAt false policyP590k17h17 17 17 66463 46074 69111 :=
  ChainAt.split (mid:=57592) (ChainAt.cons partP590k17h17_62 (ChainAt.cons partP590k17h17_63 (ChainAt.cons partP590k17h17_64 (ChainAt.cons partP590k17h17_65 (ChainAt.cons partP590k17h17_66 (ChainAt.cons partP590k17h17_67 (ChainAt.cons partP590k17h17_68 (chainP590k17h17_69)))))))) (ChainAt.cons partP590k17h17_70 (ChainAt.cons partP590k17h17_71 (ChainAt.cons partP590k17h17_72 (ChainAt.cons partP590k17h17_73 (ChainAt.cons partP590k17h17_74 (ChainAt.cons partP590k17h17_75 (ChainAt.cons partP590k17h17_76 (ChainAt.cons partP590k17h17_77 (chainP590k17h17_78)))))))))

private theorem chainP590k17h17_57 : ChainAt false policyP590k17h17 17 17 69660 46074 69111 :=
  ChainAt.cons partP590k17h17_57 (ChainAt.cons partP590k17h17_58 (ChainAt.cons partP590k17h17_59 (ChainAt.cons partP590k17h17_60 (chainP590k17h17_61))))

private theorem partP590k17h17_79 : entry false policyP590k17h17 17 17 69660 67909 4 903821 69111 92149 = true := by
  decide +kernel

private theorem partP590k17h17_80 : entry false policyP590k17h17 17 17 67909 66893 5 885213 69111 92149 = true := by
  decide +kernel

private theorem partP590k17h17_81 : entry false policyP590k17h17 17 17 66893 66070 5 874199 69111 92149 = true := by
  decide +kernel

private theorem partP590k17h17_82 : entry false policyP590k17h17 17 17 66070 65369 5 865155 69111 92149 = true := by
  decide +kernel

private theorem partP590k17h17_83 : entry false policyP590k17h17 17 17 65369 64754 5 857361 69111 92149 = true := by
  decide +kernel

private theorem partP590k17h17_84 : entry false policyP590k17h17 17 17 64754 64294 5 850453 69111 92149 = true := by
  decide +kernel

private theorem partP590k17h17_85 : entry false policyP590k17h17 17 17 64294 63910 5 845241 69111 92149 = true := by
  decide +kernel

private theorem partP590k17h17_86 : entry false policyP590k17h17 17 17 63910 63612 5 840861 69111 92149 = true := by
  decide +kernel

private theorem partP590k17h17_87 : entry false policyP590k17h17 17 17 63612 63355 5 837441 69111 92149 = true := by
  decide +kernel

private theorem partP590k17h17_89 : entry false policyP590k17h17 17 17 63355 61928 4 553095387574 69111 80630 = true := by
  decide +kernel

private theorem partP590k17h17_90 : entry false policyP590k17h17 17 17 61928 59678 4 559023376822 69111 80630 = true := by
  decide +kernel

private theorem partP590k17h17_91 : entry false policyP590k17h17 17 17 59678 56208 4 568403359030 69111 80630 = true := by
  decide +kernel

private theorem partP590k17h17_92 : entry false policyP590k17h17 17 17 56208 50812 4 582963329298 69111 80630 = true := by
  decide +kernel

private theorem partP590k17h17_93 : entry false policyP590k17h17 17 17 50812 42295 4 605827275962 69111 80630 = true := by
  decide +kernel

private theorem partP590k17h17_94 : entry false policyP590k17h17 17 17 42295 28187 4 642495162298 69111 80630 = true := by
  decide +kernel

private theorem chainP590k17h17_95 : ChainAt false policyP590k17h17 17 17 28187 69111 80630 :=
  ChainAt.close (by decide +kernel : min 80630 (Maple.exteriorCost 28187) < 69111)

private theorem chainP590k17h17_93 : ChainAt false policyP590k17h17 17 17 50812 69111 80630 :=
  ChainAt.cons partP590k17h17_93 (ChainAt.cons partP590k17h17_94 (chainP590k17h17_95))

private theorem partP590k17h17_96 : entry false policyP590k17h17 17 17 63355 61177 5 792979 80630 92149 = true := by
  decide +kernel

private theorem partP590k17h17_97 : entry false policyP590k17h17 17 17 61177 59036 4 519137283738 80630 92149 = true := by
  decide +kernel

private theorem partP590k17h17_98 : entry false policyP590k17h17 17 17 59036 55687 4 528021263352 80630 92149 = true := by
  decide +kernel

private theorem partP590k17h17_99 : entry false policyP590k17h17 17 17 55687 50373 4 541999228264 80630 92149 = true := by
  decide +kernel

private theorem partP590k17h17_100 : entry false policyP590k17h17 17 17 50373 41684 4 564391161518 80630 92149 = true := by
  decide +kernel

private theorem partP590k17h17_101 : entry false policyP590k17h17 17 17 41684 24648 4 601590985242 80630 92149 = true := by
  decide +kernel

private theorem chainP590k17h17_102 : ChainAt false policyP590k17h17 17 17 24648 80630 92149 :=
  ChainAt.close (by decide +kernel : min 92149 (Maple.exteriorCost 24648) < 80630)

private theorem chainP590k17h17_100 : ChainAt false policyP590k17h17 17 17 50373 80630 92149 :=
  ChainAt.cons partP590k17h17_100 (ChainAt.cons partP590k17h17_101 (chainP590k17h17_102))

private theorem chainP590k17h17_88 : ChainAt false policyP590k17h17 17 17 63355 69111 92149 :=
  ChainAt.split (mid:=80630) (ChainAt.cons partP590k17h17_89 (ChainAt.cons partP590k17h17_90 (ChainAt.cons partP590k17h17_91 (ChainAt.cons partP590k17h17_92 (chainP590k17h17_93))))) (ChainAt.cons partP590k17h17_96 (ChainAt.cons partP590k17h17_97 (ChainAt.cons partP590k17h17_98 (ChainAt.cons partP590k17h17_99 (chainP590k17h17_100)))))

private theorem chainP590k17h17_79 : ChainAt false policyP590k17h17 17 17 69660 69111 92149 :=
  ChainAt.cons partP590k17h17_79 (ChainAt.cons partP590k17h17_80 (ChainAt.cons partP590k17h17_81 (ChainAt.cons partP590k17h17_82 (ChainAt.cons partP590k17h17_83 (ChainAt.cons partP590k17h17_84 (ChainAt.cons partP590k17h17_85 (ChainAt.cons partP590k17h17_86 (ChainAt.cons partP590k17h17_87 (chainP590k17h17_88)))))))))

private theorem chainP590k17h17_56 : ChainAt false policyP590k17h17 17 17 69660 46074 92149 :=
  ChainAt.split (mid:=69111) (chainP590k17h17_57) (chainP590k17h17_79)

private theorem chainP590k17h17_21 : ChainAt false policyP590k17h17 17 17 73498 0 92149 :=
  ChainAt.split (mid:=46074) (ChainAt.cons partP590k17h17_22 (ChainAt.cons partP590k17h17_23 (ChainAt.cons partP590k17h17_24 (ChainAt.cons partP590k17h17_25 (chainP590k17h17_26))))) (ChainAt.cons partP590k17h17_52 (ChainAt.cons partP590k17h17_53 (ChainAt.cons partP590k17h17_54 (ChainAt.cons partP590k17h17_55 (chainP590k17h17_56)))))

private theorem partP590k17h17_103 : entry false policyP590k17h17 17 17 83657 79483 4 984859 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_104 : entry false policyP590k17h17 17 17 79483 76521 4 941801 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_105 : entry false policyP590k17h17 17 17 76521 74358 4 909689 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_106 : entry false policyP590k17h17 17 17 74358 72831 4 885307 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_107 : entry false policyP590k17h17 17 17 72831 71660 4 867567 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_108 : entry false policyP590k17h17 17 17 71660 70816 4 853643 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_109 : entry false policyP590k17h17 17 17 70816 70181 4 843425 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_110 : entry false policyP590k17h17 17 17 70181 69697 4 835629 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_111 : entry false policyP590k17h17 17 17 69697 69079 5 829625 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_112 : entry false policyP590k17h17 17 17 69079 68440 5 821875 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_113 : entry false policyP590k17h17 17 17 68440 67814 5 813761 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_114 : entry false policyP590k17h17 17 17 67814 67111 5 805707 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_115 : entry false policyP590k17h17 17 17 67111 66396 5 796537 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_116 : entry false policyP590k17h17 17 17 66396 65632 5 787067 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_117 : entry false policyP590k17h17 17 17 65632 64828 5 776781 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_118 : entry false policyP590k17h17 17 17 64828 63956 5 765757 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_119 : entry false policyP590k17h17 17 17 63956 63023 5 753557 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_120 : entry false policyP590k17h17 17 17 63023 61907 5 740207 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_121 : entry false policyP590k17h17 17 17 61907 60577 5 723801 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_122 : entry false policyP590k17h17 17 17 60577 59009 5 703567 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_123 : entry false policyP590k17h17 17 17 59009 57214 5 678643 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_124 : entry false policyP590k17h17 17 17 57214 55126 5 648459 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_125 : entry false policyP590k17h17 17 17 55126 52178 4 610644 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_126 : entry false policyP590k17h17 17 17 52178 46076 4 550606 92149 1000000 = true := by
  decide +kernel

private theorem partP590k17h17_127 : entry false policyP590k17h17 17 17 46076 30996 4 539506911678 92149 1000000 = true := by
  decide +kernel

private theorem chainP590k17h17_128 : ChainAt false policyP590k17h17 17 17 30996 92149 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 30996) < 92149)

private theorem chainP590k17h17_115 : ChainAt false policyP590k17h17 17 17 67111 92149 1000000 :=
  ChainAt.cons partP590k17h17_115 (ChainAt.cons partP590k17h17_116 (ChainAt.cons partP590k17h17_117 (ChainAt.cons partP590k17h17_118 (ChainAt.cons partP590k17h17_119 (ChainAt.cons partP590k17h17_120 (ChainAt.cons partP590k17h17_121 (ChainAt.cons partP590k17h17_122 (ChainAt.cons partP590k17h17_123 (ChainAt.cons partP590k17h17_124 (ChainAt.cons partP590k17h17_125 (ChainAt.cons partP590k17h17_126 (ChainAt.cons partP590k17h17_127 (chainP590k17h17_128)))))))))))))

private theorem chainP590k17h17_14 : ChainAt false policyP590k17h17 17 17 83657 0 1000000 :=
  ChainAt.split (mid:=92149) (ChainAt.cons partP590k17h17_15 (ChainAt.cons partP590k17h17_16 (ChainAt.cons partP590k17h17_17 (ChainAt.cons partP590k17h17_18 (ChainAt.cons partP590k17h17_19 (ChainAt.cons partP590k17h17_20 (chainP590k17h17_21))))))) (ChainAt.cons partP590k17h17_103 (ChainAt.cons partP590k17h17_104 (ChainAt.cons partP590k17h17_105 (ChainAt.cons partP590k17h17_106 (ChainAt.cons partP590k17h17_107 (ChainAt.cons partP590k17h17_108 (ChainAt.cons partP590k17h17_109 (ChainAt.cons partP590k17h17_110 (ChainAt.cons partP590k17h17_111 (ChainAt.cons partP590k17h17_112 (ChainAt.cons partP590k17h17_113 (ChainAt.cons partP590k17h17_114 (chainP590k17h17_115)))))))))))))

private theorem chainP590k17h17_13 : ChainAt false policyP590k17h17 17 17 83944 0 1000000 :=
  ChainAt.cons partP590k17h17_13 (chainP590k17h17_14)

private theorem coverP590k17h17 : Covers false policyP590k17h17 17 17 :=
  ChainAt.cons partP590k17h17_0 (ChainAt.cons partP590k17h17_1 (ChainAt.cons partP590k17h17_2 (ChainAt.cons partP590k17h17_3 (ChainAt.cons partP590k17h17_4 (ChainAt.cons partP590k17h17_5 (ChainAt.cons partP590k17h17_6 (ChainAt.cons partP590k17h17_7 (ChainAt.cons partP590k17h17_8 (ChainAt.cons partP590k17h17_9 (ChainAt.cons partP590k17h17_10 (ChainAt.cons partP590k17h17_11 (ChainAt.cons partP590k17h17_12 (chainP590k17h17_13)))))))))))))

theorem rangeP590k17h17 : Section false 590 596 17 17 :=
  section_of (p:=9908) (u:=98798) (P:=35711) coverP590k17h17 tollP590k17h17 gainP590k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
