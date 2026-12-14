module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 603, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k15h15 : Mid.Policy := ⟨575, 603, 8, 5, 10052, 98914, false⟩

private theorem gainS575k15h15 : WorstPoint.Gram.checkGain true 15 36350 575 29 = true := by
  decide +kernel

private theorem tollS575k15h15 : WorstPoint.crestToll policyS575k15h15 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k15h15_0 : entry true policyS575k15h15 15 15 254000 155722 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_1 : entry true policyS575k15h15 15 15 155722 133400 3 1581977 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_2 : entry true policyS575k15h15 15 15 133400 122265 4 1464471 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_3 : entry true policyS575k15h15 15 15 122265 110196 4 1402169 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_4 : entry true policyS575k15h15 15 15 110196 99435 4 1331343 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_5 : entry true policyS575k15h15 15 15 99435 91668 4 1264845 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_6 : entry true policyS575k15h15 15 15 91668 86014 4 1214581 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_7 : entry true policyS575k15h15 15 15 86014 81762 4 1176637 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_8 : entry true policyS575k15h15 15 15 81762 78808 4 1147275 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_9 : entry true policyS575k15h15 15 15 78808 76444 4 1126423 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_10 : entry true policyS575k15h15 15 15 76444 74742 4 1109453 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_11 : entry true policyS575k15h15 15 15 74742 73507 4 1097071 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_12 : entry true policyS575k15h15 15 15 73507 72591 4 1087999 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_13 : entry true policyS575k15h15 15 15 72591 71773 4 1081221 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_14 : entry true policyS575k15h15 15 15 71773 71238 4 1075131 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_15 : entry true policyS575k15h15 15 15 71238 70835 4 1071129 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_16 : entry true policyS575k15h15 15 15 70835 70559 4 1068105 0 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_18 : entry true policyS575k15h15 15 15 70559 65756 4 1066029 0 76395 = true := by
  decide +kernel

private theorem partS575k15h15_19 : entry true policyS575k15h15 15 15 65756 62938 4 1029229 0 76395 = true := by
  decide +kernel

private theorem partS575k15h15_20 : entry true policyS575k15h15 15 15 62938 61251 4 1007009 0 76395 = true := by
  decide +kernel

private theorem partS575k15h15_21 : entry true policyS575k15h15 15 15 61251 60240 4 993469 0 76395 = true := by
  decide +kernel

private theorem partS575k15h15_22 : entry true policyS575k15h15 15 15 60240 59666 4 985265 0 76395 = true := by
  decide +kernel

private theorem partS575k15h15_23 : entry true policyS575k15h15 15 15 59666 59251 4 980577 0 76395 = true := by
  decide +kernel

private theorem partS575k15h15_24 : entry true policyS575k15h15 15 15 59251 59018 4 977173 0 76395 = true := by
  decide +kernel

private theorem partS575k15h15_26 : entry true policyS575k15h15 15 15 59018 56524 4 975257 0 38197 = true := by
  decide +kernel

private theorem partS575k15h15_27 : entry true policyS575k15h15 15 15 56524 55082 4 954503 0 38197 = true := by
  decide +kernel

private theorem partS575k15h15_28 : entry true policyS575k15h15 15 15 55082 54178 4 942295 0 38197 = true := by
  decide +kernel

private theorem partS575k15h15_29 : entry true policyS575k15h15 15 15 54178 53597 4 934559 0 38197 = true := by
  decide +kernel

private theorem partS575k15h15_30 : entry true policyS575k15h15 15 15 53597 53243 4 929553 0 38197 = true := by
  decide +kernel

private theorem partS575k15h15_32 : entry true policyS575k15h15 15 15 53243 51745 4 926489 0 19098 = true := by
  decide +kernel

private theorem partS575k15h15_33 : entry true policyS575k15h15 15 15 51745 50877 4 913413 0 19098 = true := by
  decide +kernel

private theorem partS575k15h15_34 : entry true policyS575k15h15 15 15 50877 50307 4 905749 0 19098 = true := by
  decide +kernel

private theorem partS575k15h15_35 : entry true policyS575k15h15 15 15 50307 49972 4 900681 0 19098 = true := by
  decide +kernel

private theorem partS575k15h15_37 : entry true policyS575k15h15 15 15 49972 49085 4 897689 0 9549 = true := by
  decide +kernel

private theorem partS575k15h15_38 : entry true policyS575k15h15 15 15 49085 48541 4 889717 0 9549 = true := by
  decide +kernel

private theorem partS575k15h15_39 : entry true policyS575k15h15 15 15 48541 47756 4 878439763230 0 9549 = true := by
  decide +kernel

private theorem partS575k15h15_40 : entry true policyS575k15h15 15 15 47756 46359 4 881955759590 0 9549 = true := by
  decide +kernel

private theorem partS575k15h15_41 : entry true policyS575k15h15 15 15 46359 43862 4 888229752984 0 9549 = true := by
  decide +kernel

private theorem partS575k15h15_42 : entry true policyS575k15h15 15 15 43862 39470 4 899497740738 0 9549 = true := by
  decide +kernel

private theorem partS575k15h15_43 : entry true policyS575k15h15 15 15 39470 31542 4 919493717686 0 9549 = true := by
  decide +kernel

private theorem partS575k15h15_44 : entry true policyS575k15h15 15 15 31542 16872 4 956179670092 0 9549 = true := by
  decide +kernel

private theorem partS575k15h15_45 : entry true policyS575k15h15 15 15 16872 0 3 1076001599080 0 9549 = true := by
  decide +kernel

private theorem chainS575k15h15_41 : ChainAt true policyS575k15h15 15 15 46359 0 9549 :=
  ChainAt.cons partS575k15h15_41 (ChainAt.cons partS575k15h15_42 (ChainAt.cons partS575k15h15_43 (ChainAt.cons partS575k15h15_44 (ChainAt.endAt partS575k15h15_45))))

private theorem partS575k15h15_46 : entry true policyS575k15h15 15 15 49972 49144 4 873213 9549 19098 = true := by
  decide +kernel

private theorem partS575k15h15_47 : entry true policyS575k15h15 15 15 49144 48594 4 865389 9549 19098 = true := by
  decide +kernel

private theorem partS575k15h15_48 : entry true policyS575k15h15 15 15 48594 48061 4 840971701122 9549 19098 = true := by
  decide +kernel

private theorem partS575k15h15_49 : entry true policyS575k15h15 15 15 48061 47140 4 843341698384 9549 19098 = true := by
  decide +kernel

private theorem partS575k15h15_50 : entry true policyS575k15h15 15 15 47140 45486 4 847443693588 9549 19098 = true := by
  decide +kernel

private theorem partS575k15h15_51 : entry true policyS575k15h15 15 15 45486 42579 4 854835684752 9549 19098 = true := by
  decide +kernel

private theorem partS575k15h15_52 : entry true policyS575k15h15 15 15 42579 37401 4 867901668478 9549 19098 = true := by
  decide +kernel

private theorem partS575k15h15_53 : entry true policyS575k15h15 15 15 37401 27993 4 891417636790 9549 19098 = true := by
  decide +kernel

private theorem partS575k15h15_54 : entry true policyS575k15h15 15 15 27993 10375 4 934973567384 9549 19098 = true := by
  decide +kernel

private theorem partS575k15h15_55 : entry true policyS575k15h15 15 15 10375 0 2 322564 9549 19098 = true := by
  decide +kernel

private theorem chainS575k15h15_50 : ChainAt true policyS575k15h15 15 15 47140 9549 19098 :=
  ChainAt.cons partS575k15h15_50 (ChainAt.cons partS575k15h15_51 (ChainAt.cons partS575k15h15_52 (ChainAt.cons partS575k15h15_53 (ChainAt.cons partS575k15h15_54 (ChainAt.endAt partS575k15h15_55)))))

private theorem chainS575k15h15_36 : ChainAt true policyS575k15h15 15 15 49972 0 19098 :=
  ChainAt.split (mid:=9549) (ChainAt.cons partS575k15h15_37 (ChainAt.cons partS575k15h15_38 (ChainAt.cons partS575k15h15_39 (ChainAt.cons partS575k15h15_40 (chainS575k15h15_41))))) (ChainAt.cons partS575k15h15_46 (ChainAt.cons partS575k15h15_47 (ChainAt.cons partS575k15h15_48 (ChainAt.cons partS575k15h15_49 (chainS575k15h15_50)))))

private theorem partS575k15h15_56 : entry true policyS575k15h15 15 15 53243 51857 4 878705 19098 38197 = true := by
  decide +kernel

private theorem partS575k15h15_57 : entry true policyS575k15h15 15 15 51857 50997 4 865351 19098 38197 = true := by
  decide +kernel

private theorem partS575k15h15_58 : entry true policyS575k15h15 15 15 50997 50404 4 856955 19098 38197 = true := by
  decide +kernel

private theorem partS575k15h15_59 : entry true policyS575k15h15 15 15 50404 50064 4 851115 19098 38197 = true := by
  decide +kernel

private theorem partS575k15h15_60 : entry true policyS575k15h15 15 15 50064 49828 4 847747 19098 38197 = true := by
  decide +kernel

private theorem partS575k15h15_62 : entry true policyS575k15h15 15 15 49828 48966 4 845401 19098 28647 = true := by
  decide +kernel

private theorem partS575k15h15_63 : entry true policyS575k15h15 15 15 48966 48432 4 836775 19098 28647 = true := by
  decide +kernel

private theorem partS575k15h15_64 : entry true policyS575k15h15 15 15 48432 47974 4 804641636022 19098 28647 = true := by
  decide +kernel

private theorem partS575k15h15_65 : entry true policyS575k15h15 15 15 47974 47172 4 806665633392 19098 28647 = true := by
  decide +kernel

private theorem partS575k15h15_66 : entry true policyS575k15h15 15 15 47172 45741 4 810215628726 19098 28647 = true := by
  decide +kernel

private theorem partS575k15h15_67 : entry true policyS575k15h15 15 15 45741 43226 4 816567620198 19098 28647 = true := by
  decide +kernel

private theorem partS575k15h15_68 : entry true policyS575k15h15 15 15 43226 38702 4 827785604536 19098 28647 = true := by
  decide +kernel

private theorem partS575k15h15_69 : entry true policyS575k15h15 15 15 38702 30507 4 848143573886 19098 28647 = true := by
  decide +kernel

private theorem partS575k15h15_70 : entry true policyS575k15h15 15 15 30507 15211 4 885631507670 19098 28647 = true := by
  decide +kernel

private theorem partS575k15h15_71 : entry true policyS575k15h15 15 15 15211 0 2 345106 19098 28647 = true := by
  decide +kernel

private theorem chainS575k15h15_65 : ChainAt true policyS575k15h15 15 15 47974 19098 28647 :=
  ChainAt.cons partS575k15h15_65 (ChainAt.cons partS575k15h15_66 (ChainAt.cons partS575k15h15_67 (ChainAt.cons partS575k15h15_68 (ChainAt.cons partS575k15h15_69 (ChainAt.cons partS575k15h15_70 (ChainAt.endAt partS575k15h15_71))))))

private theorem partS575k15h15_72 : entry true policyS575k15h15 15 15 49828 48809 4 816687 28647 38197 = true := by
  decide +kernel

private theorem partS575k15h15_73 : entry true policyS575k15h15 15 15 48809 48177 4 805823 28647 38197 = true := by
  decide +kernel

private theorem partS575k15h15_74 : entry true policyS575k15h15 15 15 48177 47690 4 768895567898 28647 38197 = true := by
  decide +kernel

private theorem partS575k15h15_75 : entry true policyS575k15h15 15 15 47690 46828 4 771035564742 28647 38197 = true := by
  decide +kernel

private theorem partS575k15h15_76 : entry true policyS575k15h15 15 15 46828 45300 4 774831559068 28647 38197 = true := by
  decide +kernel

private theorem partS575k15h15_77 : entry true policyS575k15h15 15 15 45300 42569 4 781577548714 28647 38197 = true := by
  decide +kernel

private theorem partS575k15h15_78 : entry true policyS575k15h15 15 15 42569 37618 4 793697529194 28647 38197 = true := by
  decide +kernel

private theorem partS575k15h15_79 : entry true policyS575k15h15 15 15 37618 28577 4 815879489866 28647 38197 = true := by
  decide +kernel

private theorem partS575k15h15_80 : entry true policyS575k15h15 15 15 28577 11404 4 857121398902 28647 38197 = true := by
  decide +kernel

private theorem chainS575k15h15_81 : ChainAt true policyS575k15h15 15 15 11404 28647 38197 :=
  ChainAt.close (by decide +kernel : min 38197 (Maple.exteriorCost 11404) < 28647)

private theorem chainS575k15h15_75 : ChainAt true policyS575k15h15 15 15 47690 28647 38197 :=
  ChainAt.cons partS575k15h15_75 (ChainAt.cons partS575k15h15_76 (ChainAt.cons partS575k15h15_77 (ChainAt.cons partS575k15h15_78 (ChainAt.cons partS575k15h15_79 (ChainAt.cons partS575k15h15_80 (chainS575k15h15_81))))))

private theorem chainS575k15h15_61 : ChainAt true policyS575k15h15 15 15 49828 19098 38197 :=
  ChainAt.split (mid:=28647) (ChainAt.cons partS575k15h15_62 (ChainAt.cons partS575k15h15_63 (ChainAt.cons partS575k15h15_64 (chainS575k15h15_65)))) (ChainAt.cons partS575k15h15_72 (ChainAt.cons partS575k15h15_73 (ChainAt.cons partS575k15h15_74 (chainS575k15h15_75))))

private theorem chainS575k15h15_31 : ChainAt true policyS575k15h15 15 15 53243 0 38197 :=
  ChainAt.split (mid:=19098) (ChainAt.cons partS575k15h15_32 (ChainAt.cons partS575k15h15_33 (ChainAt.cons partS575k15h15_34 (ChainAt.cons partS575k15h15_35 (chainS575k15h15_36))))) (ChainAt.cons partS575k15h15_56 (ChainAt.cons partS575k15h15_57 (ChainAt.cons partS575k15h15_58 (ChainAt.cons partS575k15h15_59 (ChainAt.cons partS575k15h15_60 (chainS575k15h15_61))))))

private theorem chainS575k15h15_27 : ChainAt true policyS575k15h15 15 15 56524 0 38197 :=
  ChainAt.cons partS575k15h15_27 (ChainAt.cons partS575k15h15_28 (ChainAt.cons partS575k15h15_29 (ChainAt.cons partS575k15h15_30 (chainS575k15h15_31))))

private theorem partS575k15h15_82 : entry true policyS575k15h15 15 15 59018 56679 4 882743 38197 76395 = true := by
  decide +kernel

private theorem partS575k15h15_83 : entry true policyS575k15h15 15 15 56679 55261 4 859087 38197 76395 = true := by
  decide +kernel

private theorem partS575k15h15_84 : entry true policyS575k15h15 15 15 55261 54282 4 844391 38197 76395 = true := by
  decide +kernel

private theorem partS575k15h15_85 : entry true policyS575k15h15 15 15 54282 53576 4 834075 38197 76395 = true := by
  decide +kernel

private theorem partS575k15h15_86 : entry true policyS575k15h15 15 15 53576 53154 4 826549 38197 76395 = true := by
  decide +kernel

private theorem partS575k15h15_87 : entry true policyS575k15h15 15 15 53154 52873 4 822013 38197 76395 = true := by
  decide +kernel

private theorem partS575k15h15_89 : entry true policyS575k15h15 15 15 52873 51412 4 818979 38197 57296 = true := by
  decide +kernel

private theorem partS575k15h15_90 : entry true policyS575k15h15 15 15 51412 50493 4 802991 38197 57296 = true := by
  decide +kernel

private theorem partS575k15h15_91 : entry true policyS575k15h15 15 15 50493 49835 4 792751 38197 57296 = true := by
  decide +kernel

private theorem partS575k15h15_92 : entry true policyS575k15h15 15 15 49835 49363 4 785327 38197 57296 = true := by
  decide +kernel

private theorem partS575k15h15_93 : entry true policyS575k15h15 15 15 49363 49020 4 779955 38197 57296 = true := by
  decide +kernel

private theorem partS575k15h15_94 : entry true policyS575k15h15 15 15 49020 48795 4 776023 38197 57296 = true := by
  decide +kernel

private theorem partS575k15h15_96 : entry true policyS575k15h15 15 15 48795 47911 4 773433 38197 47746 = true := by
  decide +kernel

private theorem partS575k15h15_97 : entry true policyS575k15h15 15 15 47911 47331 4 733363496522 38197 47746 = true := by
  decide +kernel

private theorem partS575k15h15_98 : entry true policyS575k15h15 15 15 47331 46271 4 735897492230 38197 47746 = true := by
  decide +kernel

private theorem partS575k15h15_99 : entry true policyS575k15h15 15 15 46271 44381 4 740541484220 38197 47746 = true := by
  decide +kernel

private theorem partS575k15h15_100 : entry true policyS575k15h15 15 15 44381 40971 4 748847469342 38197 47746 = true := by
  decide +kernel

private theorem partS575k15h15_101 : entry true policyS575k15h15 15 15 40971 34730 4 763933440324 38197 47746 = true := by
  decide +kernel

private theorem partS575k15h15_102 : entry true policyS575k15h15 15 15 34730 23046 4 791873377682 38197 47746 = true := by
  decide +kernel

private theorem partS575k15h15_103 : entry true policyS575k15h15 15 15 23046 0 4 342576 38197 47746 = true := by
  decide +kernel

private theorem chainS575k15h15_97 : ChainAt true policyS575k15h15 15 15 47911 38197 47746 :=
  ChainAt.cons partS575k15h15_97 (ChainAt.cons partS575k15h15_98 (ChainAt.cons partS575k15h15_99 (ChainAt.cons partS575k15h15_100 (ChainAt.cons partS575k15h15_101 (ChainAt.cons partS575k15h15_102 (ChainAt.endAt partS575k15h15_103))))))

private theorem partS575k15h15_104 : entry true policyS575k15h15 15 15 48795 47544 4 737651 47746 57296 = true := by
  decide +kernel

private theorem partS575k15h15_105 : entry true policyS575k15h15 15 15 47544 46686 4 698437420218 47746 57296 = true := by
  decide +kernel

private theorem partS575k15h15_106 : entry true policyS575k15h15 15 15 46686 45132 4 702169412830 47746 57296 = true := by
  decide +kernel

private theorem partS575k15h15_107 : entry true policyS575k15h15 15 15 45132 42309 4 708949398936 47746 57296 = true := by
  decide +kernel

private theorem partS575k15h15_108 : entry true policyS575k15h15 15 15 42309 37075 4 721329371778 47746 57296 = true := by
  decide +kernel

private theorem partS575k15h15_109 : entry true policyS575k15h15 15 15 37075 27219 4 744509312926 47746 57296 = true := by
  decide +kernel

private theorem partS575k15h15_110 : entry true policyS575k15h15 15 15 27219 6480 4 349312 47746 57296 = true := by
  decide +kernel

private theorem chainS575k15h15_111 : ChainAt true policyS575k15h15 15 15 6480 47746 57296 :=
  ChainAt.close (by decide +kernel : min 57296 (Maple.exteriorCost 6480) < 47746)

private theorem chainS575k15h15_105 : ChainAt true policyS575k15h15 15 15 47544 47746 57296 :=
  ChainAt.cons partS575k15h15_105 (ChainAt.cons partS575k15h15_106 (ChainAt.cons partS575k15h15_107 (ChainAt.cons partS575k15h15_108 (ChainAt.cons partS575k15h15_109 (ChainAt.cons partS575k15h15_110 (chainS575k15h15_111))))))

private theorem chainS575k15h15_95 : ChainAt true policyS575k15h15 15 15 48795 38197 57296 :=
  ChainAt.split (mid:=47746) (ChainAt.cons partS575k15h15_96 (chainS575k15h15_97)) (ChainAt.cons partS575k15h15_104 (chainS575k15h15_105))

private theorem partS575k15h15_112 : entry true policyS575k15h15 15 15 52873 50779 4 751137 57296 76395 = true := by
  decide +kernel

private theorem partS575k15h15_113 : entry true policyS575k15h15 15 15 50779 49274 4 724097 57296 76395 = true := by
  decide +kernel

private theorem partS575k15h15_114 : entry true policyS575k15h15 15 15 49274 48095 4 703891 57296 76395 = true := by
  decide +kernel

private theorem partS575k15h15_115 : entry true policyS575k15h15 15 15 48095 47292 4 687563 57296 76395 = true := by
  decide +kernel

private theorem partS575k15h15_116 : entry true policyS575k15h15 15 15 47292 46700 4 676167 57296 76395 = true := by
  decide +kernel

private theorem partS575k15h15_117 : entry true policyS575k15h15 15 15 46700 46279 4 667615 57296 76395 = true := by
  decide +kernel

private theorem partS575k15h15_118 : entry true policyS575k15h15 15 15 46279 45977 4 661453 57296 76395 = true := by
  decide +kernel

private theorem partS575k15h15_120 : entry true policyS575k15h15 15 15 45977 43692 4 668863325848 57296 66845 = true := by
  decide +kernel

private theorem partS575k15h15_121 : entry true policyS575k15h15 15 15 43692 39372 4 678797300720 57296 66845 = true := by
  decide +kernel

private theorem partS575k15h15_122 : entry true policyS575k15h15 15 15 39372 31163 4 697727245614 57296 66845 = true := by
  decide +kernel

private theorem partS575k15h15_123 : entry true policyS575k15h15 15 15 31163 13515 4 734255083380 57296 66845 = true := by
  decide +kernel

private theorem chainS575k15h15_124 : ChainAt true policyS575k15h15 15 15 13515 57296 66845 :=
  ChainAt.close (by decide +kernel : min 66845 (Maple.exteriorCost 13515) < 57296)

private theorem chainS575k15h15_120 : ChainAt true policyS575k15h15 15 15 45977 57296 66845 :=
  ChainAt.cons partS575k15h15_120 (ChainAt.cons partS575k15h15_121 (ChainAt.cons partS575k15h15_122 (ChainAt.cons partS575k15h15_123 (chainS575k15h15_124))))

private theorem partS575k15h15_125 : entry true policyS575k15h15 15 15 45977 43179 5 604903 66845 76395 = true := by
  decide +kernel

private theorem partS575k15h15_126 : entry true policyS575k15h15 15 15 43179 37900 4 644745199050 66845 76395 = true := by
  decide +kernel

private theorem partS575k15h15_127 : entry true policyS575k15h15 15 15 37900 27202 4 667795104182 66845 76395 = true := by
  decide +kernel

private theorem chainS575k15h15_128 : ChainAt true policyS575k15h15 15 15 27202 66845 76395 :=
  ChainAt.close (by decide +kernel : min 76395 (Maple.exteriorCost 27202) < 66845)

private theorem chainS575k15h15_125 : ChainAt true policyS575k15h15 15 15 45977 66845 76395 :=
  ChainAt.cons partS575k15h15_125 (ChainAt.cons partS575k15h15_126 (ChainAt.cons partS575k15h15_127 (chainS575k15h15_128)))

private theorem chainS575k15h15_119 : ChainAt true policyS575k15h15 15 15 45977 57296 76395 :=
  ChainAt.split (mid:=66845) (chainS575k15h15_120) (chainS575k15h15_125)

private theorem chainS575k15h15_88 : ChainAt true policyS575k15h15 15 15 52873 38197 76395 :=
  ChainAt.split (mid:=57296) (ChainAt.cons partS575k15h15_89 (ChainAt.cons partS575k15h15_90 (ChainAt.cons partS575k15h15_91 (ChainAt.cons partS575k15h15_92 (ChainAt.cons partS575k15h15_93 (ChainAt.cons partS575k15h15_94 (chainS575k15h15_95))))))) (ChainAt.cons partS575k15h15_112 (ChainAt.cons partS575k15h15_113 (ChainAt.cons partS575k15h15_114 (ChainAt.cons partS575k15h15_115 (ChainAt.cons partS575k15h15_116 (ChainAt.cons partS575k15h15_117 (ChainAt.cons partS575k15h15_118 (chainS575k15h15_119))))))))

private theorem chainS575k15h15_83 : ChainAt true policyS575k15h15 15 15 56679 38197 76395 :=
  ChainAt.cons partS575k15h15_83 (ChainAt.cons partS575k15h15_84 (ChainAt.cons partS575k15h15_85 (ChainAt.cons partS575k15h15_86 (ChainAt.cons partS575k15h15_87 (chainS575k15h15_88)))))

private theorem chainS575k15h15_25 : ChainAt true policyS575k15h15 15 15 59018 0 76395 :=
  ChainAt.split (mid:=38197) (ChainAt.cons partS575k15h15_26 (chainS575k15h15_27)) (ChainAt.cons partS575k15h15_82 (chainS575k15h15_83))

private theorem partS575k15h15_129 : entry true policyS575k15h15 15 15 70559 65979 4 891917 76395 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_130 : entry true policyS575k15h15 15 15 65979 62182 4 840297 76395 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_131 : entry true policyS575k15h15 15 15 62182 58942 4 794343 76395 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_132 : entry true policyS575k15h15 15 15 58942 56102 4 752337 76395 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_133 : entry true policyS575k15h15 15 15 56102 53550 4 712913 76395 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_134 : entry true policyS575k15h15 15 15 53550 51212 4 674939 76395 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_135 : entry true policyS575k15h15 15 15 51212 48982 4 637527 76395 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_136 : entry true policyS575k15h15 15 15 48982 46307 5 598905 76395 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_137 : entry true policyS575k15h15 15 15 46307 42286 5 547577 76395 1000000 = true := by
  decide +kernel

private theorem partS575k15h15_138 : entry true policyS575k15h15 15 15 42286 35399 5 454229 76395 1000000 = true := by
  decide +kernel

private theorem chainS575k15h15_139 : ChainAt true policyS575k15h15 15 15 35399 76395 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 35399) < 76395)

private theorem chainS575k15h15_138 : ChainAt true policyS575k15h15 15 15 42286 76395 1000000 :=
  ChainAt.cons partS575k15h15_138 (chainS575k15h15_139)

private theorem chainS575k15h15_17 : ChainAt true policyS575k15h15 15 15 70559 0 1000000 :=
  ChainAt.split (mid:=76395) (ChainAt.cons partS575k15h15_18 (ChainAt.cons partS575k15h15_19 (ChainAt.cons partS575k15h15_20 (ChainAt.cons partS575k15h15_21 (ChainAt.cons partS575k15h15_22 (ChainAt.cons partS575k15h15_23 (ChainAt.cons partS575k15h15_24 (chainS575k15h15_25)))))))) (ChainAt.cons partS575k15h15_129 (ChainAt.cons partS575k15h15_130 (ChainAt.cons partS575k15h15_131 (ChainAt.cons partS575k15h15_132 (ChainAt.cons partS575k15h15_133 (ChainAt.cons partS575k15h15_134 (ChainAt.cons partS575k15h15_135 (ChainAt.cons partS575k15h15_136 (ChainAt.cons partS575k15h15_137 (chainS575k15h15_138))))))))))

private theorem chainS575k15h15_13 : ChainAt true policyS575k15h15 15 15 72591 0 1000000 :=
  ChainAt.cons partS575k15h15_13 (ChainAt.cons partS575k15h15_14 (ChainAt.cons partS575k15h15_15 (ChainAt.cons partS575k15h15_16 (chainS575k15h15_17))))

private theorem coverS575k15h15 : Covers true policyS575k15h15 15 15 :=
  ChainAt.cons partS575k15h15_0 (ChainAt.cons partS575k15h15_1 (ChainAt.cons partS575k15h15_2 (ChainAt.cons partS575k15h15_3 (ChainAt.cons partS575k15h15_4 (ChainAt.cons partS575k15h15_5 (ChainAt.cons partS575k15h15_6 (ChainAt.cons partS575k15h15_7 (ChainAt.cons partS575k15h15_8 (ChainAt.cons partS575k15h15_9 (ChainAt.cons partS575k15h15_10 (ChainAt.cons partS575k15h15_11 (ChainAt.cons partS575k15h15_12 (chainS575k15h15_13)))))))))))))

theorem rangeS575k15h15 : Section true 575 603 15 15 :=
  section_of (p:=10052) (u:=98914) (P:=36350) coverS575k15h15 tollS575k15h15 gainS575k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
