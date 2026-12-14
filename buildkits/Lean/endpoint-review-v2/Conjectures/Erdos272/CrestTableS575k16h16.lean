module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 589, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k16h16 : Mid.Policy := ⟨575, 589, 8, 5, 10310, 100419, false⟩

private theorem gainS575k16h16 : WorstPoint.Gram.checkGain true 16 39172 575 15 = true := by
  decide +kernel

private theorem tollS575k16h16 : WorstPoint.crestToll policyS575k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k16h16_0 : entry true policyS575k16h16 16 16 254000 156870 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_1 : entry true policyS575k16h16 16 16 156870 136004 4 1587785 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_2 : entry true policyS575k16h16 16 16 136004 124675 4 1478661 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_3 : entry true policyS575k16h16 16 16 124675 114085 4 1415885 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_4 : entry true policyS575k16h16 16 16 114085 105055 4 1354571 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_5 : entry true policyS575k16h16 16 16 105055 98766 4 1299999 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_6 : entry true policyS575k16h16 16 16 98766 94465 4 1260595 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_7 : entry true policyS575k16h16 16 16 94465 91566 4 1232919 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_8 : entry true policyS575k16h16 16 16 91566 89794 4 1213907 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_9 : entry true policyS575k16h16 16 16 89794 88512 4 1202137 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_10 : entry true policyS575k16h16 16 16 88512 87733 4 1193551 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_11 : entry true policyS575k16h16 16 16 87733 87266 4 1188303 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_12 : entry true policyS575k16h16 16 16 87266 86912 4 1185145 0 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_14 : entry true policyS575k16h16 16 16 86912 81426 4 1182745 0 96159 = true := by
  decide +kernel

private theorem partS575k16h16_15 : entry true policyS575k16h16 16 16 81426 78388 4 1144921 0 96159 = true := by
  decide +kernel

private theorem partS575k16h16_16 : entry true policyS575k16h16 16 16 78388 76827 4 1123427 0 96159 = true := by
  decide +kernel

private theorem partS575k16h16_17 : entry true policyS575k16h16 16 16 76827 76069 4 1112219 0 96159 = true := by
  decide +kernel

private theorem partS575k16h16_18 : entry true policyS575k16h16 16 16 76069 75628 4 1106737 0 96159 = true := by
  decide +kernel

private theorem partS575k16h16_20 : entry true policyS575k16h16 16 16 75628 72719 4 1103533 0 48079 = true := by
  decide +kernel

private theorem partS575k16h16_21 : entry true policyS575k16h16 16 16 72719 71170 4 1082171 0 48079 = true := by
  decide +kernel

private theorem partS575k16h16_22 : entry true policyS575k16h16 16 16 71170 70347 4 1070621 0 48079 = true := by
  decide +kernel

private theorem partS575k16h16_23 : entry true policyS575k16h16 16 16 70347 69917 4 1064433 0 48079 = true := by
  decide +kernel

private theorem partS575k16h16_25 : entry true policyS575k16h16 16 16 69917 68203 4 1061185 0 24039 = true := by
  decide +kernel

private theorem partS575k16h16_26 : entry true policyS575k16h16 16 16 68203 66651 4 788141836280 0 24039 = true := by
  decide +kernel

private theorem partS575k16h16_27 : entry true policyS575k16h16 16 16 66651 64335 4 794763830948 0 24039 = true := by
  decide +kernel

private theorem partS575k16h16_28 : entry true policyS575k16h16 16 16 64335 60833 4 804687822770 0 24039 = true := by
  decide +kernel

private theorem partS575k16h16_29 : entry true policyS575k16h16 16 16 60833 55455 4 819795809878 0 24039 = true := by
  decide +kernel

private theorem partS575k16h16_30 : entry true policyS575k16h16 16 16 55455 47313 4 843239788704 0 24039 = true := by
  decide +kernel

private theorem partS575k16h16_31 : entry true policyS575k16h16 16 16 47313 34741 4 879317752890 0 24039 = true := by
  decide +kernel

private theorem partS575k16h16_32 : entry true policyS575k16h16 16 16 34741 15007 4 936503685570 0 24039 = true := by
  decide +kernel

private theorem partS575k16h16_33 : entry true policyS575k16h16 16 16 15007 0 2 493524 0 24039 = true := by
  decide +kernel

private theorem chainS575k16h16_27 : ChainAt true policyS575k16h16 16 16 66651 0 24039 :=
  ChainAt.cons partS575k16h16_27 (ChainAt.cons partS575k16h16_28 (ChainAt.cons partS575k16h16_29 (ChainAt.cons partS575k16h16_30 (ChainAt.cons partS575k16h16_31 (ChainAt.cons partS575k16h16_32 (ChainAt.endAt partS575k16h16_33))))))

private theorem partS575k16h16_34 : entry true policyS575k16h16 16 16 69917 68654 4 1015267 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_35 : entry true policyS575k16h16 16 16 68654 67953 4 1004723 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_36 : entry true policyS575k16h16 16 16 67953 67576 4 998821 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_37 : entry true policyS575k16h16 16 16 67576 67287 4 698781694412 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_38 : entry true policyS575k16h16 16 16 67287 66884 4 699997693174 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_39 : entry true policyS575k16h16 16 16 66884 66297 4 701691691438 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_40 : entry true policyS575k16h16 16 16 66297 65384 4 704163688892 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_41 : entry true policyS575k16h16 16 16 65384 64040 4 708015684884 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_42 : entry true policyS575k16h16 16 16 64040 62067 4 713699678874 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_43 : entry true policyS575k16h16 16 16 62067 59073 4 722075669806 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_44 : entry true policyS575k16h16 16 16 59073 54578 4 734855655446 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_45 : entry true policyS575k16h16 16 16 54578 47795 4 754209632384 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_46 : entry true policyS575k16h16 16 16 47795 37424 4 783803593494 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_47 : entry true policyS575k16h16 16 16 37424 21173 4 690950 24039 48079 = true := by
  decide +kernel

private theorem partS575k16h16_48 : entry true policyS575k16h16 16 16 21173 0 3 437292 24039 48079 = true := by
  decide +kernel

private theorem chainS575k16h16_36 : ChainAt true policyS575k16h16 16 16 67953 24039 48079 :=
  ChainAt.cons partS575k16h16_36 (ChainAt.cons partS575k16h16_37 (ChainAt.cons partS575k16h16_38 (ChainAt.cons partS575k16h16_39 (ChainAt.cons partS575k16h16_40 (ChainAt.cons partS575k16h16_41 (ChainAt.cons partS575k16h16_42 (ChainAt.cons partS575k16h16_43 (ChainAt.cons partS575k16h16_44 (ChainAt.cons partS575k16h16_45 (ChainAt.cons partS575k16h16_46 (ChainAt.cons partS575k16h16_47 (ChainAt.endAt partS575k16h16_48))))))))))))

private theorem chainS575k16h16_24 : ChainAt true policyS575k16h16 16 16 69917 0 48079 :=
  ChainAt.split (mid:=24039) (ChainAt.cons partS575k16h16_25 (ChainAt.cons partS575k16h16_26 (chainS575k16h16_27))) (ChainAt.cons partS575k16h16_34 (ChainAt.cons partS575k16h16_35 (chainS575k16h16_36)))

private theorem partS575k16h16_49 : entry true policyS575k16h16 16 16 75628 73436 4 1013269 48079 96159 = true := by
  decide +kernel

private theorem partS575k16h16_50 : entry true policyS575k16h16 16 16 73436 72233 4 993869 48079 96159 = true := by
  decide +kernel

private theorem partS575k16h16_51 : entry true policyS575k16h16 16 16 72233 71575 4 983039 48079 96159 = true := by
  decide +kernel

private theorem partS575k16h16_52 : entry true policyS575k16h16 16 16 71575 71253 4 977061 48079 96159 = true := by
  decide +kernel

private theorem partS575k16h16_54 : entry true policyS575k16h16 16 16 71253 69605 4 974119 48079 72119 = true := by
  decide +kernel

private theorem partS575k16h16_55 : entry true policyS575k16h16 16 16 69605 68663 4 958911 48079 72119 = true := by
  decide +kernel

private theorem partS575k16h16_56 : entry true policyS575k16h16 16 16 68663 68139 4 950095 48079 72119 = true := by
  decide +kernel

private theorem partS575k16h16_57 : entry true policyS575k16h16 16 16 68139 67817 4 945151 48079 72119 = true := by
  decide +kernel

private theorem partS575k16h16_59 : entry true policyS575k16h16 16 16 67817 66388 4 606817548914 48079 60099 = true := by
  decide +kernel

private theorem partS575k16h16_60 : entry true policyS575k16h16 16 16 66388 64188 4 612745541160 48079 60099 = true := by
  decide +kernel

private theorem partS575k16h16_61 : entry true policyS575k16h16 16 16 64188 60879 4 621905528804 48079 60099 = true := by
  decide +kernel

private theorem partS575k16h16_62 : entry true policyS575k16h16 16 16 60879 55760 4 635769509180 48079 60099 = true := by
  decide +kernel

private theorem partS575k16h16_63 : entry true policyS575k16h16 16 16 55760 47815 4 657415475954 48079 60099 = true := by
  decide +kernel

private theorem partS575k16h16_64 : entry true policyS575k16h16 16 16 47815 35321 4 691513415404 48079 60099 = true := by
  decide +kernel

private theorem partS575k16h16_65 : entry true policyS575k16h16 16 16 35321 14775 4 746449281720 48079 60099 = true := by
  decide +kernel

private theorem chainS575k16h16_66 : ChainAt true policyS575k16h16 16 16 14775 48079 60099 :=
  ChainAt.close (by decide +kernel : min 60099 (Maple.exteriorCost 14775) < 48079)

private theorem partS575k16h16_67 : entry true policyS575k16h16 16 16 67817 66667 4 910303 60099 72119 = true := by
  decide +kernel

private theorem partS575k16h16_68 : entry true policyS575k16h16 16 16 66667 65338 4 566465464982 60099 72119 = true := by
  decide +kernel

private theorem partS575k16h16_69 : entry true policyS575k16h16 16 16 65338 63258 4 571953456624 60099 72119 = true := by
  decide +kernel

private theorem partS575k16h16_70 : entry true policyS575k16h16 16 16 63258 60101 4 580573443052 60099 72119 = true := by
  decide +kernel

private theorem partS575k16h16_71 : entry true policyS575k16h16 16 16 60101 55210 4 593733421196 60099 72119 = true := by
  decide +kernel

private theorem partS575k16h16_72 : entry true policyS575k16h16 16 16 55210 47561 4 614301383776 60099 72119 = true := by
  decide +kernel

private theorem partS575k16h16_73 : entry true policyS575k16h16 16 16 47561 35400 4 646923313430 60099 72119 = true := by
  decide +kernel

private theorem partS575k16h16_74 : entry true policyS575k16h16 16 16 35400 13947 4 440024 60099 72119 = true := by
  decide +kernel

private theorem chainS575k16h16_75 : ChainAt true policyS575k16h16 16 16 13947 60099 72119 :=
  ChainAt.close (by decide +kernel : min 72119 (Maple.exteriorCost 13947) < 60099)

private theorem chainS575k16h16_58 : ChainAt true policyS575k16h16 16 16 67817 48079 72119 :=
  ChainAt.split (mid:=60099) (ChainAt.cons partS575k16h16_59 (ChainAt.cons partS575k16h16_60 (ChainAt.cons partS575k16h16_61 (ChainAt.cons partS575k16h16_62 (ChainAt.cons partS575k16h16_63 (ChainAt.cons partS575k16h16_64 (ChainAt.cons partS575k16h16_65 (chainS575k16h16_66)))))))) (ChainAt.cons partS575k16h16_67 (ChainAt.cons partS575k16h16_68 (ChainAt.cons partS575k16h16_69 (ChainAt.cons partS575k16h16_70 (ChainAt.cons partS575k16h16_71 (ChainAt.cons partS575k16h16_72 (ChainAt.cons partS575k16h16_73 (ChainAt.cons partS575k16h16_74 (chainS575k16h16_75)))))))))

private theorem chainS575k16h16_56 : ChainAt true policyS575k16h16 16 16 68663 48079 72119 :=
  ChainAt.cons partS575k16h16_56 (ChainAt.cons partS575k16h16_57 (chainS575k16h16_58))

private theorem partS575k16h16_76 : entry true policyS575k16h16 16 16 71253 69418 4 911883 72119 96159 = true := by
  decide +kernel

private theorem partS575k16h16_77 : entry true policyS575k16h16 16 16 69418 68345 4 892425 72119 96159 = true := by
  decide +kernel

private theorem partS575k16h16_78 : entry true policyS575k16h16 16 16 68345 67692 4 880807 72119 96159 = true := by
  decide +kernel

private theorem partS575k16h16_79 : entry true policyS575k16h16 16 16 67692 67271 4 873645 72119 96159 = true := by
  decide +kernel

private theorem partS575k16h16_80 : entry true policyS575k16h16 16 16 67271 67026 4 868991 72119 96159 = true := by
  decide +kernel

private theorem partS575k16h16_82 : entry true policyS575k16h16 16 16 67026 65660 5 866269 72119 84139 = true := by
  decide +kernel

private theorem partS575k16h16_83 : entry true policyS575k16h16 16 16 65660 64356 4 525725376618 72119 84139 = true := by
  decide +kernel

private theorem partS575k16h16_84 : entry true policyS575k16h16 16 16 64356 62351 4 531085366982 72119 84139 = true := by
  decide +kernel

private theorem partS575k16h16_85 : entry true policyS575k16h16 16 16 62351 59224 4 539357351536 72119 84139 = true := by
  decide +kernel

private theorem partS575k16h16_86 : entry true policyS575k16h16 16 16 59224 54342 4 552329325726 72119 84139 = true := by
  decide +kernel

private theorem partS575k16h16_87 : entry true policyS575k16h16 16 16 54342 46611 4 572759280262 72119 84139 = true := by
  decide +kernel

private theorem partS575k16h16_88 : entry true policyS575k16h16 16 16 46611 33951 4 605565188776 72119 84139 = true := by
  decide +kernel

private theorem chainS575k16h16_89 : ChainAt true policyS575k16h16 16 16 33951 72119 84139 :=
  ChainAt.close (by decide +kernel : min 84139 (Maple.exteriorCost 33951) < 72119)

private theorem partS575k16h16_90 : entry true policyS575k16h16 16 16 67026 64819 5 825717 84139 96159 = true := by
  decide +kernel

private theorem partS575k16h16_91 : entry true policyS575k16h16 16 16 64819 62844 5 798137 84139 96159 = true := by
  decide +kernel

private theorem partS575k16h16_92 : entry true policyS575k16h16 16 16 62844 60338 4 492595264974 84139 96159 = true := by
  decide +kernel

private theorem partS575k16h16_93 : entry true policyS575k16h16 16 16 60338 56424 4 502905240920 84139 96159 = true := by
  decide +kernel

private theorem partS575k16h16_94 : entry true policyS575k16h16 16 16 56424 50120 4 519119198834 84139 96159 = true := by
  decide +kernel

private theorem partS575k16h16_95 : entry true policyS575k16h16 16 16 50120 39642 4 545523113702 84139 96159 = true := by
  decide +kernel

private theorem chainS575k16h16_96 : ChainAt true policyS575k16h16 16 16 39642 84139 96159 :=
  ChainAt.close (by decide +kernel : min 96159 (Maple.exteriorCost 39642) < 84139)

private theorem chainS575k16h16_81 : ChainAt true policyS575k16h16 16 16 67026 72119 96159 :=
  ChainAt.split (mid:=84139) (ChainAt.cons partS575k16h16_82 (ChainAt.cons partS575k16h16_83 (ChainAt.cons partS575k16h16_84 (ChainAt.cons partS575k16h16_85 (ChainAt.cons partS575k16h16_86 (ChainAt.cons partS575k16h16_87 (ChainAt.cons partS575k16h16_88 (chainS575k16h16_89)))))))) (ChainAt.cons partS575k16h16_90 (ChainAt.cons partS575k16h16_91 (ChainAt.cons partS575k16h16_92 (ChainAt.cons partS575k16h16_93 (ChainAt.cons partS575k16h16_94 (ChainAt.cons partS575k16h16_95 (chainS575k16h16_96)))))))

private theorem chainS575k16h16_78 : ChainAt true policyS575k16h16 16 16 68345 72119 96159 :=
  ChainAt.cons partS575k16h16_78 (ChainAt.cons partS575k16h16_79 (ChainAt.cons partS575k16h16_80 (chainS575k16h16_81)))

private theorem chainS575k16h16_53 : ChainAt true policyS575k16h16 16 16 71253 48079 96159 :=
  ChainAt.split (mid:=72119) (ChainAt.cons partS575k16h16_54 (ChainAt.cons partS575k16h16_55 (chainS575k16h16_56))) (ChainAt.cons partS575k16h16_76 (ChainAt.cons partS575k16h16_77 (chainS575k16h16_78)))

private theorem chainS575k16h16_19 : ChainAt true policyS575k16h16 16 16 75628 0 96159 :=
  ChainAt.split (mid:=48079) (ChainAt.cons partS575k16h16_20 (ChainAt.cons partS575k16h16_21 (ChainAt.cons partS575k16h16_22 (ChainAt.cons partS575k16h16_23 (chainS575k16h16_24))))) (ChainAt.cons partS575k16h16_49 (ChainAt.cons partS575k16h16_50 (ChainAt.cons partS575k16h16_51 (ChainAt.cons partS575k16h16_52 (chainS575k16h16_53)))))

private theorem partS575k16h16_97 : entry true policyS575k16h16 16 16 86912 82616 4 1007191 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_98 : entry true policyS575k16h16 16 16 82616 79242 4 963665 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_99 : entry true policyS575k16h16 16 16 79242 76804 4 927667 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_100 : entry true policyS575k16h16 16 16 76804 74962 4 900513 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_101 : entry true policyS575k16h16 16 16 74962 73587 4 879281 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_102 : entry true policyS575k16h16 16 16 73587 72497 4 862993 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_103 : entry true policyS575k16h16 16 16 72497 71655 4 849791 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_104 : entry true policyS575k16h16 16 16 71655 71054 4 839409 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_105 : entry true policyS575k16h16 16 16 71054 70595 4 831895 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_106 : entry true policyS575k16h16 16 16 70595 70220 4 826095 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_107 : entry true policyS575k16h16 16 16 70220 69806 5 821317 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_108 : entry true policyS575k16h16 16 16 69806 69375 5 815999 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_109 : entry true policyS575k16h16 16 16 69375 68943 5 810415 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_110 : entry true policyS575k16h16 16 16 68943 68447 5 804765 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_111 : entry true policyS575k16h16 16 16 68447 67914 5 798213 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_112 : entry true policyS575k16h16 16 16 67914 67318 5 791093 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_113 : entry true policyS575k16h16 16 16 67318 66674 5 783029 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_114 : entry true policyS575k16h16 16 16 66674 66027 5 774189 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_115 : entry true policyS575k16h16 16 16 66027 65235 5 765169 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_116 : entry true policyS575k16h16 16 16 65235 64347 5 753929 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_117 : entry true policyS575k16h16 16 16 64347 63384 5 741051 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_118 : entry true policyS575k16h16 16 16 63384 62199 5 726733 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_119 : entry true policyS575k16h16 16 16 62199 60740 5 708567 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_120 : entry true policyS575k16h16 16 16 60740 58954 5 685273 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_121 : entry true policyS575k16h16 16 16 58954 56815 5 655153 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_122 : entry true policyS575k16h16 16 16 56815 53428 4 616250 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_123 : entry true policyS575k16h16 16 16 53428 46190 4 486893032810 96159 1000000 = true := by
  decide +kernel

private theorem partS575k16h16_124 : entry true policyS575k16h16 16 16 46190 26933 4 517236795250 96159 1000000 = true := by
  decide +kernel

private theorem chainS575k16h16_125 : ChainAt true policyS575k16h16 16 16 26933 96159 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 26933) < 96159)

private theorem chainS575k16h16_124 : ChainAt true policyS575k16h16 16 16 46190 96159 1000000 :=
  ChainAt.cons partS575k16h16_124 (chainS575k16h16_125)

private theorem chainS575k16h16_110 : ChainAt true policyS575k16h16 16 16 68943 96159 1000000 :=
  ChainAt.cons partS575k16h16_110 (ChainAt.cons partS575k16h16_111 (ChainAt.cons partS575k16h16_112 (ChainAt.cons partS575k16h16_113 (ChainAt.cons partS575k16h16_114 (ChainAt.cons partS575k16h16_115 (ChainAt.cons partS575k16h16_116 (ChainAt.cons partS575k16h16_117 (ChainAt.cons partS575k16h16_118 (ChainAt.cons partS575k16h16_119 (ChainAt.cons partS575k16h16_120 (ChainAt.cons partS575k16h16_121 (ChainAt.cons partS575k16h16_122 (ChainAt.cons partS575k16h16_123 (chainS575k16h16_124))))))))))))))

private theorem chainS575k16h16_13 : ChainAt true policyS575k16h16 16 16 86912 0 1000000 :=
  ChainAt.split (mid:=96159) (ChainAt.cons partS575k16h16_14 (ChainAt.cons partS575k16h16_15 (ChainAt.cons partS575k16h16_16 (ChainAt.cons partS575k16h16_17 (ChainAt.cons partS575k16h16_18 (chainS575k16h16_19)))))) (ChainAt.cons partS575k16h16_97 (ChainAt.cons partS575k16h16_98 (ChainAt.cons partS575k16h16_99 (ChainAt.cons partS575k16h16_100 (ChainAt.cons partS575k16h16_101 (ChainAt.cons partS575k16h16_102 (ChainAt.cons partS575k16h16_103 (ChainAt.cons partS575k16h16_104 (ChainAt.cons partS575k16h16_105 (ChainAt.cons partS575k16h16_106 (ChainAt.cons partS575k16h16_107 (ChainAt.cons partS575k16h16_108 (ChainAt.cons partS575k16h16_109 (chainS575k16h16_110))))))))))))))

private theorem coverS575k16h16 : Covers true policyS575k16h16 16 16 :=
  ChainAt.cons partS575k16h16_0 (ChainAt.cons partS575k16h16_1 (ChainAt.cons partS575k16h16_2 (ChainAt.cons partS575k16h16_3 (ChainAt.cons partS575k16h16_4 (ChainAt.cons partS575k16h16_5 (ChainAt.cons partS575k16h16_6 (ChainAt.cons partS575k16h16_7 (ChainAt.cons partS575k16h16_8 (ChainAt.cons partS575k16h16_9 (ChainAt.cons partS575k16h16_10 (ChainAt.cons partS575k16h16_11 (ChainAt.cons partS575k16h16_12 (chainS575k16h16_13)))))))))))))

theorem rangeS575k16h16 : Section true 575 589 16 16 :=
  section_of (p:=10310) (u:=100419) (P:=39172) coverS575k16h16 tollS575k16h16 gainS575k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
