module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 450 to 456, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL450k15h15 : Mid.Policy := ⟨450, 456, 36, 15, 12038, 103264, false⟩

private theorem gainL450k15h15 : WorstPoint.Gram.checkGain true 14 32940 450 7 = true := by
  decide +kernel

private theorem tollL450k15h15 : WorstPoint.crestToll policyL450k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL450k15h15_1 : entry false policyL450k15h15 15 15 254000 248813 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL450k15h15_3 : entry false policyL450k15h15 15 15 248813 234692 3 1999 0 250000 = true := by
  decide +kernel

private theorem partL450k15h15_4 : entry false policyL450k15h15 15 15 234692 220624 3 5451948253 0 250000 = true := by
  decide +kernel

private theorem partL450k15h15_5 : entry false policyL450k15h15 15 15 220624 213163 3 5251889077 0 250000 = true := by
  decide +kernel

private theorem partL450k15h15_6 : entry false policyL450k15h15 15 15 213163 208771 3 5051856835 0 250000 = true := by
  decide +kernel

private theorem partL450k15h15_7 : entry false policyL450k15h15 15 15 208771 206433 3 5051837711 0 250000 = true := by
  decide +kernel

private theorem partL450k15h15_9 : entry false policyL450k15h15 15 15 206433 195058 3 4851827247 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_10 : entry false policyL450k15h15 15 15 195058 186834 4 4851776467 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_11 : entry false policyL450k15h15 15 15 186834 181282 4 4651738623 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_12 : entry false policyL450k15h15 15 15 181282 175146 4 4651712741 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_13 : entry false policyL450k15h15 15 15 175146 169182 4 4651683669 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_14 : entry false policyL450k15h15 15 15 169182 164849 4 4451654721 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_15 : entry false policyL450k15h15 15 15 164849 161550 4 4451633517 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_16 : entry false policyL450k15h15 15 15 161550 159113 4 4451617183 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_17 : entry false policyL450k15h15 15 15 159113 156674 4 4451605011 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_18 : entry false policyL450k15h15 15 15 156674 154349 4 4451592735 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_19 : entry false policyL450k15h15 15 15 154349 153003 4 4451580943 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_20 : entry false policyL450k15h15 15 15 153003 150579 4 4451574075 0 125000 = true := by
  decide +kernel

private theorem partL450k15h15_22 : entry false policyL450k15h15 15 15 150579 139457 4 4451561633 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_23 : entry false policyL450k15h15 15 15 139457 129203 4 4251503009 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_24 : entry false policyL450k15h15 15 15 129203 121426 4 4251447045 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_25 : entry false policyL450k15h15 15 15 121426 112947 4 4451403301 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_26 : entry false policyL450k15h15 15 15 112947 103845 4 4473353777 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_27 : entry false policyL450k15h15 15 15 103845 96980 4 4271298271 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_28 : entry false policyL450k15h15 15 15 96980 91536 4 4271254937 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_29 : entry false policyL450k15h15 15 15 91536 87461 4 4271219469 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_30 : entry false policyL450k15h15 15 15 87461 84568 4 4273192227 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_31 : entry false policyL450k15h15 15 15 84568 82482 4 4273172497 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_32 : entry false policyL450k15h15 15 15 82482 80763 5 4273158061 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_33 : entry false policyL450k15h15 15 15 80763 79152 5 4273146027 0 62500 = true := by
  decide +kernel

private theorem partL450k15h15_35 : entry false policyL450k15h15 15 15 79152 75048 5 4273134633 0 31250 = true := by
  decide +kernel

private theorem partL450k15h15_36 : entry false policyL450k15h15 15 15 75048 71496 5 4293105089 0 31250 = true := by
  decide +kernel

private theorem partL450k15h15_37 : entry false policyL450k15h15 15 15 71496 68793 5 4293078843 0 31250 = true := by
  decide +kernel

private theorem partL450k15h15_38 : entry false policyL450k15h15 15 15 68793 66456 5 4293058431 0 31250 = true := by
  decide +kernel

private theorem partL450k15h15_39 : entry false policyL450k15h15 15 15 66456 64622 5 4293040457 0 31250 = true := by
  decide +kernel

private theorem partL450k15h15_40 : entry false policyL450k15h15 15 15 64622 63102 5 4293026129 0 31250 = true := by
  decide +kernel

private theorem partL450k15h15_42 : entry false policyL450k15h15 15 15 63102 59902 4 780445790250 0 15625 = true := by
  decide +kernel

private theorem partL450k15h15_43 : entry false policyL450k15h15 15 15 59902 54712 4 794065778060 0 15625 = true := by
  decide +kernel

private theorem partL450k15h15_44 : entry false policyL450k15h15 15 15 54712 46343 4 816371756994 0 15625 = true := by
  decide +kernel

private theorem partL450k15h15_45 : entry false policyL450k15h15 15 15 46343 32956 4 852917719014 0 15625 = true := by
  decide +kernel

private theorem partL450k15h15_46 : entry false policyL450k15h15 15 15 32956 10878 4 912957644108 0 15625 = true := by
  decide +kernel

private theorem partL450k15h15_47 : entry false policyL450k15h15 15 15 10878 0 2 422192 0 15625 = true := by
  decide +kernel

private theorem partL450k15h15_48 : entry false policyL450k15h15 15 15 63102 60156 5 4292981611 15625 31250 = true := by
  decide +kernel

private theorem partL450k15h15_49 : entry false policyL450k15h15 15 15 60156 56398 4 733019684950 15625 31250 = true := by
  decide +kernel

private theorem partL450k15h15_50 : entry false policyL450k15h15 15 15 56398 50477 4 748977667466 15625 31250 = true := by
  decide +kernel

private theorem partL450k15h15_51 : entry false policyL450k15h15 15 15 50477 40993 4 774397637454 15625 31250 = true := by
  decide +kernel

private theorem partL450k15h15_52 : entry false policyL450k15h15 15 15 40993 25778 4 815861581402 15625 31250 = true := by
  decide +kernel

private theorem partL450k15h15_53 : entry false policyL450k15h15 15 15 25778 445 4 573302 15625 31250 = true := by
  decide +kernel

private theorem chainL450k15h15_54 : ChainAt false policyL450k15h15 15 15 445 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 445) < 15625)

private theorem chainL450k15h15_41 : ChainAt false policyL450k15h15 15 15 63102 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL450k15h15_42 (ChainAt.cons partL450k15h15_43 (ChainAt.cons partL450k15h15_44 (ChainAt.cons partL450k15h15_45 (ChainAt.cons partL450k15h15_46 (ChainAt.endAt partL450k15h15_47)))))) (ChainAt.cons partL450k15h15_48 (ChainAt.cons partL450k15h15_49 (ChainAt.cons partL450k15h15_50 (ChainAt.cons partL450k15h15_51 (ChainAt.cons partL450k15h15_52 (ChainAt.cons partL450k15h15_53 (chainL450k15h15_54)))))))

private theorem partL450k15h15_55 : entry false policyL450k15h15 15 15 79152 73453 5 4473082091 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_56 : entry false policyL450k15h15 15 15 73453 68689 5 4493035921 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_57 : entry false policyL450k15h15 15 15 68689 64756 5 4492995537 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_58 : entry false policyL450k15h15 15 15 64756 61541 5 4494960817 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_59 : entry false policyL450k15h15 15 15 61541 58930 5 4494931393 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_60 : entry false policyL450k15h15 15 15 58930 57206 5 4494906733 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_61 : entry false policyL450k15h15 15 15 57206 55659 5 4494890043 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_62 : entry false policyL450k15h15 15 15 55659 53948 4 692445562722 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_63 : entry false policyL450k15h15 15 15 53948 51339 4 699697552738 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_64 : entry false policyL450k15h15 15 15 51339 47195 4 710811536816 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_65 : entry false policyL450k15h15 15 15 47195 40884 4 728601509562 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_66 : entry false policyL450k15h15 15 15 40884 29631 4 706290 31250 62500 = true := by
  decide +kernel

private theorem partL450k15h15_67 : entry false policyL450k15h15 15 15 29631 7800 4 544996 31250 62500 = true := by
  decide +kernel

private theorem chainL450k15h15_68 : ChainAt false policyL450k15h15 15 15 7800 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 7800) < 31250)

private theorem chainL450k15h15_61 : ChainAt false policyL450k15h15 15 15 57206 31250 62500 :=
  ChainAt.cons partL450k15h15_61 (ChainAt.cons partL450k15h15_62 (ChainAt.cons partL450k15h15_63 (ChainAt.cons partL450k15h15_64 (ChainAt.cons partL450k15h15_65 (ChainAt.cons partL450k15h15_66 (ChainAt.cons partL450k15h15_67 (chainL450k15h15_68)))))))

private theorem chainL450k15h15_34 : ChainAt false policyL450k15h15 15 15 79152 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL450k15h15_35 (ChainAt.cons partL450k15h15_36 (ChainAt.cons partL450k15h15_37 (ChainAt.cons partL450k15h15_38 (ChainAt.cons partL450k15h15_39 (ChainAt.cons partL450k15h15_40 (chainL450k15h15_41))))))) (ChainAt.cons partL450k15h15_55 (ChainAt.cons partL450k15h15_56 (ChainAt.cons partL450k15h15_57 (ChainAt.cons partL450k15h15_58 (ChainAt.cons partL450k15h15_59 (ChainAt.cons partL450k15h15_60 (chainL450k15h15_61)))))))

private theorem chainL450k15h15_27 : ChainAt false policyL450k15h15 15 15 103845 0 62500 :=
  ChainAt.cons partL450k15h15_27 (ChainAt.cons partL450k15h15_28 (ChainAt.cons partL450k15h15_29 (ChainAt.cons partL450k15h15_30 (ChainAt.cons partL450k15h15_31 (ChainAt.cons partL450k15h15_32 (ChainAt.cons partL450k15h15_33 (chainL450k15h15_34)))))))

private theorem partL450k15h15_69 : entry false policyL450k15h15 15 15 150579 135643 4 4451521855 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_70 : entry false policyL450k15h15 15 15 135643 119845 4 4451432879 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_71 : entry false policyL450k15h15 15 15 119845 107559 4 4653331795 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_72 : entry false policyL450k15h15 15 15 107559 97506 4 4673246685 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_73 : entry false policyL450k15h15 15 15 97506 90324 4 4673171843 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_74 : entry false policyL450k15h15 15 15 90324 85013 4 4473114683 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_75 : entry false policyL450k15h15 15 15 85013 81071 5 4473070333 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_76 : entry false policyL450k15h15 15 15 81071 78314 5 4673036207 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_77 : entry false policyL450k15h15 15 15 78314 75610 5 4673011401 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_78 : entry false policyL450k15h15 15 15 75610 73489 5 4674986371 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_79 : entry false policyL450k15h15 15 15 73489 71657 5 4674966211 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_80 : entry false policyL450k15h15 15 15 71657 70336 5 4674948395 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_81 : entry false policyL450k15h15 15 15 70336 68569 5 4694935321 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_82 : entry false policyL450k15h15 15 15 68569 67292 5 4694917467 62500 125000 = true := by
  decide +kernel

private theorem partL450k15h15_84 : entry false policyL450k15h15 15 15 67292 61860 5 4494904105 62500 93750 = true := by
  decide +kernel

private theorem partL450k15h15_85 : entry false policyL450k15h15 15 15 61860 57171 5 4494845401 62500 93750 = true := by
  decide +kernel

private theorem partL450k15h15_86 : entry false policyL450k15h15 15 15 57171 53542 5 4494790515 62500 93750 = true := by
  decide +kernel

private theorem partL450k15h15_87 : entry false policyL450k15h15 15 15 53542 50747 5 4494744657 62500 93750 = true := by
  decide +kernel

private theorem partL450k15h15_88 : entry false policyL450k15h15 15 15 50747 47129 4 702344 62500 93750 = true := by
  decide +kernel

private theorem partL450k15h15_89 : entry false policyL450k15h15 15 15 47129 40303 4 649316 62500 93750 = true := by
  decide +kernel

private theorem partL450k15h15_90 : entry false policyL450k15h15 15 15 40303 26199 4 530592 62500 93750 = true := by
  decide +kernel

private theorem chainL450k15h15_91 : ChainAt false policyL450k15h15 15 15 26199 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 26199) < 62500)

private theorem chainL450k15h15_88 : ChainAt false policyL450k15h15 15 15 50747 62500 93750 :=
  ChainAt.cons partL450k15h15_88 (ChainAt.cons partL450k15h15_89 (ChainAt.cons partL450k15h15_90 (chainL450k15h15_91)))

private theorem partL450k15h15_92 : entry false policyL450k15h15 15 15 67292 60112 5 4694798717 93750 125000 = true := by
  decide +kernel

private theorem partL450k15h15_93 : entry false policyL450k15h15 15 15 60112 53762 5 4694694135 93750 125000 = true := by
  decide +kernel

private theorem partL450k15h15_94 : entry false policyL450k15h15 15 15 53762 46390 5 4694578441 93750 125000 = true := by
  decide +kernel

private theorem partL450k15h15_95 : entry false policyL450k15h15 15 15 46390 30899 4 496360854380 93750 125000 = true := by
  decide +kernel

private theorem chainL450k15h15_96 : ChainAt false policyL450k15h15 15 15 30899 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 30899) < 93750)

private theorem chainL450k15h15_83 : ChainAt false policyL450k15h15 15 15 67292 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL450k15h15_84 (ChainAt.cons partL450k15h15_85 (ChainAt.cons partL450k15h15_86 (ChainAt.cons partL450k15h15_87 (chainL450k15h15_88))))) (ChainAt.cons partL450k15h15_92 (ChainAt.cons partL450k15h15_93 (ChainAt.cons partL450k15h15_94 (ChainAt.cons partL450k15h15_95 (chainL450k15h15_96)))))

private theorem chainL450k15h15_74 : ChainAt false policyL450k15h15 15 15 90324 62500 125000 :=
  ChainAt.cons partL450k15h15_74 (ChainAt.cons partL450k15h15_75 (ChainAt.cons partL450k15h15_76 (ChainAt.cons partL450k15h15_77 (ChainAt.cons partL450k15h15_78 (ChainAt.cons partL450k15h15_79 (ChainAt.cons partL450k15h15_80 (ChainAt.cons partL450k15h15_81 (ChainAt.cons partL450k15h15_82 (chainL450k15h15_83)))))))))

private theorem chainL450k15h15_21 : ChainAt false policyL450k15h15 15 15 150579 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL450k15h15_22 (ChainAt.cons partL450k15h15_23 (ChainAt.cons partL450k15h15_24 (ChainAt.cons partL450k15h15_25 (ChainAt.cons partL450k15h15_26 (chainL450k15h15_27)))))) (ChainAt.cons partL450k15h15_69 (ChainAt.cons partL450k15h15_70 (ChainAt.cons partL450k15h15_71 (ChainAt.cons partL450k15h15_72 (ChainAt.cons partL450k15h15_73 (chainL450k15h15_74))))))

private theorem chainL450k15h15_13 : ChainAt false policyL450k15h15 15 15 175146 0 125000 :=
  ChainAt.cons partL450k15h15_13 (ChainAt.cons partL450k15h15_14 (ChainAt.cons partL450k15h15_15 (ChainAt.cons partL450k15h15_16 (ChainAt.cons partL450k15h15_17 (ChainAt.cons partL450k15h15_18 (ChainAt.cons partL450k15h15_19 (ChainAt.cons partL450k15h15_20 (chainL450k15h15_21))))))))

private theorem partL450k15h15_97 : entry false policyL450k15h15 15 15 206433 191808 3 5051798047 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_98 : entry false policyL450k15h15 15 15 191808 178401 4 4851719793 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_99 : entry false policyL450k15h15 15 15 178401 166173 4 4651644179 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_100 : entry false policyL450k15h15 15 15 166173 156063 4 4651571623 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_101 : entry false policyL450k15h15 15 15 156063 148677 4 4651508455 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_102 : entry false policyL450k15h15 15 15 148677 136455 4 4651460207 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_103 : entry false policyL450k15h15 15 15 136455 124395 4 4651375797 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_104 : entry false policyL450k15h15 15 15 124395 115242 4 4853285925 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_105 : entry false policyL450k15h15 15 15 115242 107719 4 4853211889 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_106 : entry false policyL450k15h15 15 15 107719 101111 4 4853146423 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_107 : entry false policyL450k15h15 15 15 101111 95069 4 4875084665 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_108 : entry false policyL450k15h15 15 15 95069 89050 4 4875023815 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_109 : entry false policyL450k15h15 15 15 89050 83623 4 4874957945 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_110 : entry false policyL450k15h15 15 15 83623 76781 5 4874892701 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_111 : entry false policyL450k15h15 15 15 76781 68035 5 4874799317 125000 250000 = true := by
  decide +kernel

private theorem partL450k15h15_112 : entry false policyL450k15h15 15 15 68035 56434 5 4894648561 125000 250000 = true := by
  decide +kernel

private theorem chainL450k15h15_113 : ChainAt false policyL450k15h15 15 15 56434 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 56434) < 125000)

private theorem chainL450k15h15_101 : ChainAt false policyL450k15h15 15 15 156063 125000 250000 :=
  ChainAt.cons partL450k15h15_101 (ChainAt.cons partL450k15h15_102 (ChainAt.cons partL450k15h15_103 (ChainAt.cons partL450k15h15_104 (ChainAt.cons partL450k15h15_105 (ChainAt.cons partL450k15h15_106 (ChainAt.cons partL450k15h15_107 (ChainAt.cons partL450k15h15_108 (ChainAt.cons partL450k15h15_109 (ChainAt.cons partL450k15h15_110 (ChainAt.cons partL450k15h15_111 (ChainAt.cons partL450k15h15_112 (chainL450k15h15_113))))))))))))

private theorem chainL450k15h15_8 : ChainAt false policyL450k15h15 15 15 206433 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL450k15h15_9 (ChainAt.cons partL450k15h15_10 (ChainAt.cons partL450k15h15_11 (ChainAt.cons partL450k15h15_12 (chainL450k15h15_13))))) (ChainAt.cons partL450k15h15_97 (ChainAt.cons partL450k15h15_98 (ChainAt.cons partL450k15h15_99 (ChainAt.cons partL450k15h15_100 (chainL450k15h15_101)))))

private theorem partL450k15h15_114 : entry false policyL450k15h15 15 15 248813 222321 3 1998657 250000 500000 = true := by
  decide +kernel

private theorem partL450k15h15_115 : entry false policyL450k15h15 15 15 222321 202964 4 5453854751 250000 500000 = true := by
  decide +kernel

private theorem partL450k15h15_116 : entry false policyL450k15h15 15 15 202964 190449 4 5251733945 250000 500000 = true := by
  decide +kernel

private theorem partL450k15h15_117 : entry false policyL450k15h15 15 15 190449 183507 4 5051648991 250000 500000 = true := by
  decide +kernel

private theorem partL450k15h15_118 : entry false policyL450k15h15 15 15 183507 174368 4 5051599139 250000 500000 = true := by
  decide +kernel

private theorem partL450k15h15_119 : entry false policyL450k15h15 15 15 174368 158773 4 4851529601 250000 500000 = true := by
  decide +kernel

private theorem partL450k15h15_120 : entry false policyL450k15h15 15 15 158773 139070 4 4851398879 250000 500000 = true := by
  decide +kernel

private theorem partL450k15h15_121 : entry false policyL450k15h15 15 15 139070 124135 4 1194291 250000 500000 = true := by
  decide +kernel

private theorem partL450k15h15_122 : entry false policyL450k15h15 15 15 124135 105990 4 990965 250000 500000 = true := by
  decide +kernel

private theorem chainL450k15h15_123 : ChainAt false policyL450k15h15 15 15 105990 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 105990) < 250000)

private theorem chainL450k15h15_2 : ChainAt false policyL450k15h15 15 15 248813 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL450k15h15_3 (ChainAt.cons partL450k15h15_4 (ChainAt.cons partL450k15h15_5 (ChainAt.cons partL450k15h15_6 (ChainAt.cons partL450k15h15_7 (chainL450k15h15_8)))))) (ChainAt.cons partL450k15h15_114 (ChainAt.cons partL450k15h15_115 (ChainAt.cons partL450k15h15_116 (ChainAt.cons partL450k15h15_117 (ChainAt.cons partL450k15h15_118 (ChainAt.cons partL450k15h15_119 (ChainAt.cons partL450k15h15_120 (ChainAt.cons partL450k15h15_121 (ChainAt.cons partL450k15h15_122 (chainL450k15h15_123))))))))))

private theorem partL450k15h15_124 : entry false policyL450k15h15 15 15 254000 227478 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL450k15h15_125 : entry false policyL450k15h15 15 15 227478 194542 4 1804781 500000 1000000 = true := by
  decide +kernel

private theorem partL450k15h15_126 : entry false policyL450k15h15 15 15 194542 152106 4 1340669 500000 1000000 = true := by
  decide +kernel

private theorem chainL450k15h15_127 : ChainAt false policyL450k15h15 15 15 152106 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 152106) < 500000)

private theorem chainL450k15h15_0 : ChainAt false policyL450k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL450k15h15_1 (chainL450k15h15_2)) (ChainAt.cons partL450k15h15_124 (ChainAt.cons partL450k15h15_125 (ChainAt.cons partL450k15h15_126 (chainL450k15h15_127))))

private theorem coverL450k15h15 : Covers false policyL450k15h15 15 15 :=
  chainL450k15h15_0

theorem rangeL450k15h15 : Section 450 456 15 15 :=
  section_of (N:=450) (M:=456) (k:=15) (H:=15) (p:=12038) (u:=103264) (P:=32940) coverL450k15h15 tollL450k15h15 gainL450k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
