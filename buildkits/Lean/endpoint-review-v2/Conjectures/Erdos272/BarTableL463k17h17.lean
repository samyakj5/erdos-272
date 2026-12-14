module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 463 to 474, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL463k17h17 : Mid.Policy := ⟨463, 474, 36, 17, 12706, 105721, false⟩

private theorem gainL463k17h17 : WorstPoint.Gram.checkGain true 16 38842 463 12 = true := by
  decide +kernel

private theorem tollL463k17h17 : WorstPoint.crestToll policyL463k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL463k17h17_1 : entry false policyL463k17h17 17 17 254000 243532 4 6054006055 0 500000 = true := by
  decide +kernel

private theorem partL463k17h17_2 : entry false policyL463k17h17 17 17 243532 241759 4 6055985015 0 500000 = true := by
  decide +kernel

private theorem partL463k17h17_4 : entry false policyL463k17h17 17 17 241759 226742 4 5855977615 0 250000 = true := by
  decide +kernel

private theorem partL463k17h17_5 : entry false policyL463k17h17 17 17 226742 216297 4 5651915349 0 250000 = true := by
  decide +kernel

private theorem partL463k17h17_6 : entry false policyL463k17h17 17 17 216297 211140 4 5453870763 0 250000 = true := by
  decide +kernel

private theorem partL463k17h17_7 : entry false policyL463k17h17 17 17 211140 208135 4 5453848453 0 250000 = true := by
  decide +kernel

private theorem partL463k17h17_9 : entry false policyL463k17h17 17 17 208135 197321 4 5251835125 0 125000 = true := by
  decide +kernel

private theorem partL463k17h17_10 : entry false policyL463k17h17 17 17 197321 189531 4 5251787085 0 125000 = true := by
  decide +kernel

private theorem partL463k17h17_11 : entry false policyL463k17h17 17 17 189531 184308 4 5051751459 0 125000 = true := by
  decide +kernel

private theorem partL463k17h17_12 : entry false policyL463k17h17 17 17 184308 178606 4 5053727299 0 125000 = true := by
  decide +kernel

private theorem partL463k17h17_13 : entry false policyL463k17h17 17 17 178606 175463 4 4851700325 0 125000 = true := by
  decide +kernel

private theorem partL463k17h17_14 : entry false policyL463k17h17 17 17 175463 171882 4 4851685385 0 125000 = true := by
  decide +kernel

private theorem partL463k17h17_15 : entry false policyL463k17h17 17 17 171882 169993 4 4851668199 0 125000 = true := by
  decide +kernel

private theorem partL463k17h17_16 : entry false policyL463k17h17 17 17 169993 167359 4 4851659061 0 125000 = true := by
  decide +kernel

private theorem partL463k17h17_18 : entry false policyL463k17h17 17 17 167359 158140 4 4651646033 0 62500 = true := by
  decide +kernel

private theorem partL463k17h17_19 : entry false policyL463k17h17 17 17 158140 150631 4 4651600325 0 62500 = true := by
  decide +kernel

private theorem partL463k17h17_20 : entry false policyL463k17h17 17 17 150631 145105 4 4651562101 0 62500 = true := by
  decide +kernel

private theorem partL463k17h17_21 : entry false policyL463k17h17 17 17 145105 141033 4 4653533361 0 62500 = true := by
  decide +kernel

private theorem partL463k17h17_22 : entry false policyL463k17h17 17 17 141033 137499 5 4653511829 0 62500 = true := by
  decide +kernel

private theorem partL463k17h17_23 : entry false policyL463k17h17 17 17 137499 135626 5 4653492889 0 62500 = true := by
  decide +kernel

private theorem partL463k17h17_24 : entry false policyL463k17h17 17 17 135626 132925 5 4653482751 0 62500 = true := by
  decide +kernel

private theorem partL463k17h17_25 : entry false policyL463k17h17 17 17 132925 131362 5 4653468009 0 62500 = true := by
  decide +kernel

private theorem partL463k17h17_27 : entry false policyL463k17h17 17 17 131362 124711 5 4673459429 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_28 : entry false policyL463k17h17 17 17 124711 119400 5 4673422251 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_29 : entry false policyL463k17h17 17 17 119400 113790 5 4673391847 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_30 : entry false policyL463k17h17 17 17 113790 109070 5 4673358985 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_31 : entry false policyL463k17h17 17 17 109070 102526 5 536087862116 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_32 : entry false policyL463k17h17 17 17 102526 92928 5 560803846590 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_33 : entry false policyL463k17h17 17 17 92928 79860 4 647309871672 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_34 : entry false policyL463k17h17 17 17 79860 61542 4 699763835144 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_35 : entry false policyL463k17h17 17 17 61542 37490 4 775735773042 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_36 : entry false policyL463k17h17 17 17 37490 5647 4 880387659880 0 31250 = true := by
  decide +kernel

private theorem partL463k17h17_37 : entry false policyL463k17h17 17 17 5647 0 2 305588 0 31250 = true := by
  decide +kernel

private theorem chainL463k17h17_27 : ChainAt false policyL463k17h17 17 17 131362 0 31250 :=
  ChainAt.cons partL463k17h17_27 (ChainAt.cons partL463k17h17_28 (ChainAt.cons partL463k17h17_29 (ChainAt.cons partL463k17h17_30 (ChainAt.cons partL463k17h17_31 (ChainAt.cons partL463k17h17_32 (ChainAt.cons partL463k17h17_33 (ChainAt.cons partL463k17h17_34 (ChainAt.cons partL463k17h17_35 (ChainAt.cons partL463k17h17_36 (ChainAt.endAt partL463k17h17_37))))))))))

private theorem partL463k17h17_38 : entry false policyL463k17h17 17 17 131362 121902 5 4873434615 31250 62500 = true := by
  decide +kernel

private theorem partL463k17h17_39 : entry false policyL463k17h17 17 17 121902 113572 5 4875377879 31250 62500 = true := by
  decide +kernel

private theorem partL463k17h17_40 : entry false policyL463k17h17 17 17 113572 106948 5 4875325795 31250 62500 = true := by
  decide +kernel

private theorem partL463k17h17_41 : entry false policyL463k17h17 17 17 106948 100110 5 428773706676 31250 62500 = true := by
  decide +kernel

private theorem partL463k17h17_42 : entry false policyL463k17h17 17 17 100110 90146 5 454315686146 31250 62500 = true := by
  decide +kernel

private theorem partL463k17h17_43 : entry false policyL463k17h17 17 17 90146 76503 5 492091653320 31250 62500 = true := by
  decide +kernel

private theorem partL463k17h17_44 : entry false policyL463k17h17 17 17 76503 58615 5 544949601364 31250 62500 = true := by
  decide +kernel

private theorem partL463k17h17_45 : entry false policyL463k17h17 17 17 58615 35528 5 616407515620 31250 62500 = true := by
  decide +kernel

private theorem partL463k17h17_46 : entry false policyL463k17h17 17 17 35528 4477 4 635264 31250 62500 = true := by
  decide +kernel

private theorem chainL463k17h17_47 : ChainAt false policyL463k17h17 17 17 4477 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 4477) < 31250)

private theorem chainL463k17h17_38 : ChainAt false policyL463k17h17 17 17 131362 31250 62500 :=
  ChainAt.cons partL463k17h17_38 (ChainAt.cons partL463k17h17_39 (ChainAt.cons partL463k17h17_40 (ChainAt.cons partL463k17h17_41 (ChainAt.cons partL463k17h17_42 (ChainAt.cons partL463k17h17_43 (ChainAt.cons partL463k17h17_44 (ChainAt.cons partL463k17h17_45 (ChainAt.cons partL463k17h17_46 (chainL463k17h17_47)))))))))

private theorem chainL463k17h17_26 : ChainAt false policyL463k17h17 17 17 131362 0 62500 :=
  ChainAt.split (mid:=31250) (chainL463k17h17_27) (chainL463k17h17_38)

private theorem partL463k17h17_48 : entry false policyL463k17h17 17 17 167359 153880 4 4853615857 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_49 : entry false policyL463k17h17 17 17 153880 144481 4 4853541163 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_50 : entry false policyL463k17h17 17 17 144481 138136 4 4853486639 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_51 : entry false policyL463k17h17 17 17 138136 130650 5 4853448551 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_52 : entry false policyL463k17h17 17 17 130650 123085 5 4873402165 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_53 : entry false policyL463k17h17 17 17 123085 116591 5 4873353473 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_54 : entry false policyL463k17h17 17 17 116591 111366 5 4875310071 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_55 : entry false policyL463k17h17 17 17 111366 107498 5 4875273947 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_56 : entry false policyL463k17h17 17 17 107498 104354 5 4875246449 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_57 : entry false policyL463k17h17 17 17 104354 101370 5 4875223585 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_58 : entry false policyL463k17h17 17 17 101370 98993 5 4875201433 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_59 : entry false policyL463k17h17 17 17 98993 96798 5 344257522834 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_60 : entry false policyL463k17h17 17 17 96798 93875 5 352419514114 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_61 : entry false policyL463k17h17 17 17 93875 90229 5 363335502110 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_62 : entry false policyL463k17h17 17 17 90229 85214 5 377029486462 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_63 : entry false policyL463k17h17 17 17 85214 78868 5 396013463590 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_64 : entry false policyL463k17h17 17 17 78868 71120 5 420281432048 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_65 : entry false policyL463k17h17 17 17 71120 60655 5 938422 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_66 : entry false policyL463k17h17 17 17 60655 45687 5 827214 62500 125000 = true := by
  decide +kernel

private theorem partL463k17h17_67 : entry false policyL463k17h17 17 17 45687 19957 5 626606 62500 125000 = true := by
  decide +kernel

private theorem chainL463k17h17_68 : ChainAt false policyL463k17h17 17 17 19957 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 19957) < 62500)

private theorem chainL463k17h17_57 : ChainAt false policyL463k17h17 17 17 104354 62500 125000 :=
  ChainAt.cons partL463k17h17_57 (ChainAt.cons partL463k17h17_58 (ChainAt.cons partL463k17h17_59 (ChainAt.cons partL463k17h17_60 (ChainAt.cons partL463k17h17_61 (ChainAt.cons partL463k17h17_62 (ChainAt.cons partL463k17h17_63 (ChainAt.cons partL463k17h17_64 (ChainAt.cons partL463k17h17_65 (ChainAt.cons partL463k17h17_66 (ChainAt.cons partL463k17h17_67 (chainL463k17h17_68)))))))))))

private theorem chainL463k17h17_17 : ChainAt false policyL463k17h17 17 17 167359 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL463k17h17_18 (ChainAt.cons partL463k17h17_19 (ChainAt.cons partL463k17h17_20 (ChainAt.cons partL463k17h17_21 (ChainAt.cons partL463k17h17_22 (ChainAt.cons partL463k17h17_23 (ChainAt.cons partL463k17h17_24 (ChainAt.cons partL463k17h17_25 (chainL463k17h17_26))))))))) (ChainAt.cons partL463k17h17_48 (ChainAt.cons partL463k17h17_49 (ChainAt.cons partL463k17h17_50 (ChainAt.cons partL463k17h17_51 (ChainAt.cons partL463k17h17_52 (ChainAt.cons partL463k17h17_53 (ChainAt.cons partL463k17h17_54 (ChainAt.cons partL463k17h17_55 (ChainAt.cons partL463k17h17_56 (chainL463k17h17_57))))))))))

private theorem chainL463k17h17_13 : ChainAt false policyL463k17h17 17 17 178606 0 125000 :=
  ChainAt.cons partL463k17h17_13 (ChainAt.cons partL463k17h17_14 (ChainAt.cons partL463k17h17_15 (ChainAt.cons partL463k17h17_16 (chainL463k17h17_17))))

private theorem partL463k17h17_69 : entry false policyL463k17h17 17 17 208135 194215 4 5251807075 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_70 : entry false policyL463k17h17 17 17 194215 182694 4 5251733323 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_71 : entry false policyL463k17h17 17 17 182694 172583 4 5053669169 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_72 : entry false policyL463k17h17 17 17 172583 165057 4 5053610545 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_73 : entry false policyL463k17h17 17 17 165057 159614 4 5053565203 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_74 : entry false policyL463k17h17 17 17 159614 154917 4 4853531201 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_75 : entry false policyL463k17h17 17 17 154917 151260 4 4853501293 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_76 : entry false policyL463k17h17 17 17 151260 145098 4 4853477499 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_77 : entry false policyL463k17h17 17 17 145098 139087 5 4853436319 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_78 : entry false policyL463k17h17 17 17 139087 134301 5 5055394909 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_79 : entry false policyL463k17h17 17 17 134301 130363 5 5055360655 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_80 : entry false policyL463k17h17 17 17 130363 127183 5 5055331647 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_81 : entry false policyL463k17h17 17 17 127183 124564 5 5055307637 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_82 : entry false policyL463k17h17 17 17 124564 122729 5 5075287463 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_83 : entry false policyL463k17h17 17 17 122729 121060 5 5075273073 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_84 : entry false policyL463k17h17 17 17 121060 119573 5 5075259805 125000 250000 = true := by
  decide +kernel

private theorem partL463k17h17_86 : entry false policyL463k17h17 17 17 119573 112522 5 5075247835 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_87 : entry false policyL463k17h17 17 17 112522 106475 5 5075188975 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_88 : entry false policyL463k17h17 17 17 106475 101336 5 5075135347 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_89 : entry false policyL463k17h17 17 17 101336 97187 5 5075087043 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_90 : entry false policyL463k17h17 17 17 97187 94217 5 5075045883 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_91 : entry false policyL463k17h17 17 17 94217 92243 5 5075015041 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_92 : entry false policyL463k17h17 17 17 92243 90394 5 988750 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_93 : entry false policyL463k17h17 17 17 90394 87812 5 968306 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_94 : entry false policyL463k17h17 17 17 87812 84062 5 938734 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_95 : entry false policyL463k17h17 17 17 84062 78423 5 893352 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_96 : entry false policyL463k17h17 17 17 78423 68861 5 818266 125000 187500 = true := by
  decide +kernel

private theorem partL463k17h17_97 : entry false policyL463k17h17 17 17 68861 51750 5 231700892010 125000 187500 = true := by
  decide +kernel

private theorem chainL463k17h17_98 : ChainAt false policyL463k17h17 17 17 51750 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 51750) < 125000)

private theorem chainL463k17h17_87 : ChainAt false policyL463k17h17 17 17 112522 125000 187500 :=
  ChainAt.cons partL463k17h17_87 (ChainAt.cons partL463k17h17_88 (ChainAt.cons partL463k17h17_89 (ChainAt.cons partL463k17h17_90 (ChainAt.cons partL463k17h17_91 (ChainAt.cons partL463k17h17_92 (ChainAt.cons partL463k17h17_93 (ChainAt.cons partL463k17h17_94 (ChainAt.cons partL463k17h17_95 (ChainAt.cons partL463k17h17_96 (ChainAt.cons partL463k17h17_97 (chainL463k17h17_98)))))))))))

private theorem partL463k17h17_99 : entry false policyL463k17h17 17 17 119573 108096 5 5075129249 187500 250000 = true := by
  decide +kernel

private theorem partL463k17h17_100 : entry false policyL463k17h17 17 17 108096 98273 5 5274993685 187500 250000 = true := by
  decide +kernel

private theorem partL463k17h17_101 : entry false policyL463k17h17 17 17 98273 87307 5 5074846587 187500 250000 = true := by
  decide +kernel

private theorem partL463k17h17_102 : entry false policyL463k17h17 17 17 87307 69082 5 573746 187500 250000 = true := by
  decide +kernel

private theorem chainL463k17h17_103 : ChainAt false policyL463k17h17 17 17 69082 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 69082) < 187500)

private theorem chainL463k17h17_100 : ChainAt false policyL463k17h17 17 17 108096 187500 250000 :=
  ChainAt.cons partL463k17h17_100 (ChainAt.cons partL463k17h17_101 (ChainAt.cons partL463k17h17_102 (chainL463k17h17_103)))

private theorem chainL463k17h17_85 : ChainAt false policyL463k17h17 17 17 119573 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL463k17h17_86 (chainL463k17h17_87)) (ChainAt.cons partL463k17h17_99 (chainL463k17h17_100))

private theorem chainL463k17h17_73 : ChainAt false policyL463k17h17 17 17 165057 125000 250000 :=
  ChainAt.cons partL463k17h17_73 (ChainAt.cons partL463k17h17_74 (ChainAt.cons partL463k17h17_75 (ChainAt.cons partL463k17h17_76 (ChainAt.cons partL463k17h17_77 (ChainAt.cons partL463k17h17_78 (ChainAt.cons partL463k17h17_79 (ChainAt.cons partL463k17h17_80 (ChainAt.cons partL463k17h17_81 (ChainAt.cons partL463k17h17_82 (ChainAt.cons partL463k17h17_83 (ChainAt.cons partL463k17h17_84 (chainL463k17h17_85))))))))))))

private theorem chainL463k17h17_8 : ChainAt false policyL463k17h17 17 17 208135 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL463k17h17_9 (ChainAt.cons partL463k17h17_10 (ChainAt.cons partL463k17h17_11 (ChainAt.cons partL463k17h17_12 (chainL463k17h17_13))))) (ChainAt.cons partL463k17h17_69 (ChainAt.cons partL463k17h17_70 (ChainAt.cons partL463k17h17_71 (ChainAt.cons partL463k17h17_72 (chainL463k17h17_73)))))

private theorem partL463k17h17_104 : entry false policyL463k17h17 17 17 241759 219865 4 1960387 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_105 : entry false policyL463k17h17 17 17 219865 204181 4 5655840257 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_106 : entry false policyL463k17h17 17 17 204181 193093 4 5655742279 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_107 : entry false policyL463k17h17 17 17 193093 187246 4 5453667817 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_108 : entry false policyL463k17h17 17 17 187246 184185 4 5453626669 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_109 : entry false policyL463k17h17 17 17 184185 176851 4 5255604313 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_110 : entry false policyL463k17h17 17 17 176851 166195 4 5255549301 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_111 : entry false policyL463k17h17 17 17 166195 153029 4 5255463733 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_112 : entry false policyL463k17h17 17 17 153029 139442 5 5255345997 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_113 : entry false policyL463k17h17 17 17 139442 124274 5 5255203849 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_114 : entry false policyL463k17h17 17 17 124274 109958 5 993247 250000 500000 = true := by
  decide +kernel

private theorem partL463k17h17_115 : entry false policyL463k17h17 17 17 109958 88487 5 601583 250000 500000 = true := by
  decide +kernel

private theorem chainL463k17h17_116 : ChainAt false policyL463k17h17 17 17 88487 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 88487) < 250000)

private theorem chainL463k17h17_113 : ChainAt false policyL463k17h17 17 17 139442 250000 500000 :=
  ChainAt.cons partL463k17h17_113 (ChainAt.cons partL463k17h17_114 (ChainAt.cons partL463k17h17_115 (chainL463k17h17_116)))

private theorem chainL463k17h17_3 : ChainAt false policyL463k17h17 17 17 241759 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL463k17h17_4 (ChainAt.cons partL463k17h17_5 (ChainAt.cons partL463k17h17_6 (ChainAt.cons partL463k17h17_7 (chainL463k17h17_8))))) (ChainAt.cons partL463k17h17_104 (ChainAt.cons partL463k17h17_105 (ChainAt.cons partL463k17h17_106 (ChainAt.cons partL463k17h17_107 (ChainAt.cons partL463k17h17_108 (ChainAt.cons partL463k17h17_109 (ChainAt.cons partL463k17h17_110 (ChainAt.cons partL463k17h17_111 (ChainAt.cons partL463k17h17_112 (chainL463k17h17_113))))))))))

private theorem partL463k17h17_117 : entry false policyL463k17h17 17 17 254000 225723 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL463k17h17_118 : entry false policyL463k17h17 17 17 225723 191851 4 1787031 500000 1000000 = true := by
  decide +kernel

private theorem partL463k17h17_119 : entry false policyL463k17h17 17 17 191851 150242 5 1268851 500000 1000000 = true := by
  decide +kernel

private theorem chainL463k17h17_120 : ChainAt false policyL463k17h17 17 17 150242 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 150242) < 500000)

private theorem chainL463k17h17_0 : ChainAt false policyL463k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL463k17h17_1 (ChainAt.cons partL463k17h17_2 (chainL463k17h17_3))) (ChainAt.cons partL463k17h17_117 (ChainAt.cons partL463k17h17_118 (ChainAt.cons partL463k17h17_119 (chainL463k17h17_120))))

private theorem coverL463k17h17 : Covers false policyL463k17h17 17 17 :=
  chainL463k17h17_0

theorem rangeL463k17h17 : Section 463 474 17 17 :=
  section_of (N:=463) (M:=474) (k:=17) (H:=17) (p:=12706) (u:=105721) (P:=38842) coverL463k17h17 tollL463k17h17 gainL463k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
