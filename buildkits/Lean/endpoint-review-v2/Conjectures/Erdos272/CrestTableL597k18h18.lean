module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 597 to 603, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL597k18h18 : Mid.Policy := ⟨597, 603, 8, 5, 10047, 102928, false⟩

private theorem gainL597k18h18 : WorstPoint.Gram.checkGain true 17 42282 597 7 = true := by
  decide +kernel

private theorem tollL597k18h18 : WorstPoint.crestToll policyL597k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL597k18h18_0 : entry false policyL597k18h18 18 18 254000 162295 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_1 : entry false policyL597k18h18 18 18 162295 144841 4 1614947 0 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_2 : entry false policyL597k18h18 18 18 144841 136447 4 1525831 0 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_3 : entry false policyL597k18h18 18 18 136447 132135 4 1481061 0 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_4 : entry false policyL597k18h18 18 18 132135 129897 4 1457527 0 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_5 : entry false policyL597k18h18 18 18 129897 128828 4 1445161 0 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_6 : entry false policyL597k18h18 18 18 128828 128255 4 1439217 0 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_7 : entry false policyL597k18h18 18 18 128255 128008 4 1436021 0 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_9 : entry false policyL597k18h18 18 18 128008 119160 4 1434641 0 150727 = true := by
  decide +kernel

private theorem partL597k18h18_10 : entry false policyL597k18h18 18 18 119160 110667 4 1384295 0 150727 = true := by
  decide +kernel

private theorem partL597k18h18_11 : entry false policyL597k18h18 18 18 110667 105353 5 1334177 0 150727 = true := by
  decide +kernel

private theorem partL597k18h18_12 : entry false policyL597k18h18 18 18 105353 102466 5 1301837 0 150727 = true := by
  decide +kernel

private theorem partL597k18h18_13 : entry false policyL597k18h18 18 18 102466 100492 5 1283925 0 150727 = true := by
  decide +kernel

private theorem partL597k18h18_14 : entry false policyL597k18h18 18 18 100492 99438 5 1271531 0 150727 = true := by
  decide +kernel

private theorem partL597k18h18_15 : entry false policyL597k18h18 18 18 99438 98841 5 1264863 0 150727 = true := by
  decide +kernel

private theorem partL597k18h18_16 : entry false policyL597k18h18 18 18 98841 98477 5 1261071 0 150727 = true := by
  decide +kernel

private theorem partL597k18h18_18 : entry false policyL597k18h18 18 18 98477 93969 5 1258753 0 75363 = true := by
  decide +kernel

private theorem partL597k18h18_19 : entry false policyL597k18h18 18 18 93969 91175 5 1229687 0 75363 = true := by
  decide +kernel

private theorem partL597k18h18_20 : entry false policyL597k18h18 18 18 91175 89538 5 1211319 0 75363 = true := by
  decide +kernel

private theorem partL597k18h18_21 : entry false policyL597k18h18 18 18 89538 88504 5 1200429 0 75363 = true := by
  decide +kernel

private theorem partL597k18h18_22 : entry false policyL597k18h18 18 18 88504 87884 5 1193497 0 75363 = true := by
  decide +kernel

private theorem partL597k18h18_23 : entry false policyL597k18h18 18 18 87884 87518 5 1189321 0 75363 = true := by
  decide +kernel

private theorem partL597k18h18_24 : entry false policyL597k18h18 18 18 87518 87273 5 1186849 0 75363 = true := by
  decide +kernel

private theorem partL597k18h18_26 : entry false policyL597k18h18 18 18 87273 82008 4 712915898106 0 37681 = true := by
  decide +kernel

private theorem partL597k18h18_27 : entry false policyL597k18h18 18 18 82008 74846 4 734593883584 0 37681 = true := by
  decide +kernel

private theorem partL597k18h18_28 : entry false policyL597k18h18 18 18 74846 65174 4 764479862308 0 37681 = true := by
  decide +kernel

private theorem partL597k18h18_29 : entry false policyL597k18h18 18 18 65174 52112 4 805601830278 0 37681 = true := by
  decide +kernel

private theorem partL597k18h18_30 : entry false policyL597k18h18 18 18 52112 34371 4 862623779256 0 37681 = true := by
  decide +kernel

private theorem partL597k18h18_31 : entry false policyL597k18h18 18 18 34371 7531 4 745088 0 37681 = true := by
  decide +kernel

private theorem partL597k18h18_32 : entry false policyL597k18h18 18 18 7531 0 2 350636 0 37681 = true := by
  decide +kernel

private theorem chainL597k18h18_27 : ChainAt false policyL597k18h18 18 18 82008 0 37681 :=
  ChainAt.cons partL597k18h18_27 (ChainAt.cons partL597k18h18_28 (ChainAt.cons partL597k18h18_29 (ChainAt.cons partL597k18h18_30 (ChainAt.cons partL597k18h18_31 (ChainAt.endAt partL597k18h18_32)))))

private theorem partL597k18h18_33 : entry false policyL597k18h18 18 18 87273 85234 5 1127969 37681 75363 = true := by
  decide +kernel

private theorem partL597k18h18_34 : entry false policyL597k18h18 18 18 85234 83166 4 579015691316 37681 75363 = true := by
  decide +kernel

private theorem partL597k18h18_35 : entry false policyL597k18h18 18 18 83166 80393 4 587359683526 37681 75363 = true := by
  decide +kernel

private theorem partL597k18h18_36 : entry false policyL597k18h18 18 18 80393 76723 4 598601672722 37681 75363 = true := by
  decide +kernel

private theorem partL597k18h18_37 : entry false policyL597k18h18 18 18 76723 71930 4 613581657750 37681 75363 = true := by
  decide +kernel

private theorem partL597k18h18_38 : entry false policyL597k18h18 18 18 71930 65650 4 633317636912 37681 75363 = true := by
  decide +kernel

private theorem partL597k18h18_39 : entry false policyL597k18h18 18 18 65650 57379 4 659487607054 37681 75363 = true := by
  decide +kernel

private theorem partL597k18h18_40 : entry false policyL597k18h18 18 18 57379 46488 4 694511562240 37681 75363 = true := by
  decide +kernel

private theorem partL597k18h18_41 : entry false policyL597k18h18 18 18 46488 30150 4 748230 37681 75363 = true := by
  decide +kernel

private theorem partL597k18h18_42 : entry false policyL597k18h18 18 18 30150 779 4 510882 37681 75363 = true := by
  decide +kernel

private theorem chainL597k18h18_43 : ChainAt false policyL597k18h18 18 18 779 37681 75363 :=
  ChainAt.close (by decide +kernel : min 75363 (Maple.exteriorCost 779) < 37681)

private theorem chainL597k18h18_34 : ChainAt false policyL597k18h18 18 18 85234 37681 75363 :=
  ChainAt.cons partL597k18h18_34 (ChainAt.cons partL597k18h18_35 (ChainAt.cons partL597k18h18_36 (ChainAt.cons partL597k18h18_37 (ChainAt.cons partL597k18h18_38 (ChainAt.cons partL597k18h18_39 (ChainAt.cons partL597k18h18_40 (ChainAt.cons partL597k18h18_41 (ChainAt.cons partL597k18h18_42 (chainL597k18h18_43)))))))))

private theorem chainL597k18h18_25 : ChainAt false policyL597k18h18 18 18 87273 0 75363 :=
  ChainAt.split (mid:=37681) (ChainAt.cons partL597k18h18_26 (chainL597k18h18_27)) (ChainAt.cons partL597k18h18_33 (chainL597k18h18_34))

private theorem partL597k18h18_44 : entry false policyL597k18h18 18 18 98477 95200 5 1151959 75363 150727 = true := by
  decide +kernel

private theorem partL597k18h18_45 : entry false policyL597k18h18 18 18 95200 92973 5 1125327 75363 150727 = true := by
  decide +kernel

private theorem partL597k18h18_46 : entry false policyL597k18h18 18 18 92973 91397 5 1106805 75363 150727 = true := by
  decide +kernel

private theorem partL597k18h18_47 : entry false policyL597k18h18 18 18 91397 90445 5 1093475 75363 150727 = true := by
  decide +kernel

private theorem partL597k18h18_48 : entry false policyL597k18h18 18 18 90445 89843 5 1085331 75363 150727 = true := by
  decide +kernel

private theorem partL597k18h18_49 : entry false policyL597k18h18 18 18 89843 89265 5 1080145 75363 150727 = true := by
  decide +kernel

private theorem partL597k18h18_50 : entry false policyL597k18h18 18 18 89265 88947 5 1075137 75363 150727 = true := by
  decide +kernel

private theorem partL597k18h18_52 : entry false policyL597k18h18 18 18 88947 86544 5 1072369 75363 113045 = true := by
  decide +kernel

private theorem partL597k18h18_53 : entry false policyL597k18h18 18 18 86544 84933 5 1051187 75363 113045 = true := by
  decide +kernel

private theorem partL597k18h18_54 : entry false policyL597k18h18 18 18 84933 83894 5 1036701 75363 113045 = true := by
  decide +kernel

private theorem partL597k18h18_55 : entry false policyL597k18h18 18 18 83894 83187 5 1027231 75363 113045 = true := by
  decide +kernel

private theorem partL597k18h18_56 : entry false policyL597k18h18 18 18 83187 82703 5 1020729 75363 113045 = true := by
  decide +kernel

private theorem partL597k18h18_57 : entry false policyL597k18h18 18 18 82703 82228 5 1016249 75363 113045 = true := by
  decide +kernel

private theorem partL597k18h18_58 : entry false policyL597k18h18 18 18 82228 81917 5 1011829 75363 113045 = true := by
  decide +kernel

private theorem partL597k18h18_60 : entry false policyL597k18h18 18 18 81917 78341 4 452301461222 75363 94204 = true := by
  decide +kernel

private theorem partL597k18h18_61 : entry false policyL597k18h18 18 18 78341 73555 4 466559441326 75363 94204 = true := by
  decide +kernel

private theorem partL597k18h18_62 : entry false policyL597k18h18 18 18 73555 67050 4 485805412500 75363 94204 = true := by
  decide +kernel

private theorem partL597k18h18_63 : entry false policyL597k18h18 18 18 67050 58200 4 512265368366 75363 94204 = true := by
  decide +kernel

private theorem partL597k18h18_64 : entry false policyL597k18h18 18 18 58200 45978 4 548851295552 75363 94204 = true := by
  decide +kernel

private theorem partL597k18h18_65 : entry false policyL597k18h18 18 18 45978 27586 4 548524 75363 94204 = true := by
  decide +kernel

private theorem chainL597k18h18_66 : ChainAt false policyL597k18h18 18 18 27586 75363 94204 :=
  ChainAt.close (by decide +kernel : min 94204 (Maple.exteriorCost 27586) < 75363)

private theorem partL597k18h18_67 : entry false policyL597k18h18 18 18 81917 79887 5 961685 94204 113045 = true := by
  decide +kernel

private theorem partL597k18h18_68 : entry false policyL597k18h18 18 18 79887 77303 4 391123331410 94204 113045 = true := by
  decide +kernel

private theorem partL597k18h18_69 : entry false policyL597k18h18 18 18 77303 73825 4 401359313494 94204 113045 = true := by
  decide +kernel

private theorem partL597k18h18_70 : entry false policyL597k18h18 18 18 73825 69115 4 415223287630 94204 113045 = true := by
  decide +kernel

private theorem partL597k18h18_71 : entry false policyL597k18h18 18 18 69115 62642 4 434149248728 94204 113045 = true := by
  decide +kernel

private theorem partL597k18h18_72 : entry false policyL597k18h18 18 18 62642 53590 4 460461185424 94204 113045 = true := by
  decide +kernel

private theorem partL597k18h18_73 : entry false policyL597k18h18 18 18 53590 39648 5 565156 94204 113045 = true := by
  decide +kernel

private theorem chainL597k18h18_74 : ChainAt false policyL597k18h18 18 18 39648 94204 113045 :=
  ChainAt.close (by decide +kernel : min 113045 (Maple.exteriorCost 39648) < 94204)

private theorem chainL597k18h18_59 : ChainAt false policyL597k18h18 18 18 81917 75363 113045 :=
  ChainAt.split (mid:=94204) (ChainAt.cons partL597k18h18_60 (ChainAt.cons partL597k18h18_61 (ChainAt.cons partL597k18h18_62 (ChainAt.cons partL597k18h18_63 (ChainAt.cons partL597k18h18_64 (ChainAt.cons partL597k18h18_65 (chainL597k18h18_66))))))) (ChainAt.cons partL597k18h18_67 (ChainAt.cons partL597k18h18_68 (ChainAt.cons partL597k18h18_69 (ChainAt.cons partL597k18h18_70 (ChainAt.cons partL597k18h18_71 (ChainAt.cons partL597k18h18_72 (ChainAt.cons partL597k18h18_73 (chainL597k18h18_74))))))))

private theorem chainL597k18h18_53 : ChainAt false policyL597k18h18 18 18 86544 75363 113045 :=
  ChainAt.cons partL597k18h18_53 (ChainAt.cons partL597k18h18_54 (ChainAt.cons partL597k18h18_55 (ChainAt.cons partL597k18h18_56 (ChainAt.cons partL597k18h18_57 (ChainAt.cons partL597k18h18_58 (chainL597k18h18_59))))))

private theorem partL597k18h18_75 : entry false policyL597k18h18 18 18 88947 85770 5 984525 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_76 : entry false policyL597k18h18 18 18 85770 83454 5 950071 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_77 : entry false policyL597k18h18 18 18 83454 81751 5 923879 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_78 : entry false policyL597k18h18 18 18 81751 80264 5 903971 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_79 : entry false policyL597k18h18 18 18 80264 79088 5 886093 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_80 : entry false policyL597k18h18 18 18 79088 78158 5 871603 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_81 : entry false policyL597k18h18 18 18 78158 77453 5 859907 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_82 : entry false policyL597k18h18 18 18 77453 76888 5 850895 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_83 : entry false policyL597k18h18 18 18 76888 76451 5 843577 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_84 : entry false policyL597k18h18 18 18 76451 76128 5 837855 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_85 : entry false policyL597k18h18 18 18 76128 75850 5 833593 113045 150727 = true := by
  decide +kernel

private theorem partL597k18h18_87 : entry false policyL597k18h18 18 18 75850 73205 4 338295168192 113045 131886 = true := by
  decide +kernel

private theorem partL597k18h18_88 : entry false policyL597k18h18 18 18 73205 69493 4 348761142308 113045 131886 = true := by
  decide +kernel

private theorem partL597k18h18_89 : entry false policyL597k18h18 18 18 69493 64067 5 323783061954 113045 131886 = true := by
  decide +kernel

private theorem partL597k18h18_90 : entry false policyL597k18h18 18 18 64067 55749 5 345158989282 113045 131886 = true := by
  decide +kernel

private theorem partL597k18h18_91 : entry false policyL597k18h18 18 18 55749 37379 5 378372804800 113045 131886 = true := by
  decide +kernel

private theorem chainL597k18h18_92 : ChainAt false policyL597k18h18 18 18 37379 113045 131886 :=
  ChainAt.close (by decide +kernel : min 131886 (Maple.exteriorCost 37379) < 113045)

private theorem chainL597k18h18_90 : ChainAt false policyL597k18h18 18 18 64067 113045 131886 :=
  ChainAt.cons partL597k18h18_90 (ChainAt.cons partL597k18h18_91 (chainL597k18h18_92))

private theorem partL597k18h18_93 : entry false policyL597k18h18 18 18 75850 72274 5 744869 131886 150727 = true := by
  decide +kernel

private theorem partL597k18h18_94 : entry false policyL597k18h18 18 18 72274 67755 5 244844925494 131886 150727 = true := by
  decide +kernel

private theorem partL597k18h18_95 : entry false policyL597k18h18 18 18 67755 59060 5 262382843620 131886 150727 = true := by
  decide +kernel

private theorem chainL597k18h18_96 : ChainAt false policyL597k18h18 18 18 59060 131886 150727 :=
  ChainAt.close (by decide +kernel : min 150727 (Maple.exteriorCost 59060) < 131886)

private theorem chainL597k18h18_86 : ChainAt false policyL597k18h18 18 18 75850 113045 150727 :=
  ChainAt.split (mid:=131886) (ChainAt.cons partL597k18h18_87 (ChainAt.cons partL597k18h18_88 (ChainAt.cons partL597k18h18_89 (chainL597k18h18_90)))) (ChainAt.cons partL597k18h18_93 (ChainAt.cons partL597k18h18_94 (ChainAt.cons partL597k18h18_95 (chainL597k18h18_96))))

private theorem chainL597k18h18_76 : ChainAt false policyL597k18h18 18 18 85770 113045 150727 :=
  ChainAt.cons partL597k18h18_76 (ChainAt.cons partL597k18h18_77 (ChainAt.cons partL597k18h18_78 (ChainAt.cons partL597k18h18_79 (ChainAt.cons partL597k18h18_80 (ChainAt.cons partL597k18h18_81 (ChainAt.cons partL597k18h18_82 (ChainAt.cons partL597k18h18_83 (ChainAt.cons partL597k18h18_84 (ChainAt.cons partL597k18h18_85 (chainL597k18h18_86))))))))))

private theorem chainL597k18h18_51 : ChainAt false policyL597k18h18 18 18 88947 75363 150727 :=
  ChainAt.split (mid:=113045) (ChainAt.cons partL597k18h18_52 (chainL597k18h18_53)) (ChainAt.cons partL597k18h18_75 (chainL597k18h18_76))

private theorem chainL597k18h18_17 : ChainAt false policyL597k18h18 18 18 98477 0 150727 :=
  ChainAt.split (mid:=75363) (ChainAt.cons partL597k18h18_18 (ChainAt.cons partL597k18h18_19 (ChainAt.cons partL597k18h18_20 (ChainAt.cons partL597k18h18_21 (ChainAt.cons partL597k18h18_22 (ChainAt.cons partL597k18h18_23 (ChainAt.cons partL597k18h18_24 (chainL597k18h18_25)))))))) (ChainAt.cons partL597k18h18_44 (ChainAt.cons partL597k18h18_45 (ChainAt.cons partL597k18h18_46 (ChainAt.cons partL597k18h18_47 (ChainAt.cons partL597k18h18_48 (ChainAt.cons partL597k18h18_49 (ChainAt.cons partL597k18h18_50 (chainL597k18h18_51))))))))

private theorem chainL597k18h18_13 : ChainAt false policyL597k18h18 18 18 102466 0 150727 :=
  ChainAt.cons partL597k18h18_13 (ChainAt.cons partL597k18h18_14 (ChainAt.cons partL597k18h18_15 (ChainAt.cons partL597k18h18_16 (chainL597k18h18_17))))

private theorem partL597k18h18_97 : entry false policyL597k18h18 18 18 128008 117502 4 1270981 150727 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_98 : entry false policyL597k18h18 18 18 117502 110189 5 1179661 150727 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_99 : entry false policyL597k18h18 18 18 110189 103878 5 1110001 150727 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_100 : entry false policyL597k18h18 18 18 103878 98120 5 1044633 150727 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_101 : entry false policyL597k18h18 18 18 98120 93054 5 979487 150727 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_102 : entry false policyL597k18h18 18 18 93054 87998 5 916459 150727 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_103 : entry false policyL597k18h18 18 18 87998 82772 5 846285 150727 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_104 : entry false policyL597k18h18 18 18 82772 76858 5 762579 150727 1000000 = true := by
  decide +kernel

private theorem partL597k18h18_105 : entry false policyL597k18h18 18 18 76858 69427 5 643767 150727 1000000 = true := by
  decide +kernel

private theorem chainL597k18h18_106 : ChainAt false policyL597k18h18 18 18 69427 150727 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 69427) < 150727)

private theorem chainL597k18h18_101 : ChainAt false policyL597k18h18 18 18 98120 150727 1000000 :=
  ChainAt.cons partL597k18h18_101 (ChainAt.cons partL597k18h18_102 (ChainAt.cons partL597k18h18_103 (ChainAt.cons partL597k18h18_104 (ChainAt.cons partL597k18h18_105 (chainL597k18h18_106)))))

private theorem chainL597k18h18_8 : ChainAt false policyL597k18h18 18 18 128008 0 1000000 :=
  ChainAt.split (mid:=150727) (ChainAt.cons partL597k18h18_9 (ChainAt.cons partL597k18h18_10 (ChainAt.cons partL597k18h18_11 (ChainAt.cons partL597k18h18_12 (chainL597k18h18_13))))) (ChainAt.cons partL597k18h18_97 (ChainAt.cons partL597k18h18_98 (ChainAt.cons partL597k18h18_99 (ChainAt.cons partL597k18h18_100 (chainL597k18h18_101)))))

private theorem coverL597k18h18 : Covers false policyL597k18h18 18 18 :=
  ChainAt.cons partL597k18h18_0 (ChainAt.cons partL597k18h18_1 (ChainAt.cons partL597k18h18_2 (ChainAt.cons partL597k18h18_3 (ChainAt.cons partL597k18h18_4 (ChainAt.cons partL597k18h18_5 (ChainAt.cons partL597k18h18_6 (ChainAt.cons partL597k18h18_7 (chainL597k18h18_8))))))))

theorem rangeL597k18h18 : Section 597 603 18 18 :=
  section_of (p:=10047) (u:=102928) (P:=42282) coverL597k18h18 tollL597k18h18 gainL597k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
