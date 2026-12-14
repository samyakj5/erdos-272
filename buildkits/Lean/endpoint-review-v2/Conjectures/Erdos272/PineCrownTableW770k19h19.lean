module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 770 to 784, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW770k19h19 : Mid.Policy := ⟨770, 784, 8, 5, 8647, 97705, false⟩

private theorem gainW770k19h19 : WorstPoint.Gram.checkGain false 19 41910 770 15 = true := by
  decide +kernel

private theorem tollW770k19h19 : WorstPoint.hitToll policyW770k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW770k19h19_0 : entry false policyW770k19h19 19 19 254000 136334 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_1 : entry false policyW770k19h19 19 19 136334 115573 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_2 : entry false policyW770k19h19 19 19 115573 99073 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_3 : entry false policyW770k19h19 19 19 99073 88769 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_4 : entry false policyW770k19h19 19 19 88769 82469 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_5 : entry false policyW770k19h19 19 19 82469 77092 5 1300799 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_6 : entry false policyW770k19h19 19 19 77092 73040 5 1158601 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_7 : entry false policyW770k19h19 19 19 73040 70062 5 1104323 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_8 : entry false policyW770k19h19 19 19 70062 67930 5 1071585 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_9 : entry false policyW770k19h19 19 19 67930 66373 5 1050489 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_10 : entry false policyW770k19h19 19 19 66373 65353 5 1036037 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_11 : entry false policyW770k19h19 19 19 65353 64585 5 1026941 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_12 : entry false policyW770k19h19 19 19 64585 64064 5 1020269 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_13 : entry false policyW770k19h19 19 19 64064 63725 5 1015823 0 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_15 : entry false policyW770k19h19 19 19 63725 59914 5 1012963 0 68404 = true := by
  decide +kernel

private theorem partW770k19h19_16 : entry false policyW770k19h19 19 19 59914 57659 5 981895 0 68404 = true := by
  decide +kernel

private theorem partW770k19h19_17 : entry false policyW770k19h19 19 19 57659 56357 5 963293 0 68404 = true := by
  decide +kernel

private theorem partW770k19h19_18 : entry false policyW770k19h19 19 19 56357 55562 5 952387 0 68404 = true := by
  decide +kernel

private theorem partW770k19h19_19 : entry false policyW770k19h19 19 19 55562 55137 5 945665 0 68404 = true := by
  decide +kernel

private theorem partW770k19h19_20 : entry false policyW770k19h19 19 19 55137 54917 5 942053 0 68404 = true := by
  decide +kernel

private theorem partW770k19h19_22 : entry false policyW770k19h19 19 19 54917 52867 5 940177 0 34202 = true := by
  decide +kernel

private theorem partW770k19h19_23 : entry false policyW770k19h19 19 19 52867 51572 5 922515 0 34202 = true := by
  decide +kernel

private theorem partW770k19h19_24 : entry false policyW770k19h19 19 19 51572 50424 5 911180 0 34202 = true := by
  decide +kernel

private theorem partW770k19h19_25 : entry false policyW770k19h19 19 19 50424 48429 5 901012 0 34202 = true := by
  decide +kernel

private theorem partW770k19h19_26 : entry false policyW770k19h19 19 19 48429 44947 5 883064 0 34202 = true := by
  decide +kernel

private theorem partW770k19h19_27 : entry false policyW770k19h19 19 19 44947 38886 5 850830 0 34202 = true := by
  decide +kernel

private theorem partW770k19h19_28 : entry false policyW770k19h19 19 19 38886 27729 4 791582 0 34202 = true := by
  decide +kernel

private theorem partW770k19h19_29 : entry false policyW770k19h19 19 19 27729 5865 4 668882 0 34202 = true := by
  decide +kernel

private theorem partW770k19h19_30 : entry false policyW770k19h19 19 19 5865 0 2 309134 0 34202 = true := by
  decide +kernel

private theorem chainW770k19h19_27 : ChainAt false policyW770k19h19 19 19 44947 0 34202 :=
  ChainAt.cons partW770k19h19_27 (ChainAt.cons partW770k19h19_28 (ChainAt.cons partW770k19h19_29 (ChainAt.endAt partW770k19h19_30)))

private theorem partW770k19h19_31 : entry false policyW770k19h19 19 19 54917 54121 5 940177 34202 68404 = true := by
  decide +kernel

private theorem partW770k19h19_32 : entry false policyW770k19h19 19 19 54121 53641 5 933359 34202 68404 = true := by
  decide +kernel

private theorem partW770k19h19_33 : entry false policyW770k19h19 19 19 53641 53280 5 929223 34202 68404 = true := by
  decide +kernel

private theorem partW770k19h19_34 : entry false policyW770k19h19 19 19 53280 53035 5 926101 34202 68404 = true := by
  decide +kernel

private theorem partW770k19h19_36 : entry false policyW770k19h19 19 19 53035 51739 5 923975 34202 51303 = true := by
  decide +kernel

private theorem partW770k19h19_37 : entry false policyW770k19h19 19 19 51739 50771 5 912650 34202 51303 = true := by
  decide +kernel

private theorem partW770k19h19_38 : entry false policyW770k19h19 19 19 50771 49130 5 904098 34202 51303 = true := by
  decide +kernel

private theorem partW770k19h19_39 : entry false policyW770k19h19 19 19 49130 46203 5 889412 34202 51303 = true := by
  decide +kernel

private theorem partW770k19h19_40 : entry false policyW770k19h19 19 19 46203 41020 5 862596 34202 51303 = true := by
  decide +kernel

private theorem partW770k19h19_41 : entry false policyW770k19h19 19 19 41020 31669 5 812936 34202 51303 = true := by
  decide +kernel

private theorem partW770k19h19_42 : entry false policyW770k19h19 19 19 31669 13675 4 714632 34202 51303 = true := by
  decide +kernel

private theorem chainW770k19h19_43 : ChainAt false policyW770k19h19 19 19 13675 34202 51303 :=
  ChainAt.close (by decide +kernel : min 51303 (Maple.exteriorCost 13675) < 34202)

private theorem chainW770k19h19_36 : ChainAt false policyW770k19h19 19 19 53035 34202 51303 :=
  ChainAt.cons partW770k19h19_36 (ChainAt.cons partW770k19h19_37 (ChainAt.cons partW770k19h19_38 (ChainAt.cons partW770k19h19_39 (ChainAt.cons partW770k19h19_40 (ChainAt.cons partW770k19h19_41 (ChainAt.cons partW770k19h19_42 (chainW770k19h19_43)))))))

private theorem partW770k19h19_44 : entry false policyW770k19h19 19 19 53035 52006 5 923975 51303 68404 = true := by
  decide +kernel

private theorem partW770k19h19_45 : entry false policyW770k19h19 19 19 52006 51203 5 914995 51303 68404 = true := by
  decide +kernel

private theorem partW770k19h19_46 : entry false policyW770k19h19 19 19 51203 50105 5 907924 51303 68404 = true := by
  decide +kernel

private theorem partW770k19h19_47 : entry false policyW770k19h19 19 19 50105 48167 5 898166 51303 68404 = true := by
  decide +kernel

private theorem partW770k19h19_48 : entry false policyW770k19h19 19 19 48167 44672 5 880680 51303 68404 = true := by
  decide +kernel

private theorem partW770k19h19_49 : entry false policyW770k19h19 19 19 44672 38426 5 848232 51303 68404 = true := by
  decide +kernel

private theorem partW770k19h19_50 : entry false policyW770k19h19 19 19 38426 26707 5 786904 51303 68404 = true := by
  decide +kernel

private theorem partW770k19h19_51 : entry false policyW770k19h19 19 19 26707 1913 5 656492 51303 68404 = true := by
  decide +kernel

private theorem chainW770k19h19_52 : ChainAt false policyW770k19h19 19 19 1913 51303 68404 :=
  ChainAt.close (by decide +kernel : min 68404 (Maple.exteriorCost 1913) < 51303)

private theorem chainW770k19h19_44 : ChainAt false policyW770k19h19 19 19 53035 51303 68404 :=
  ChainAt.cons partW770k19h19_44 (ChainAt.cons partW770k19h19_45 (ChainAt.cons partW770k19h19_46 (ChainAt.cons partW770k19h19_47 (ChainAt.cons partW770k19h19_48 (ChainAt.cons partW770k19h19_49 (ChainAt.cons partW770k19h19_50 (ChainAt.cons partW770k19h19_51 (chainW770k19h19_52))))))))

private theorem chainW770k19h19_35 : ChainAt false policyW770k19h19 19 19 53035 34202 68404 :=
  ChainAt.split (mid:=51303) (chainW770k19h19_36) (chainW770k19h19_44)

private theorem chainW770k19h19_21 : ChainAt false policyW770k19h19 19 19 54917 0 68404 :=
  ChainAt.split (mid:=34202) (ChainAt.cons partW770k19h19_22 (ChainAt.cons partW770k19h19_23 (ChainAt.cons partW770k19h19_24 (ChainAt.cons partW770k19h19_25 (ChainAt.cons partW770k19h19_26 (chainW770k19h19_27)))))) (ChainAt.cons partW770k19h19_31 (ChainAt.cons partW770k19h19_32 (ChainAt.cons partW770k19h19_33 (ChainAt.cons partW770k19h19_34 (chainW770k19h19_35)))))

private theorem partW770k19h19_53 : entry false policyW770k19h19 19 19 63725 62155 5 1012963 68404 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_54 : entry false policyW770k19h19 19 19 62155 61026 5 1000043 68404 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_55 : entry false policyW770k19h19 19 19 61026 59965 5 990939 68404 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_56 : entry false policyW770k19h19 19 19 59965 59198 5 982313 68404 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_57 : entry false policyW770k19h19 19 19 59198 58597 5 976027 68404 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_58 : entry false policyW770k19h19 19 19 58597 58177 5 971075 68404 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_59 : entry false policyW770k19h19 19 19 58177 57869 5 967599 68404 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_60 : entry false policyW770k19h19 19 19 57869 57594 5 965041 68404 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_62 : entry false policyW770k19h19 19 19 57594 55884 5 962751 68404 95561 = true := by
  decide +kernel

private theorem partW770k19h19_63 : entry false policyW770k19h19 19 19 55884 54723 5 948393 68404 95561 = true := by
  decide +kernel

private theorem partW770k19h19_64 : entry false policyW770k19h19 19 19 54723 54055 5 938519 68404 95561 = true := by
  decide +kernel

private theorem partW770k19h19_65 : entry false policyW770k19h19 19 19 54055 53462 5 932791 68404 95561 = true := by
  decide +kernel

private theorem partW770k19h19_66 : entry false policyW770k19h19 19 19 53462 53033 5 927677 68404 95561 = true := by
  decide +kernel

private theorem partW770k19h19_67 : entry false policyW770k19h19 19 19 53033 52735 5 923957 68404 95561 = true := by
  decide +kernel

private theorem partW770k19h19_68 : entry false policyW770k19h19 19 19 52735 52454 5 921367 68404 95561 = true := by
  decide +kernel

private theorem partW770k19h19_69 : entry false policyW770k19h19 19 19 52454 52205 5 918915 68404 95561 = true := by
  decide +kernel

private theorem partW770k19h19_71 : entry false policyW770k19h19 19 19 52205 51006 5 916739 68404 81982 = true := by
  decide +kernel

private theorem partW770k19h19_72 : entry false policyW770k19h19 19 19 51006 49475 5 906182 68404 81982 = true := by
  decide +kernel

private theorem partW770k19h19_73 : entry false policyW770k19h19 19 19 49475 46668 5 892520 68404 81982 = true := by
  decide +kernel

private theorem partW770k19h19_74 : entry false policyW770k19h19 19 19 46668 41497 5 866912 68404 81982 = true := by
  decide +kernel

private theorem partW770k19h19_75 : entry false policyW770k19h19 19 19 41497 31523 5 817634 68404 81982 = true := by
  decide +kernel

private theorem chainW770k19h19_76 : ChainAt false policyW770k19h19 19 19 31523 68404 81982 :=
  ChainAt.close (by decide +kernel : min 81982 (Maple.exteriorCost 31523) < 68404)

private theorem partW770k19h19_77 : entry false policyW770k19h19 19 19 52205 50571 5 916739 81982 95561 = true := by
  decide +kernel

private theorem partW770k19h19_78 : entry false policyW770k19h19 19 19 50571 48262 5 902320 81982 95561 = true := by
  decide +kernel

private theorem partW770k19h19_79 : entry false policyW770k19h19 19 19 48262 43846 5 881546 81982 95561 = true := by
  decide +kernel

private theorem partW770k19h19_80 : entry false policyW770k19h19 19 19 43846 34805 5 840378 81982 95561 = true := by
  decide +kernel

private theorem chainW770k19h19_81 : ChainAt false policyW770k19h19 19 19 34805 81982 95561 :=
  ChainAt.close (by decide +kernel : min 95561 (Maple.exteriorCost 34805) < 81982)

private theorem chainW770k19h19_70 : ChainAt false policyW770k19h19 19 19 52205 68404 95561 :=
  ChainAt.split (mid:=81982) (ChainAt.cons partW770k19h19_71 (ChainAt.cons partW770k19h19_72 (ChainAt.cons partW770k19h19_73 (ChainAt.cons partW770k19h19_74 (ChainAt.cons partW770k19h19_75 (chainW770k19h19_76)))))) (ChainAt.cons partW770k19h19_77 (ChainAt.cons partW770k19h19_78 (ChainAt.cons partW770k19h19_79 (ChainAt.cons partW770k19h19_80 (chainW770k19h19_81)))))

private theorem chainW770k19h19_65 : ChainAt false policyW770k19h19 19 19 54055 68404 95561 :=
  ChainAt.cons partW770k19h19_65 (ChainAt.cons partW770k19h19_66 (ChainAt.cons partW770k19h19_67 (ChainAt.cons partW770k19h19_68 (ChainAt.cons partW770k19h19_69 (chainW770k19h19_70)))))

private theorem partW770k19h19_82 : entry false policyW770k19h19 19 19 57594 55344 5 962751 95561 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_83 : entry false policyW770k19h19 19 19 55344 53282 5 943815 95561 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_84 : entry false policyW770k19h19 19 19 53282 50924 5 926117 95561 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_85 : entry false policyW770k19h19 19 19 50924 47929 5 905454 95561 1000000 = true := by
  decide +kernel

private theorem partW770k19h19_86 : entry false policyW770k19h19 19 19 47929 41079 5 878508 95561 1000000 = true := by
  decide +kernel

private theorem chainW770k19h19_87 : ChainAt false policyW770k19h19 19 19 41079 95561 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 41079) < 95561)

private theorem chainW770k19h19_85 : ChainAt false policyW770k19h19 19 19 50924 95561 1000000 :=
  ChainAt.cons partW770k19h19_85 (ChainAt.cons partW770k19h19_86 (chainW770k19h19_87))

private theorem chainW770k19h19_61 : ChainAt false policyW770k19h19 19 19 57594 68404 1000000 :=
  ChainAt.split (mid:=95561) (ChainAt.cons partW770k19h19_62 (ChainAt.cons partW770k19h19_63 (ChainAt.cons partW770k19h19_64 (chainW770k19h19_65)))) (ChainAt.cons partW770k19h19_82 (ChainAt.cons partW770k19h19_83 (ChainAt.cons partW770k19h19_84 (chainW770k19h19_85))))

private theorem chainW770k19h19_14 : ChainAt false policyW770k19h19 19 19 63725 0 1000000 :=
  ChainAt.split (mid:=68404) (ChainAt.cons partW770k19h19_15 (ChainAt.cons partW770k19h19_16 (ChainAt.cons partW770k19h19_17 (ChainAt.cons partW770k19h19_18 (ChainAt.cons partW770k19h19_19 (ChainAt.cons partW770k19h19_20 (chainW770k19h19_21))))))) (ChainAt.cons partW770k19h19_53 (ChainAt.cons partW770k19h19_54 (ChainAt.cons partW770k19h19_55 (ChainAt.cons partW770k19h19_56 (ChainAt.cons partW770k19h19_57 (ChainAt.cons partW770k19h19_58 (ChainAt.cons partW770k19h19_59 (ChainAt.cons partW770k19h19_60 (chainW770k19h19_61)))))))))

private theorem chainW770k19h19_13 : ChainAt false policyW770k19h19 19 19 64064 0 1000000 :=
  ChainAt.cons partW770k19h19_13 (chainW770k19h19_14)

private theorem coverW770k19h19 : Covers false policyW770k19h19 19 19 :=
  ChainAt.cons partW770k19h19_0 (ChainAt.cons partW770k19h19_1 (ChainAt.cons partW770k19h19_2 (ChainAt.cons partW770k19h19_3 (ChainAt.cons partW770k19h19_4 (ChainAt.cons partW770k19h19_5 (ChainAt.cons partW770k19h19_6 (ChainAt.cons partW770k19h19_7 (ChainAt.cons partW770k19h19_8 (ChainAt.cons partW770k19h19_9 (ChainAt.cons partW770k19h19_10 (ChainAt.cons partW770k19h19_11 (ChainAt.cons partW770k19h19_12 (chainW770k19h19_13)))))))))))))

theorem rangeW770k19h19 : Section false 770 784 19 19 :=
  section_of (p:=8647) (u:=97705) (P:=41910) coverW770k19h19 tollW770k19h19 gainW770k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
