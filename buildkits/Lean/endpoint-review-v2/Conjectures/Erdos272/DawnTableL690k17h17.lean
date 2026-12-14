module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 690 to 696, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL690k17h17 : Mid.Policy := ⟨690, 696, 8, 5, 8921, 100102, false⟩

private theorem gainL690k17h17 : WorstPoint.Gram.checkGain true 16 40712 690 7 = true := by
  decide +kernel

private theorem tollL690k17h17 : WorstPoint.hitToll policyL690k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL690k17h17_0 : entry false policyL690k17h17 17 17 254000 138035 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_1 : entry false policyL690k17h17 17 17 138035 115337 4 1489325 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_2 : entry false policyL690k17h17 17 17 115337 96510 4 1361655 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_3 : entry false policyL690k17h17 17 17 96510 84158 4 1245845 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_4 : entry false policyL690k17h17 17 17 84158 76406 4 1163601 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_5 : entry false policyL690k17h17 17 17 76406 71476 4 1108867 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_6 : entry false policyL690k17h17 17 17 71476 67737 4 1072601 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_7 : entry false policyL690k17h17 17 17 67737 65223 4 1044255 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_8 : entry false policyL690k17h17 17 17 65223 63297 4 1024753 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_9 : entry false policyL690k17h17 17 17 63297 61916 4 1009557 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_10 : entry false policyL690k17h17 17 17 61916 60991 4 998519 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_11 : entry false policyL690k17h17 17 17 60991 60384 4 991057 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_12 : entry false policyL690k17h17 17 17 60384 59960 4 986129 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_13 : entry false policyL690k17h17 17 17 59960 59674 4 982671 0 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_15 : entry false policyL690k17h17 17 17 59674 56087 4 980333 0 63737 = true := by
  decide +kernel

private theorem partL690k17h17_16 : entry false policyL690k17h17 17 17 56087 53994 4 950509 0 63737 = true := by
  decide +kernel

private theorem partL690k17h17_17 : entry false policyL690k17h17 17 17 53994 52717 4 932667 0 63737 = true := by
  decide +kernel

private theorem partL690k17h17_18 : entry false policyL690k17h17 17 17 52717 52016 4 921609 0 63737 = true := by
  decide +kernel

private theorem partL690k17h17_19 : entry false policyL690k17h17 17 17 52016 51609 4 915483 0 63737 = true := by
  decide +kernel

private theorem partL690k17h17_20 : entry false policyL690k17h17 17 17 51609 51351 4 911907 0 63737 = true := by
  decide +kernel

private theorem partL690k17h17_22 : entry false policyL690k17h17 17 17 51351 49412 4 909633 0 31868 = true := by
  decide +kernel

private theorem partL690k17h17_23 : entry false policyL690k17h17 17 17 49412 48282 4 892355 0 31868 = true := by
  decide +kernel

private theorem partL690k17h17_24 : entry false policyL690k17h17 17 17 48282 47584 4 882129 0 31868 = true := by
  decide +kernel

private theorem partL690k17h17_25 : entry false policyL690k17h17 17 17 47584 47135 4 875753 0 31868 = true := by
  decide +kernel

private theorem partL690k17h17_26 : entry false policyL690k17h17 17 17 47135 46844 4 871625 0 31868 = true := by
  decide +kernel

private theorem partL690k17h17_28 : entry false policyL690k17h17 17 17 46844 45668 4 868941 0 15934 = true := by
  decide +kernel

private theorem partL690k17h17_29 : entry false policyL690k17h17 17 17 45668 44697 4 858004 0 15934 = true := by
  decide +kernel

private theorem partL690k17h17_30 : entry false policyL690k17h17 17 17 44697 42706 4 848868 0 15934 = true := by
  decide +kernel

private theorem partL690k17h17_31 : entry false policyL690k17h17 17 17 42706 38659 4 829818 0 15934 = true := by
  decide +kernel

private theorem partL690k17h17_32 : entry false policyL690k17h17 17 17 38659 30441 4 789676 0 15934 = true := by
  decide +kernel

private theorem partL690k17h17_33 : entry false policyL690k17h17 17 17 30441 13170 4 701094 0 15934 = true := by
  decide +kernel

private theorem partL690k17h17_34 : entry false policyL690k17h17 17 17 13170 0 2 462244 0 15934 = true := by
  decide +kernel

private theorem partL690k17h17_35 : entry false policyL690k17h17 17 17 46844 46323 4 868941 15934 31868 = true := by
  decide +kernel

private theorem partL690k17h17_36 : entry false policyL690k17h17 17 17 46323 45341 4 864112 15934 31868 = true := by
  decide +kernel

private theorem partL690k17h17_37 : entry false policyL690k17h17 17 17 45341 43429 4 854938 15934 31868 = true := by
  decide +kernel

private theorem partL690k17h17_38 : entry false policyL690k17h17 17 17 43429 39472 4 836786 15934 31868 = true := by
  decide +kernel

private theorem partL690k17h17_39 : entry false policyL690k17h17 17 17 39472 31403 4 797904 15934 31868 = true := by
  decide +kernel

private theorem partL690k17h17_40 : entry false policyL690k17h17 17 17 31403 14343 4 712036 15934 31868 = true := by
  decide +kernel

private theorem partL690k17h17_41 : entry false policyL690k17h17 17 17 14343 0 2 482250 15934 31868 = true := by
  decide +kernel

private theorem chainL690k17h17_27 : ChainAt false policyL690k17h17 17 17 46844 0 31868 :=
  ChainAt.split (mid:=15934) (ChainAt.cons partL690k17h17_28 (ChainAt.cons partL690k17h17_29 (ChainAt.cons partL690k17h17_30 (ChainAt.cons partL690k17h17_31 (ChainAt.cons partL690k17h17_32 (ChainAt.cons partL690k17h17_33 (ChainAt.endAt partL690k17h17_34))))))) (ChainAt.cons partL690k17h17_35 (ChainAt.cons partL690k17h17_36 (ChainAt.cons partL690k17h17_37 (ChainAt.cons partL690k17h17_38 (ChainAt.cons partL690k17h17_39 (ChainAt.cons partL690k17h17_40 (ChainAt.endAt partL690k17h17_41)))))))

private theorem partL690k17h17_42 : entry false policyL690k17h17 17 17 51351 50691 4 909633 31868 63737 = true := by
  decide +kernel

private theorem partL690k17h17_43 : entry false policyL690k17h17 17 17 50691 50305 4 903789 31868 63737 = true := by
  decide +kernel

private theorem partL690k17h17_45 : entry false policyL690k17h17 17 17 50305 49029 4 900353 31868 47802 = true := by
  decide +kernel

private theorem partL690k17h17_46 : entry false policyL690k17h17 17 17 49029 48181 4 888901 31868 47802 = true := by
  decide +kernel

private theorem partL690k17h17_47 : entry false policyL690k17h17 17 17 48181 47667 4 881209 31868 47802 = true := by
  decide +kernel

private theorem partL690k17h17_48 : entry false policyL690k17h17 17 17 47667 47225 4 876512 31868 47802 = true := by
  decide +kernel

private theorem partL690k17h17_49 : entry false policyL690k17h17 17 17 47225 46340 4 872454 31868 47802 = true := by
  decide +kernel

private theorem partL690k17h17_50 : entry false policyL690k17h17 17 17 46340 44557 4 864270 31868 47802 = true := by
  decide +kernel

private theorem partL690k17h17_51 : entry false policyL690k17h17 17 17 44557 40961 4 847542 31868 47802 = true := by
  decide +kernel

private theorem partL690k17h17_52 : entry false policyL690k17h17 17 17 40961 33564 4 812754 31868 47802 = true := by
  decide +kernel

private theorem partL690k17h17_53 : entry false policyL690k17h17 17 17 33564 18014 4 736020 31868 47802 = true := by
  decide +kernel

private theorem partL690k17h17_54 : entry false policyL690k17h17 17 17 18014 0 2 540066 31868 47802 = true := by
  decide +kernel

private theorem chainL690k17h17_47 : ChainAt false policyL690k17h17 17 17 48181 31868 47802 :=
  ChainAt.cons partL690k17h17_47 (ChainAt.cons partL690k17h17_48 (ChainAt.cons partL690k17h17_49 (ChainAt.cons partL690k17h17_50 (ChainAt.cons partL690k17h17_51 (ChainAt.cons partL690k17h17_52 (ChainAt.cons partL690k17h17_53 (ChainAt.endAt partL690k17h17_54)))))))

private theorem partL690k17h17_55 : entry false policyL690k17h17 17 17 50305 49376 4 900353 47802 63737 = true := by
  decide +kernel

private theorem partL690k17h17_56 : entry false policyL690k17h17 17 17 49376 48782 4 892031 47802 63737 = true := by
  decide +kernel

private theorem partL690k17h17_57 : entry false policyL690k17h17 17 17 48782 48382 4 886667 47802 63737 = true := by
  decide +kernel

private theorem partL690k17h17_58 : entry false policyL690k17h17 17 17 48382 47716 4 883038 47802 63737 = true := by
  decide +kernel

private theorem partL690k17h17_59 : entry false policyL690k17h17 17 17 47716 46335 4 876960 47802 63737 = true := by
  decide +kernel

private theorem partL690k17h17_60 : entry false policyL690k17h17 17 17 46335 43560 4 864224 47802 63737 = true := by
  decide +kernel

private theorem partL690k17h17_61 : entry false policyL690k17h17 17 17 43560 37838 4 838042 47802 63737 = true := by
  decide +kernel

private theorem partL690k17h17_62 : entry false policyL690k17h17 17 17 37838 25806 4 781280 47802 63737 = true := by
  decide +kernel

private theorem partL690k17h17_63 : entry false policyL690k17h17 17 17 25806 0 4 645770 47802 63737 = true := by
  decide +kernel

private theorem chainL690k17h17_57 : ChainAt false policyL690k17h17 17 17 48782 47802 63737 :=
  ChainAt.cons partL690k17h17_57 (ChainAt.cons partL690k17h17_58 (ChainAt.cons partL690k17h17_59 (ChainAt.cons partL690k17h17_60 (ChainAt.cons partL690k17h17_61 (ChainAt.cons partL690k17h17_62 (ChainAt.endAt partL690k17h17_63))))))

private theorem chainL690k17h17_44 : ChainAt false policyL690k17h17 17 17 50305 31868 63737 :=
  ChainAt.split (mid:=47802) (ChainAt.cons partL690k17h17_45 (ChainAt.cons partL690k17h17_46 (chainL690k17h17_47))) (ChainAt.cons partL690k17h17_55 (ChainAt.cons partL690k17h17_56 (chainL690k17h17_57)))

private theorem chainL690k17h17_21 : ChainAt false policyL690k17h17 17 17 51351 0 63737 :=
  ChainAt.split (mid:=31868) (ChainAt.cons partL690k17h17_22 (ChainAt.cons partL690k17h17_23 (ChainAt.cons partL690k17h17_24 (ChainAt.cons partL690k17h17_25 (ChainAt.cons partL690k17h17_26 (chainL690k17h17_27)))))) (ChainAt.cons partL690k17h17_42 (ChainAt.cons partL690k17h17_43 (chainL690k17h17_44)))

private theorem partL690k17h17_64 : entry false policyL690k17h17 17 17 59674 58316 4 980333 63737 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_65 : entry false policyL690k17h17 17 17 58316 57277 4 969151 63737 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_66 : entry false policyL690k17h17 17 17 57277 56494 4 960507 63737 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_67 : entry false policyL690k17h17 17 17 56494 55935 4 953941 63737 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_68 : entry false policyL690k17h17 17 17 55935 55539 4 949225 63737 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_69 : entry false policyL690k17h17 17 17 55539 55241 4 945871 63737 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_70 : entry false policyL690k17h17 17 17 55241 55017 4 943339 63737 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_72 : entry false policyL690k17h17 17 17 55017 53382 4 941431 63737 90300 = true := by
  decide +kernel

private theorem partL690k17h17_73 : entry false policyL690k17h17 17 17 53382 52181 4 927383 63737 90300 = true := by
  decide +kernel

private theorem partL690k17h17_74 : entry false policyL690k17h17 17 17 52181 51440 4 916929 63737 90300 = true := by
  decide +kernel

private theorem partL690k17h17_75 : entry false policyL690k17h17 17 17 51440 50950 4 910417 63737 90300 = true := by
  decide +kernel

private theorem partL690k17h17_76 : entry false policyL690k17h17 17 17 50950 50635 4 906087 63737 90300 = true := by
  decide +kernel

private theorem partL690k17h17_78 : entry false policyL690k17h17 17 17 50635 49458 4 903291 63737 77018 = true := by
  decide +kernel

private theorem partL690k17h17_79 : entry false policyL690k17h17 17 17 49458 48525 4 892768 63737 77018 = true := by
  decide +kernel

private theorem partL690k17h17_80 : entry false policyL690k17h17 17 17 48525 46559 4 884336 63737 77018 = true := by
  decide +kernel

private theorem partL690k17h17_81 : entry false policyL690k17h17 17 17 46559 42526 4 866302 63737 77018 = true := by
  decide +kernel

private theorem partL690k17h17_82 : entry false policyL690k17h17 17 17 42526 34100 4 828074 63737 77018 = true := by
  decide +kernel

private theorem partL690k17h17_83 : entry false policyL690k17h17 17 17 34100 14814 4 741848 63737 77018 = true := by
  decide +kernel

private theorem chainL690k17h17_84 : ChainAt false policyL690k17h17 17 17 14814 63737 77018 :=
  ChainAt.close (by decide +kernel : min 77018 (Maple.exteriorCost 14814) < 63737)

private theorem partL690k17h17_85 : entry false policyL690k17h17 17 17 50635 49279 4 903291 77018 90300 = true := by
  decide +kernel

private theorem partL690k17h17_86 : entry false policyL690k17h17 17 17 49279 46927 4 891156 77018 90300 = true := by
  decide +kernel

private theorem partL690k17h17_87 : entry false policyL690k17h17 17 17 46927 41844 4 869706 77018 90300 = true := by
  decide +kernel

private theorem partL690k17h17_88 : entry false policyL690k17h17 17 17 41844 30623 4 821434 77018 90300 = true := by
  decide +kernel

private theorem chainL690k17h17_89 : ChainAt false policyL690k17h17 17 17 30623 77018 90300 :=
  ChainAt.close (by decide +kernel : min 90300 (Maple.exteriorCost 30623) < 77018)

private theorem chainL690k17h17_77 : ChainAt false policyL690k17h17 17 17 50635 63737 90300 :=
  ChainAt.split (mid:=77018) (ChainAt.cons partL690k17h17_78 (ChainAt.cons partL690k17h17_79 (ChainAt.cons partL690k17h17_80 (ChainAt.cons partL690k17h17_81 (ChainAt.cons partL690k17h17_82 (ChainAt.cons partL690k17h17_83 (chainL690k17h17_84))))))) (ChainAt.cons partL690k17h17_85 (ChainAt.cons partL690k17h17_86 (ChainAt.cons partL690k17h17_87 (ChainAt.cons partL690k17h17_88 (chainL690k17h17_89)))))

private theorem chainL690k17h17_76 : ChainAt false policyL690k17h17 17 17 50950 63737 90300 :=
  ChainAt.cons partL690k17h17_76 (chainL690k17h17_77)

private theorem partL690k17h17_90 : entry false policyL690k17h17 17 17 55017 53052 4 941431 90300 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_91 : entry false policyL690k17h17 17 17 53052 51165 4 924523 90300 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_92 : entry false policyL690k17h17 17 17 51165 49355 4 907989 90300 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_93 : entry false policyL690k17h17 17 17 49355 45379 4 891840 90300 1000000 = true := by
  decide +kernel

private theorem partL690k17h17_94 : entry false policyL690k17h17 17 17 45379 35681 4 855294 90300 1000000 = true := by
  decide +kernel

private theorem chainL690k17h17_95 : ChainAt false policyL690k17h17 17 17 35681 90300 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 35681) < 90300)

private theorem chainL690k17h17_94 : ChainAt false policyL690k17h17 17 17 45379 90300 1000000 :=
  ChainAt.cons partL690k17h17_94 (chainL690k17h17_95)

private theorem chainL690k17h17_71 : ChainAt false policyL690k17h17 17 17 55017 63737 1000000 :=
  ChainAt.split (mid:=90300) (ChainAt.cons partL690k17h17_72 (ChainAt.cons partL690k17h17_73 (ChainAt.cons partL690k17h17_74 (ChainAt.cons partL690k17h17_75 (chainL690k17h17_76))))) (ChainAt.cons partL690k17h17_90 (ChainAt.cons partL690k17h17_91 (ChainAt.cons partL690k17h17_92 (ChainAt.cons partL690k17h17_93 (chainL690k17h17_94)))))

private theorem chainL690k17h17_14 : ChainAt false policyL690k17h17 17 17 59674 0 1000000 :=
  ChainAt.split (mid:=63737) (ChainAt.cons partL690k17h17_15 (ChainAt.cons partL690k17h17_16 (ChainAt.cons partL690k17h17_17 (ChainAt.cons partL690k17h17_18 (ChainAt.cons partL690k17h17_19 (ChainAt.cons partL690k17h17_20 (chainL690k17h17_21))))))) (ChainAt.cons partL690k17h17_64 (ChainAt.cons partL690k17h17_65 (ChainAt.cons partL690k17h17_66 (ChainAt.cons partL690k17h17_67 (ChainAt.cons partL690k17h17_68 (ChainAt.cons partL690k17h17_69 (ChainAt.cons partL690k17h17_70 (chainL690k17h17_71))))))))

private theorem chainL690k17h17_13 : ChainAt false policyL690k17h17 17 17 59960 0 1000000 :=
  ChainAt.cons partL690k17h17_13 (chainL690k17h17_14)

private theorem coverL690k17h17 : Covers false policyL690k17h17 17 17 :=
  ChainAt.cons partL690k17h17_0 (ChainAt.cons partL690k17h17_1 (ChainAt.cons partL690k17h17_2 (ChainAt.cons partL690k17h17_3 (ChainAt.cons partL690k17h17_4 (ChainAt.cons partL690k17h17_5 (ChainAt.cons partL690k17h17_6 (ChainAt.cons partL690k17h17_7 (ChainAt.cons partL690k17h17_8 (ChainAt.cons partL690k17h17_9 (ChainAt.cons partL690k17h17_10 (ChainAt.cons partL690k17h17_11 (ChainAt.cons partL690k17h17_12 (chainL690k17h17_13)))))))))))))

theorem rangeL690k17h17 : Section 690 696 17 17 :=
  section_of (p:=8921) (u:=100102) (P:=40712) coverL690k17h17 tollL690k17h17 gainL690k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
