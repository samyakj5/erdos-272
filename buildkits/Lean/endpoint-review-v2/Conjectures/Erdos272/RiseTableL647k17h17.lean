module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 647 to 660, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL647k17h17 : Mid.Policy := ⟨647, 660, 8, 5, 9540, 100700, false⟩

private theorem gainL647k17h17 : WorstPoint.Gram.checkGain true 16 40260 647 14 = true := by
  decide +kernel

private theorem tollL647k17h17 : WorstPoint.hitToll policyL647k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL647k17h17_0 : entry false policyL647k17h17 17 17 254000 147413 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_1 : entry false policyL647k17h17 17 17 147413 125087 4 1538979 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_2 : entry false policyL647k17h17 17 17 125087 113231 4 1417907 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_3 : entry false policyL647k17h17 17 17 113231 99017 4 1349195 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_4 : entry false policyL647k17h17 17 17 99017 89107 4 1261881 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_5 : entry false policyL647k17h17 17 17 89107 82522 4 1197233 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_6 : entry false policyL647k17h17 17 17 82522 78097 4 1152267 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_7 : entry false policyL647k17h17 17 17 78097 75329 4 1121035 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_8 : entry false policyL647k17h17 17 17 75329 73304 4 1101047 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_9 : entry false policyL647k17h17 17 17 73304 72018 4 1086191 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_10 : entry false policyL647k17h17 17 17 72018 71113 4 1076649 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_11 : entry false policyL647k17h17 17 17 71113 70549 4 1069883 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_12 : entry false policyL647k17h17 17 17 70549 70208 4 1065645 0 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_14 : entry false policyL647k17h17 17 17 70208 65864 4 1063073 0 75981 = true := by
  decide +kernel

private theorem partL647k17h17_15 : entry false policyL647k17h17 17 17 65864 63588 4 1029761 0 75981 = true := by
  decide +kernel

private theorem partL647k17h17_16 : entry false policyL647k17h17 17 17 63588 62427 4 1011869 0 75981 = true := by
  decide +kernel

private theorem partL647k17h17_17 : entry false policyL647k17h17 17 17 62427 61794 4 1002617 0 75981 = true := by
  decide +kernel

private theorem partL647k17h17_18 : entry false policyL647k17h17 17 17 61794 61404 4 997537 0 75981 = true := by
  decide +kernel

private theorem partL647k17h17_20 : entry false policyL647k17h17 17 17 61404 59054 4 994395 0 37990 = true := by
  decide +kernel

private theorem partL647k17h17_21 : entry false policyL647k17h17 17 17 59054 57849 4 975243 0 37990 = true := by
  decide +kernel

private theorem partL647k17h17_22 : entry false policyL647k17h17 17 17 57849 57202 4 965275 0 37990 = true := by
  decide +kernel

private theorem partL647k17h17_23 : entry false policyL647k17h17 17 17 57202 56826 4 959879 0 37990 = true := by
  decide +kernel

private theorem partL647k17h17_24 : entry false policyL647k17h17 17 17 56826 56544 5 956731 0 37990 = true := by
  decide +kernel

private theorem partL647k17h17_26 : entry false policyL647k17h17 17 17 56544 54966 5 954361 0 18995 = true := by
  decide +kernel

private theorem partL647k17h17_27 : entry false policyL647k17h17 17 17 54966 53838 5 940995 0 18995 = true := by
  decide +kernel

private theorem partL647k17h17_28 : entry false policyL647k17h17 17 17 53838 52991 5 931323 0 18995 = true := by
  decide +kernel

private theorem partL647k17h17_29 : entry false policyL647k17h17 17 17 52991 52373 5 923993 0 18995 = true := by
  decide +kernel

private theorem partL647k17h17_30 : entry false policyL647k17h17 17 17 52373 51884 5 918607 0 18995 = true := by
  decide +kernel

private theorem partL647k17h17_31 : entry false policyL647k17h17 17 17 51884 51507 5 914325 0 18995 = true := by
  decide +kernel

private theorem partL647k17h17_32 : entry false policyL647k17h17 17 17 51507 51202 5 911009 0 18995 = true := by
  decide +kernel

private theorem partL647k17h17_34 : entry false policyL647k17h17 17 17 51202 50320 5 908317 0 9497 = true := by
  decide +kernel

private theorem partL647k17h17_35 : entry false policyL647k17h17 17 17 50320 48828 4 900486 0 9497 = true := by
  decide +kernel

private theorem partL647k17h17_36 : entry false policyL647k17h17 17 17 48828 45976 4 887084 0 9497 = true := by
  decide +kernel

private theorem partL647k17h17_37 : entry false policyL647k17h17 17 17 45976 40498 4 860882 0 9497 = true := by
  decide +kernel

private theorem partL647k17h17_38 : entry false policyL647k17h17 17 17 40498 29867 4 808166 0 9497 = true := by
  decide +kernel

private theorem partL647k17h17_39 : entry false policyL647k17h17 17 17 29867 8384 4 694484 0 9497 = true := by
  decide +kernel

private theorem partL647k17h17_40 : entry false policyL647k17h17 17 17 8384 0 2 369458 0 9497 = true := by
  decide +kernel

private theorem partL647k17h17_41 : entry false policyL647k17h17 17 17 51202 50159 5 884529 9497 18995 = true := by
  decide +kernel

private theorem partL647k17h17_42 : entry false policyL647k17h17 17 17 50159 48169 4 874796 9497 18995 = true := by
  decide +kernel

private theorem partL647k17h17_43 : entry false policyL647k17h17 17 17 48169 44385 4 855914 9497 18995 = true := by
  decide +kernel

private theorem partL647k17h17_44 : entry false policyL647k17h17 17 17 44385 37108 4 818778 9497 18995 = true := by
  decide +kernel

private theorem partL647k17h17_45 : entry false policyL647k17h17 17 17 37108 22731 4 741996 9497 18995 = true := by
  decide +kernel

private theorem partL647k17h17_46 : entry false policyL647k17h17 17 17 22731 0 3 558926 9497 18995 = true := by
  decide +kernel

private theorem chainL647k17h17_33 : ChainAt false policyL647k17h17 17 17 51202 0 18995 :=
  ChainAt.split (mid:=9497) (ChainAt.cons partL647k17h17_34 (ChainAt.cons partL647k17h17_35 (ChainAt.cons partL647k17h17_36 (ChainAt.cons partL647k17h17_37 (ChainAt.cons partL647k17h17_38 (ChainAt.cons partL647k17h17_39 (ChainAt.endAt partL647k17h17_40))))))) (ChainAt.cons partL647k17h17_41 (ChainAt.cons partL647k17h17_42 (ChainAt.cons partL647k17h17_43 (ChainAt.cons partL647k17h17_44 (ChainAt.cons partL647k17h17_45 (ChainAt.endAt partL647k17h17_46))))))

private theorem chainL647k17h17_27 : ChainAt false policyL647k17h17 17 17 54966 0 18995 :=
  ChainAt.cons partL647k17h17_27 (ChainAt.cons partL647k17h17_28 (ChainAt.cons partL647k17h17_29 (ChainAt.cons partL647k17h17_30 (ChainAt.cons partL647k17h17_31 (ChainAt.cons partL647k17h17_32 (chainL647k17h17_33))))))

private theorem partL647k17h17_47 : entry false policyL647k17h17 17 17 56544 54810 5 909631 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_48 : entry false policyL647k17h17 17 17 54810 53533 5 893509 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_49 : entry false policyL647k17h17 17 17 53533 52548 5 881437 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_50 : entry false policyL647k17h17 17 17 52548 51783 5 872005 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_51 : entry false policyL647k17h17 17 17 51783 51174 5 864607 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_52 : entry false policyL647k17h17 17 17 51174 50311 4 858668 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_53 : entry false policyL647k17h17 17 17 50311 48669 4 850178 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_54 : entry false policyL647k17h17 17 17 48669 45512 4 833774 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_55 : entry false policyL647k17h17 17 17 45512 39403 4 801240 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_56 : entry false policyL647k17h17 17 17 39403 27411 4 733962 18995 37990 = true := by
  decide +kernel

private theorem partL647k17h17_57 : entry false policyL647k17h17 17 17 27411 2753 4 577902 18995 37990 = true := by
  decide +kernel

private theorem chainL647k17h17_58 : ChainAt false policyL647k17h17 17 17 2753 18995 37990 :=
  ChainAt.close (by decide +kernel : min 37990 (Maple.exteriorCost 2753) < 18995)

private theorem chainL647k17h17_48 : ChainAt false policyL647k17h17 17 17 54810 18995 37990 :=
  ChainAt.cons partL647k17h17_48 (ChainAt.cons partL647k17h17_49 (ChainAt.cons partL647k17h17_50 (ChainAt.cons partL647k17h17_51 (ChainAt.cons partL647k17h17_52 (ChainAt.cons partL647k17h17_53 (ChainAt.cons partL647k17h17_54 (ChainAt.cons partL647k17h17_55 (ChainAt.cons partL647k17h17_56 (ChainAt.cons partL647k17h17_57 (chainL647k17h17_58))))))))))

private theorem chainL647k17h17_25 : ChainAt false policyL647k17h17 17 17 56544 0 37990 :=
  ChainAt.split (mid:=18995) (ChainAt.cons partL647k17h17_26 (chainL647k17h17_27)) (ChainAt.cons partL647k17h17_47 (chainL647k17h17_48))

private theorem partL647k17h17_59 : entry false policyL647k17h17 17 17 61404 59304 4 906417 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_60 : entry false policyL647k17h17 17 17 59304 57921 5 885853 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_61 : entry false policyL647k17h17 17 17 57921 56903 5 872019 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_62 : entry false policyL647k17h17 17 17 56903 55904 5 861679 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_63 : entry false policyL647k17h17 17 17 55904 55145 5 851397 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_64 : entry false policyL647k17h17 17 17 55145 54508 5 843495 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_65 : entry false policyL647k17h17 17 17 54508 53997 5 836797 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_66 : entry false policyL647k17h17 17 17 53997 53591 5 831383 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_67 : entry false policyL647k17h17 17 17 53591 53281 5 827051 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_68 : entry false policyL647k17h17 17 17 53281 53029 5 823729 37990 75981 = true := by
  decide +kernel

private theorem partL647k17h17_70 : entry false policyL647k17h17 17 17 53029 51500 5 821015 37990 56985 = true := by
  decide +kernel

private theorem partL647k17h17_71 : entry false policyL647k17h17 17 17 51500 49992 4 804338 37990 56985 = true := by
  decide +kernel

private theorem partL647k17h17_72 : entry false policyL647k17h17 17 17 49992 47099 4 787506 37990 56985 = true := by
  decide +kernel

private theorem partL647k17h17_73 : entry false policyL647k17h17 17 17 47099 41505 4 754042 37990 56985 = true := by
  decide +kernel

private theorem partL647k17h17_74 : entry false policyL647k17h17 17 17 41505 30438 4 684104 37990 56985 = true := by
  decide +kernel

private theorem partL647k17h17_75 : entry false policyL647k17h17 17 17 30438 7532 4 513762 37990 56985 = true := by
  decide +kernel

private theorem chainL647k17h17_76 : ChainAt false policyL647k17h17 17 17 7532 37990 56985 :=
  ChainAt.close (by decide +kernel : min 56985 (Maple.exteriorCost 7532) < 37990)

private theorem partL647k17h17_77 : entry false policyL647k17h17 17 17 53029 50224 5 754019 56985 75981 = true := by
  decide +kernel

private theorem partL647k17h17_78 : entry false policyL647k17h17 17 17 50224 46246 4 717748 56985 75981 = true := by
  decide +kernel

private theorem partL647k17h17_79 : entry false policyL647k17h17 17 17 46246 38398 4 662190 56985 75981 = true := by
  decide +kernel

private theorem partL647k17h17_80 : entry false policyL647k17h17 17 17 38398 22207 4 531270 56985 75981 = true := by
  decide +kernel

private theorem chainL647k17h17_81 : ChainAt false policyL647k17h17 17 17 22207 56985 75981 :=
  ChainAt.close (by decide +kernel : min 75981 (Maple.exteriorCost 22207) < 56985)

private theorem chainL647k17h17_69 : ChainAt false policyL647k17h17 17 17 53029 37990 75981 :=
  ChainAt.split (mid:=56985) (ChainAt.cons partL647k17h17_70 (ChainAt.cons partL647k17h17_71 (ChainAt.cons partL647k17h17_72 (ChainAt.cons partL647k17h17_73 (ChainAt.cons partL647k17h17_74 (ChainAt.cons partL647k17h17_75 (chainL647k17h17_76))))))) (ChainAt.cons partL647k17h17_77 (ChainAt.cons partL647k17h17_78 (ChainAt.cons partL647k17h17_79 (ChainAt.cons partL647k17h17_80 (chainL647k17h17_81)))))

private theorem chainL647k17h17_66 : ChainAt false policyL647k17h17 17 17 53997 37990 75981 :=
  ChainAt.cons partL647k17h17_66 (ChainAt.cons partL647k17h17_67 (ChainAt.cons partL647k17h17_68 (chainL647k17h17_69)))

private theorem chainL647k17h17_19 : ChainAt false policyL647k17h17 17 17 61404 0 75981 :=
  ChainAt.split (mid:=37990) (ChainAt.cons partL647k17h17_20 (ChainAt.cons partL647k17h17_21 (ChainAt.cons partL647k17h17_22 (ChainAt.cons partL647k17h17_23 (ChainAt.cons partL647k17h17_24 (chainL647k17h17_25)))))) (ChainAt.cons partL647k17h17_59 (ChainAt.cons partL647k17h17_60 (ChainAt.cons partL647k17h17_61 (ChainAt.cons partL647k17h17_62 (ChainAt.cons partL647k17h17_63 (ChainAt.cons partL647k17h17_64 (ChainAt.cons partL647k17h17_65 (chainL647k17h17_66))))))))

private theorem partL647k17h17_82 : entry false policyL647k17h17 17 17 70208 66071 4 889039 75981 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_83 : entry false policyL647k17h17 17 17 66071 62991 4 842463 75981 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_84 : entry false policyL647k17h17 17 17 62991 60110 5 805625 75981 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_85 : entry false policyL647k17h17 17 17 60110 57117 5 769171 75981 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_86 : entry false policyL647k17h17 17 17 57117 53950 5 728851 75981 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_87 : entry false policyL647k17h17 17 17 53950 50328 5 682843 75981 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_88 : entry false policyL647k17h17 17 17 50328 45162 4 624730 75981 1000000 = true := by
  decide +kernel

private theorem partL647k17h17_89 : entry false policyL647k17h17 17 17 45162 33745 4 526426 75981 1000000 = true := by
  decide +kernel

private theorem chainL647k17h17_90 : ChainAt false policyL647k17h17 17 17 33745 75981 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 33745) < 75981)

private theorem chainL647k17h17_13 : ChainAt false policyL647k17h17 17 17 70208 0 1000000 :=
  ChainAt.split (mid:=75981) (ChainAt.cons partL647k17h17_14 (ChainAt.cons partL647k17h17_15 (ChainAt.cons partL647k17h17_16 (ChainAt.cons partL647k17h17_17 (ChainAt.cons partL647k17h17_18 (chainL647k17h17_19)))))) (ChainAt.cons partL647k17h17_82 (ChainAt.cons partL647k17h17_83 (ChainAt.cons partL647k17h17_84 (ChainAt.cons partL647k17h17_85 (ChainAt.cons partL647k17h17_86 (ChainAt.cons partL647k17h17_87 (ChainAt.cons partL647k17h17_88 (ChainAt.cons partL647k17h17_89 (chainL647k17h17_90)))))))))

private theorem coverL647k17h17 : Covers false policyL647k17h17 17 17 :=
  ChainAt.cons partL647k17h17_0 (ChainAt.cons partL647k17h17_1 (ChainAt.cons partL647k17h17_2 (ChainAt.cons partL647k17h17_3 (ChainAt.cons partL647k17h17_4 (ChainAt.cons partL647k17h17_5 (ChainAt.cons partL647k17h17_6 (ChainAt.cons partL647k17h17_7 (ChainAt.cons partL647k17h17_8 (ChainAt.cons partL647k17h17_9 (ChainAt.cons partL647k17h17_10 (ChainAt.cons partL647k17h17_11 (ChainAt.cons partL647k17h17_12 (chainL647k17h17_13)))))))))))))

theorem rangeL647k17h17 : Section 647 660 17 17 :=
  section_of (p:=9540) (u:=100700) (P:=40260) coverL647k17h17 tollL647k17h17 gainL647k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
