module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 661 to 689, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL661k17h17 : Mid.Policy := ⟨661, 689, 7, 4, 9436, 99980, false⟩

private theorem gainextraL661k17h17 : WorstPoint.Gram.checkGain true 16 39979 661 29 = true := by
  decide +kernel

private theorem tollextraL661k17h17 : WorstPoint.hitToll policyextraL661k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL661k17h17_0 : entry false policyextraL661k17h17 17 17 254000 148967 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_1 : entry false policyextraL661k17h17 17 17 148967 126618 4 1547051 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_2 : entry false policyextraL661k17h17 17 17 126618 114407 4 1426539 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_3 : entry false policyextraL661k17h17 17 17 114407 99898 4 1356167 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_4 : entry false policyextraL661k17h17 17 17 99898 89978 4 1267467 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_5 : entry false policyextraL661k17h17 17 17 89978 83138 4 1203055 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_6 : entry false policyextraL661k17h17 17 17 83138 78659 4 1156549 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_7 : entry false policyextraL661k17h17 17 17 78659 75462 4 1125051 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_8 : entry false policyextraL661k17h17 17 17 75462 73496 4 1102015 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_9 : entry false policyextraL661k17h17 17 17 73496 71992 4 1087607 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_10 : entry false policyextraL661k17h17 17 17 71992 70948 4 1076455 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_11 : entry false policyextraL661k17h17 17 17 70948 70311 4 1068645 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_12 : entry false policyextraL661k17h17 17 17 70311 69918 4 1063851 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_13 : entry false policyextraL661k17h17 17 17 69918 69632 4 1060883 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_14 : entry false policyextraL661k17h17 17 17 69632 69379 4 1058717 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_16 : entry false policyextraL661k17h17 17 17 69379 65057 4 1056797 0 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_17 : entry false policyextraL661k17h17 17 17 65057 62825 4 1023453 0 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_18 : entry false policyextraL661k17h17 17 17 62825 61606 4 1005799 0 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_19 : entry false policyextraL661k17h17 17 17 61606 60994 4 996025 0 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_20 : entry false policyextraL661k17h17 17 17 60994 60640 4 991081 0 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_22 : entry false policyextraL661k17h17 17 17 60640 58296 4 988209 0 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_23 : entry false policyextraL661k17h17 17 17 58296 56971 4 968985 0 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_24 : entry false policyextraL661k17h17 17 17 56971 56297 4 957945 0 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_25 : entry false policyextraL661k17h17 17 17 56297 55949 4 952281 0 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_27 : entry false policyextraL661k17h17 17 17 55949 54554 4 949343 0 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_28 : entry false policyextraL661k17h17 17 17 54554 53450 5 937473 0 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_29 : entry false policyextraL661k17h17 17 17 53450 52641 5 927973 0 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_30 : entry false policyextraL661k17h17 17 17 52641 51998 5 920947 0 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_31 : entry false policyextraL661k17h17 17 17 51998 51495 5 915325 0 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_32 : entry false policyextraL661k17h17 17 17 51495 51141 5 910903 0 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_33 : entry false policyextraL661k17h17 17 17 51141 50878 5 907777 0 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_35 : entry false policyextraL661k17h17 17 17 50878 50000 5 905449 0 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_36 : entry false policyextraL661k17h17 17 17 50000 49325 5 897629 0 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_37 : entry false policyextraL661k17h17 17 17 49325 48820 5 891571 0 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_38 : entry false policyextraL661k17h17 17 17 48820 48410 5 887011 0 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_39 : entry false policyextraL661k17h17 17 17 48410 48060 5 883293 0 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_40 : entry false policyextraL661k17h17 17 17 48060 47784 5 880105 0 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_42 : entry false policyextraL661k17h17 17 17 47784 47269 5 877585 0 4687 = true := by
  decide +kernel

private theorem partextraL661k17h17_43 : entry false policyextraL661k17h17 17 17 47269 46312 4 872858 0 4687 = true := by
  decide +kernel

private theorem partextraL661k17h17_44 : entry false policyextraL661k17h17 17 17 46312 44492 4 864010 0 4687 = true := by
  decide +kernel

private theorem partextraL661k17h17_45 : entry false policyextraL661k17h17 17 17 44492 40847 4 846926 0 4687 = true := by
  decide +kernel

private theorem partextraL661k17h17_46 : entry false policyextraL661k17h17 17 17 40847 33654 4 811626 0 4687 = true := by
  decide +kernel

private theorem partextraL661k17h17_47 : entry false policyextraL661k17h17 17 17 33654 18983 4 737002 0 4687 = true := by
  decide +kernel

private theorem partextraL661k17h17_48 : entry false policyextraL661k17h17 17 17 18983 0 3 554316 0 4687 = true := by
  decide +kernel

private theorem partextraL661k17h17_49 : entry false policyextraL661k17h17 17 17 47784 47142 4 865298 4687 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_50 : entry false policyextraL661k17h17 17 17 47142 45887 4 859254 4687 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_51 : entry false policyextraL661k17h17 17 17 45887 43487 4 847310 4687 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_52 : entry false policyextraL661k17h17 17 17 43487 38698 4 823984 4687 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_53 : entry false policyextraL661k17h17 17 17 38698 29130 4 775306 4687 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_54 : entry false policyextraL661k17h17 17 17 29130 9287 4 667306 4687 9375 = true := by
  decide +kernel

private theorem partextraL661k17h17_55 : entry false policyextraL661k17h17 17 17 9287 0 2 346018 4687 9375 = true := by
  decide +kernel

private theorem chainextraL661k17h17_41 : ChainAt false policyextraL661k17h17 17 17 47784 0 9375 :=
  ChainAt.split (mid:=4687) (ChainAt.cons partextraL661k17h17_42 (ChainAt.cons partextraL661k17h17_43 (ChainAt.cons partextraL661k17h17_44 (ChainAt.cons partextraL661k17h17_45 (ChainAt.cons partextraL661k17h17_46 (ChainAt.cons partextraL661k17h17_47 (ChainAt.endAt partextraL661k17h17_48))))))) (ChainAt.cons partextraL661k17h17_49 (ChainAt.cons partextraL661k17h17_50 (ChainAt.cons partextraL661k17h17_51 (ChainAt.cons partextraL661k17h17_52 (ChainAt.cons partextraL661k17h17_53 (ChainAt.cons partextraL661k17h17_54 (ChainAt.endAt partextraL661k17h17_55)))))))

private theorem partextraL661k17h17_56 : entry false policyextraL661k17h17 17 17 50878 49861 5 881835 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_57 : entry false policyextraL661k17h17 17 17 49861 49048 5 872321 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_58 : entry false policyextraL661k17h17 17 17 49048 48431 5 864637 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_59 : entry false policyextraL661k17h17 17 17 48431 47930 5 858759 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_60 : entry false policyextraL661k17h17 17 17 47930 47519 4 853956 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_61 : entry false policyextraL661k17h17 17 17 47519 46727 4 849994 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_62 : entry false policyextraL661k17h17 17 17 46727 45193 4 842306 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_63 : entry false policyextraL661k17h17 17 17 45193 42150 4 827208 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_64 : entry false policyextraL661k17h17 17 17 42150 36131 4 796388 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_65 : entry false policyextraL661k17h17 17 17 36131 23975 4 731492 9375 18751 = true := by
  decide +kernel

private theorem partextraL661k17h17_66 : entry false policyextraL661k17h17 17 17 23975 0 4 577786 9375 18751 = true := by
  decide +kernel

private theorem chainextraL661k17h17_62 : ChainAt false policyextraL661k17h17 17 17 46727 9375 18751 :=
  ChainAt.cons partextraL661k17h17_62 (ChainAt.cons partextraL661k17h17_63 (ChainAt.cons partextraL661k17h17_64 (ChainAt.cons partextraL661k17h17_65 (ChainAt.endAt partextraL661k17h17_66))))

private theorem chainextraL661k17h17_34 : ChainAt false policyextraL661k17h17 17 17 50878 0 18751 :=
  ChainAt.split (mid:=9375) (ChainAt.cons partextraL661k17h17_35 (ChainAt.cons partextraL661k17h17_36 (ChainAt.cons partextraL661k17h17_37 (ChainAt.cons partextraL661k17h17_38 (ChainAt.cons partextraL661k17h17_39 (ChainAt.cons partextraL661k17h17_40 (chainextraL661k17h17_41))))))) (ChainAt.cons partextraL661k17h17_56 (ChainAt.cons partextraL661k17h17_57 (ChainAt.cons partextraL661k17h17_58 (ChainAt.cons partextraL661k17h17_59 (ChainAt.cons partextraL661k17h17_60 (ChainAt.cons partextraL661k17h17_61 (chainextraL661k17h17_62)))))))

private theorem chainextraL661k17h17_27 : ChainAt false policyextraL661k17h17 17 17 55949 0 18751 :=
  ChainAt.cons partextraL661k17h17_27 (ChainAt.cons partextraL661k17h17_28 (ChainAt.cons partextraL661k17h17_29 (ChainAt.cons partextraL661k17h17_30 (ChainAt.cons partextraL661k17h17_31 (ChainAt.cons partextraL661k17h17_32 (ChainAt.cons partextraL661k17h17_33 (chainextraL661k17h17_34)))))))

private theorem partextraL661k17h17_67 : entry false policyextraL661k17h17 17 17 55949 54385 5 904753 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_68 : entry false policyextraL661k17h17 17 17 54385 53110 5 890149 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_69 : entry false policyextraL661k17h17 17 17 53110 52133 5 878057 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_70 : entry false policyextraL661k17h17 17 17 52133 51344 5 868669 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_71 : entry false policyextraL661k17h17 17 17 51344 50761 5 861011 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_72 : entry false policyextraL661k17h17 17 17 50761 50333 5 855305 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_73 : entry false policyextraL661k17h17 17 17 50333 50019 5 851091 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_74 : entry false policyextraL661k17h17 17 17 50019 49715 5 847985 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_75 : entry false policyextraL661k17h17 17 17 49715 49493 5 844967 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_76 : entry false policyextraL661k17h17 17 17 49493 49271 5 842755 18751 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_78 : entry false policyextraL661k17h17 17 17 49271 48303 5 840537 18751 28126 = true := by
  decide +kernel

private theorem partextraL661k17h17_79 : entry false policyextraL661k17h17 17 17 48303 47495 5 830797 18751 28126 = true := by
  decide +kernel

private theorem partextraL661k17h17_80 : entry false policyextraL661k17h17 17 17 47495 46247 4 822572 18751 28126 = true := by
  decide +kernel

private theorem partextraL661k17h17_81 : entry false policyextraL661k17h17 17 17 46247 43833 4 809696 18751 28126 = true := by
  decide +kernel

private theorem partextraL661k17h17_82 : entry false policyextraL661k17h17 17 17 43833 38995 4 784158 18751 28126 = true := by
  decide +kernel

private theorem partextraL661k17h17_83 : entry false policyextraL661k17h17 17 17 38995 29354 4 730136 18751 28126 = true := by
  decide +kernel

private theorem partextraL661k17h17_84 : entry false policyextraL661k17h17 17 17 29354 9230 4 607326 18751 28126 = true := by
  decide +kernel

private theorem chainextraL661k17h17_85 : ChainAt false policyextraL661k17h17 17 17 9230 18751 28126 :=
  ChainAt.close (by decide +kernel : min 28126 (Maple.exteriorCost 9230) < 18751)

private theorem chainextraL661k17h17_81 : ChainAt false policyextraL661k17h17 17 17 46247 18751 28126 :=
  ChainAt.cons partextraL661k17h17_81 (ChainAt.cons partextraL661k17h17_82 (ChainAt.cons partextraL661k17h17_83 (ChainAt.cons partextraL661k17h17_84 (chainextraL661k17h17_85))))

private theorem partextraL661k17h17_86 : entry false policyextraL661k17h17 17 17 49271 47914 5 812111 28126 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_87 : entry false policyextraL661k17h17 17 17 47914 46575 4 797546 28126 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_88 : entry false policyextraL661k17h17 17 17 46575 43970 4 782886 28126 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_89 : entry false policyextraL661k17h17 17 17 43970 38750 4 753482 28126 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_90 : entry false policyextraL661k17h17 17 17 38750 28209 4 690450 28126 37502 = true := by
  decide +kernel

private theorem partextraL661k17h17_91 : entry false policyextraL661k17h17 17 17 28209 6027 4 538514 28126 37502 = true := by
  decide +kernel

private theorem chainextraL661k17h17_92 : ChainAt false policyextraL661k17h17 17 17 6027 28126 37502 :=
  ChainAt.close (by decide +kernel : min 37502 (Maple.exteriorCost 6027) < 28126)

private theorem chainextraL661k17h17_89 : ChainAt false policyextraL661k17h17 17 17 43970 28126 37502 :=
  ChainAt.cons partextraL661k17h17_89 (ChainAt.cons partextraL661k17h17_90 (ChainAt.cons partextraL661k17h17_91 (chainextraL661k17h17_92)))

private theorem chainextraL661k17h17_77 : ChainAt false policyextraL661k17h17 17 17 49271 18751 37502 :=
  ChainAt.split (mid:=28126) (ChainAt.cons partextraL661k17h17_78 (ChainAt.cons partextraL661k17h17_79 (ChainAt.cons partextraL661k17h17_80 (chainextraL661k17h17_81)))) (ChainAt.cons partextraL661k17h17_86 (ChainAt.cons partextraL661k17h17_87 (ChainAt.cons partextraL661k17h17_88 (chainextraL661k17h17_89))))

private theorem chainextraL661k17h17_67 : ChainAt false policyextraL661k17h17 17 17 55949 18751 37502 :=
  ChainAt.cons partextraL661k17h17_67 (ChainAt.cons partextraL661k17h17_68 (ChainAt.cons partextraL661k17h17_69 (ChainAt.cons partextraL661k17h17_70 (ChainAt.cons partextraL661k17h17_71 (ChainAt.cons partextraL661k17h17_72 (ChainAt.cons partextraL661k17h17_73 (ChainAt.cons partextraL661k17h17_74 (ChainAt.cons partextraL661k17h17_75 (ChainAt.cons partextraL661k17h17_76 (chainextraL661k17h17_77))))))))))

private theorem chainextraL661k17h17_26 : ChainAt false policyextraL661k17h17 17 17 55949 0 37502 :=
  ChainAt.split (mid:=18751) (chainextraL661k17h17_27) (chainextraL661k17h17_67)

private theorem partextraL661k17h17_93 : entry false policyextraL661k17h17 17 17 60640 58545 4 900307 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_94 : entry false policyextraL661k17h17 17 17 58545 57240 5 879661 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_95 : entry false policyextraL661k17h17 17 17 57240 56175 5 866527 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_96 : entry false policyextraL661k17h17 17 17 56175 55367 5 855643 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_97 : entry false policyextraL661k17h17 17 17 55367 54714 5 847285 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_98 : entry false policyextraL661k17h17 17 17 54714 54216 5 840461 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_99 : entry false policyextraL661k17h17 17 17 54216 53747 5 835217 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_100 : entry false policyextraL661k17h17 17 17 53747 53362 5 830245 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_101 : entry false policyextraL661k17h17 17 17 53362 52974 5 826137 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_102 : entry false policyextraL661k17h17 17 17 52974 52645 5 821975 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_103 : entry false policyextraL661k17h17 17 17 52645 52405 5 818429 37502 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_105 : entry false policyextraL661k17h17 17 17 52405 50883 5 815831 37502 56253 = true := by
  decide +kernel

private theorem partextraL661k17h17_106 : entry false policyextraL661k17h17 17 17 50883 49647 5 799135 37502 56253 = true := by
  decide +kernel

private theorem partextraL661k17h17_107 : entry false policyextraL661k17h17 17 17 49647 48617 5 785285 37502 56253 = true := by
  decide +kernel

private theorem partextraL661k17h17_108 : entry false policyextraL661k17h17 17 17 48617 47699 5 773535 37502 56253 = true := by
  decide +kernel

private theorem partextraL661k17h17_109 : entry false policyextraL661k17h17 17 17 47699 46252 4 762890 37502 56253 = true := by
  decide +kernel

private theorem partextraL661k17h17_110 : entry false policyextraL661k17h17 17 17 46252 43419 4 745768 37502 56253 = true := by
  decide +kernel

private theorem partextraL661k17h17_111 : entry false policyextraL661k17h17 17 17 43419 37697 4 710908 37502 56253 = true := by
  decide +kernel

private theorem partextraL661k17h17_112 : entry false policyextraL661k17h17 17 17 37697 25943 4 633868 37502 56253 = true := by
  decide +kernel

private theorem partextraL661k17h17_113 : entry false policyextraL661k17h17 17 17 25943 178 4 425620 37502 56253 = true := by
  decide +kernel

private theorem chainextraL661k17h17_114 : ChainAt false policyextraL661k17h17 17 17 178 37502 56253 :=
  ChainAt.close (by decide +kernel : min 56253 (Maple.exteriorCost 178) < 37502)

private theorem chainextraL661k17h17_112 : ChainAt false policyextraL661k17h17 17 17 37697 37502 56253 :=
  ChainAt.cons partextraL661k17h17_112 (ChainAt.cons partextraL661k17h17_113 (chainextraL661k17h17_114))

private theorem partextraL661k17h17_115 : entry false policyextraL661k17h17 17 17 52405 49587 5 749043 56253 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_116 : entry false policyextraL661k17h17 17 17 49587 47073 5 712387 56253 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_117 : entry false policyextraL661k17h17 17 17 47073 43572 4 677670 56253 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_118 : entry false policyextraL661k17h17 17 17 43572 36398 4 625398 56253 75005 = true := by
  decide +kernel

private theorem partextraL661k17h17_119 : entry false policyextraL661k17h17 17 17 36398 21053 4 496498 56253 75005 = true := by
  decide +kernel

private theorem chainextraL661k17h17_120 : ChainAt false policyextraL661k17h17 17 17 21053 56253 75005 :=
  ChainAt.close (by decide +kernel : min 75005 (Maple.exteriorCost 21053) < 56253)

private theorem chainextraL661k17h17_104 : ChainAt false policyextraL661k17h17 17 17 52405 37502 75005 :=
  ChainAt.split (mid:=56253) (ChainAt.cons partextraL661k17h17_105 (ChainAt.cons partextraL661k17h17_106 (ChainAt.cons partextraL661k17h17_107 (ChainAt.cons partextraL661k17h17_108 (ChainAt.cons partextraL661k17h17_109 (ChainAt.cons partextraL661k17h17_110 (ChainAt.cons partextraL661k17h17_111 (chainextraL661k17h17_112)))))))) (ChainAt.cons partextraL661k17h17_115 (ChainAt.cons partextraL661k17h17_116 (ChainAt.cons partextraL661k17h17_117 (ChainAt.cons partextraL661k17h17_118 (ChainAt.cons partextraL661k17h17_119 (chainextraL661k17h17_120))))))

private theorem chainextraL661k17h17_98 : ChainAt false policyextraL661k17h17 17 17 54714 37502 75005 :=
  ChainAt.cons partextraL661k17h17_98 (ChainAt.cons partextraL661k17h17_99 (ChainAt.cons partextraL661k17h17_100 (ChainAt.cons partextraL661k17h17_101 (ChainAt.cons partextraL661k17h17_102 (ChainAt.cons partextraL661k17h17_103 (chainextraL661k17h17_104))))))

private theorem chainextraL661k17h17_21 : ChainAt false policyextraL661k17h17 17 17 60640 0 75005 :=
  ChainAt.split (mid:=37502) (ChainAt.cons partextraL661k17h17_22 (ChainAt.cons partextraL661k17h17_23 (ChainAt.cons partextraL661k17h17_24 (ChainAt.cons partextraL661k17h17_25 (chainextraL661k17h17_26))))) (ChainAt.cons partextraL661k17h17_93 (ChainAt.cons partextraL661k17h17_94 (ChainAt.cons partextraL661k17h17_95 (ChainAt.cons partextraL661k17h17_96 (ChainAt.cons partextraL661k17h17_97 (chainextraL661k17h17_98))))))

private theorem partextraL661k17h17_121 : entry false policyextraL661k17h17 17 17 69379 65282 4 882957 75005 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_122 : entry false policyextraL661k17h17 17 17 65282 62259 4 836567 75005 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_123 : entry false policyextraL661k17h17 17 17 62259 59658 5 800211 75005 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_124 : entry false policyextraL661k17h17 17 17 59658 56711 5 767207 75005 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_125 : entry false policyextraL661k17h17 17 17 56711 53540 5 727529 75005 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_126 : entry false policyextraL661k17h17 17 17 53540 49958 5 681513 75005 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_127 : entry false policyextraL661k17h17 17 17 49958 45737 5 624159 75005 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_128 : entry false policyextraL661k17h17 17 17 45737 38671 4 545964 75005 1000000 = true := by
  decide +kernel

private theorem partextraL661k17h17_129 : entry false policyextraL661k17h17 17 17 38671 21584 4 356186 75005 1000000 = true := by
  decide +kernel

private theorem chainextraL661k17h17_130 : ChainAt false policyextraL661k17h17 17 17 21584 75005 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 21584) < 75005)

private theorem chainextraL661k17h17_15 : ChainAt false policyextraL661k17h17 17 17 69379 0 1000000 :=
  ChainAt.split (mid:=75005) (ChainAt.cons partextraL661k17h17_16 (ChainAt.cons partextraL661k17h17_17 (ChainAt.cons partextraL661k17h17_18 (ChainAt.cons partextraL661k17h17_19 (ChainAt.cons partextraL661k17h17_20 (chainextraL661k17h17_21)))))) (ChainAt.cons partextraL661k17h17_121 (ChainAt.cons partextraL661k17h17_122 (ChainAt.cons partextraL661k17h17_123 (ChainAt.cons partextraL661k17h17_124 (ChainAt.cons partextraL661k17h17_125 (ChainAt.cons partextraL661k17h17_126 (ChainAt.cons partextraL661k17h17_127 (ChainAt.cons partextraL661k17h17_128 (ChainAt.cons partextraL661k17h17_129 (chainextraL661k17h17_130))))))))))

private theorem chainextraL661k17h17_13 : ChainAt false policyextraL661k17h17 17 17 69918 0 1000000 :=
  ChainAt.cons partextraL661k17h17_13 (ChainAt.cons partextraL661k17h17_14 (chainextraL661k17h17_15))

private theorem coverextraL661k17h17 : Covers false policyextraL661k17h17 17 17 :=
  ChainAt.cons partextraL661k17h17_0 (ChainAt.cons partextraL661k17h17_1 (ChainAt.cons partextraL661k17h17_2 (ChainAt.cons partextraL661k17h17_3 (ChainAt.cons partextraL661k17h17_4 (ChainAt.cons partextraL661k17h17_5 (ChainAt.cons partextraL661k17h17_6 (ChainAt.cons partextraL661k17h17_7 (ChainAt.cons partextraL661k17h17_8 (ChainAt.cons partextraL661k17h17_9 (ChainAt.cons partextraL661k17h17_10 (ChainAt.cons partextraL661k17h17_11 (ChainAt.cons partextraL661k17h17_12 (chainextraL661k17h17_13)))))))))))))

theorem rangeextraL661k17h17 : Section 661 689 17 17 :=
  section_of (p:=9436) (u:=99980) (P:=39979) coverextraL661k17h17 tollextraL661k17h17 gainextraL661k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
