module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 575 to 589, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL575k15h15 : Mid.Policy := ⟨575, 589, 29, 15, 9594, 99603, false⟩

private theorem gainextraL575k15h15 : WorstPoint.Gram.checkGain true 14 33499 575 15 = true := by
  decide +kernel

private theorem tollextraL575k15h15 : WorstPoint.crestToll policyextraL575k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL575k15h15_0 : entry false policyextraL575k15h15 15 15 254000 156911 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_1 : entry false policyextraL575k15h15 15 15 156911 134893 3 1588481 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_2 : entry false policyextraL575k15h15 15 15 134893 123873 3 1473113 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_3 : entry false policyextraL575k15h15 15 15 123873 112718 3 1411825 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_4 : entry false policyextraL575k15h15 15 15 112718 101362 4 1346943 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_5 : entry false policyextraL575k15h15 15 15 101362 92129 4 1277497 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_6 : entry false policyextraL575k15h15 15 15 92129 84980 4 1218113 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_7 : entry false policyextraL575k15h15 15 15 84980 79446 4 1170055 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_8 : entry false policyextraL575k15h15 15 15 79446 75291 4 1131449 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_9 : entry false policyextraL575k15h15 15 15 75291 72250 4 1101571 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_10 : entry false policyextraL575k15h15 15 15 72250 69937 4 1079177 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_11 : entry false policyextraL575k15h15 15 15 69937 68201 4 1061827 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_12 : entry false policyextraL575k15h15 15 15 68201 66865 4 1048615 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_13 : entry false policyextraL575k15h15 15 15 66865 65903 4 1038333 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_14 : entry false policyextraL575k15h15 15 15 65903 65082 4 1030865 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_15 : entry false policyextraL575k15h15 15 15 65082 64535 4 1024449 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_16 : entry false policyextraL575k15h15 15 15 64535 64148 4 1020151 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_17 : entry false policyextraL575k15h15 15 15 64148 63896 4 1017101 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_19 : entry false policyextraL575k15h15 15 15 63896 59348 4 1015109 0 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_20 : entry false policyextraL575k15h15 15 15 59348 56459 4 978459 0 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_21 : entry false policyextraL575k15h15 15 15 56459 54668 4 954447 0 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_22 : entry false policyextraL575k15h15 15 15 54668 53521 4 939249 0 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_23 : entry false policyextraL575k15h15 15 15 53521 52841 4 929387 0 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_24 : entry false policyextraL575k15h15 15 15 52841 52404 4 923489 0 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_25 : entry false policyextraL575k15h15 15 15 52404 52066 4 919679 0 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_27 : entry false policyextraL575k15h15 15 15 52066 49617 4 916721 0 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_28 : entry false policyextraL575k15h15 15 15 49617 48127 4 894997 0 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_29 : entry false policyextraL575k15h15 15 15 48127 47199 4 881517 0 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_30 : entry false policyextraL575k15h15 15 15 47199 46602 4 873015 0 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_31 : entry false policyextraL575k15h15 15 15 46602 46190 4 867501 0 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_32 : entry false policyextraL575k15h15 15 15 46190 45948 4 863677 0 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_34 : entry false policyextraL575k15h15 15 15 45948 44527 4 861421 0 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_35 : entry false policyextraL575k15h15 15 15 44527 43597 4 848059 0 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_36 : entry false policyextraL575k15h15 15 15 43597 43021 4 839197 0 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_37 : entry false policyextraL575k15h15 15 15 43021 42673 4 833663 0 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_39 : entry false policyextraL575k15h15 15 15 42673 41865 4 830299 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_40 : entry false policyextraL575k15h15 15 15 41865 41290 4 822439 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_41 : entry false policyextraL575k15h15 15 15 41290 40895 4 816799 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_42 : entry false policyextraL575k15h15 15 15 40895 40689 4 812903 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_43 : entry false policyextraL575k15h15 15 15 40689 40526 4 810863 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_44 : entry false policyextraL575k15h15 15 15 40526 40313 4 923049732292 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_45 : entry false policyextraL575k15h15 15 15 40313 39906 4 924027731150 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_46 : entry false policyextraL575k15h15 15 15 39906 39143 4 925895728954 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_47 : entry false policyextraL575k15h15 15 15 39143 37693 4 929405724788 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_48 : entry false policyextraL575k15h15 15 15 37693 34881 4 936095716682 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_49 : entry false policyextraL575k15h15 15 15 34881 29409 4 949145700204 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_50 : entry false policyextraL575k15h15 15 15 29409 18450 4 974825664788 0 8575 = true := by
  decide +kernel

private theorem partextraL575k15h15_51 : entry false policyextraL575k15h15 15 15 18450 0 3 1074975622298 0 8575 = true := by
  decide +kernel

private theorem chainextraL575k15h15_41 : ChainAt false policyextraL575k15h15 15 15 41290 0 8575 :=
  ChainAt.cons partextraL575k15h15_41 (ChainAt.cons partextraL575k15h15_42 (ChainAt.cons partextraL575k15h15_43 (ChainAt.cons partextraL575k15h15_44 (ChainAt.cons partextraL575k15h15_45 (ChainAt.cons partextraL575k15h15_46 (ChainAt.cons partextraL575k15h15_47 (ChainAt.cons partextraL575k15h15_48 (ChainAt.cons partextraL575k15h15_49 (ChainAt.cons partextraL575k15h15_50 (ChainAt.endAt partextraL575k15h15_51))))))))))

private theorem partextraL575k15h15_52 : entry false policyextraL575k15h15 15 15 42673 41891 4 805029 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_53 : entry false policyextraL575k15h15 15 15 41891 41321 4 797007 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_54 : entry false policyextraL575k15h15 15 15 41321 40959 4 791107 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_55 : entry false policyextraL575k15h15 15 15 40959 40755 4 787337 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_56 : entry false policyextraL575k15h15 15 15 40755 40641 4 785203 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_57 : entry false policyextraL575k15h15 15 15 40641 40412 4 888811672818 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_58 : entry false policyextraL575k15h15 15 15 40412 39983 4 889855671456 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_59 : entry false policyextraL575k15h15 15 15 39983 39171 4 891813668888 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_60 : entry false policyextraL575k15h15 15 15 39171 37598 4 895525663956 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_61 : entry false policyextraL575k15h15 15 15 37598 34530 4 902737654134 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_62 : entry false policyextraL575k15h15 15 15 34530 28506 4 916891633868 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_63 : entry false policyextraL575k15h15 15 15 28506 16392 4 945027588904 8575 17150 = true := by
  decide +kernel

private theorem partextraL575k15h15_64 : entry false policyextraL575k15h15 15 15 16392 0 3 1050533512098 8575 17150 = true := by
  decide +kernel

private theorem chainextraL575k15h15_54 : ChainAt false policyextraL575k15h15 15 15 41321 8575 17150 :=
  ChainAt.cons partextraL575k15h15_54 (ChainAt.cons partextraL575k15h15_55 (ChainAt.cons partextraL575k15h15_56 (ChainAt.cons partextraL575k15h15_57 (ChainAt.cons partextraL575k15h15_58 (ChainAt.cons partextraL575k15h15_59 (ChainAt.cons partextraL575k15h15_60 (ChainAt.cons partextraL575k15h15_61 (ChainAt.cons partextraL575k15h15_62 (ChainAt.cons partextraL575k15h15_63 (ChainAt.endAt partextraL575k15h15_64))))))))))

private theorem chainextraL575k15h15_38 : ChainAt false policyextraL575k15h15 15 15 42673 0 17150 :=
  ChainAt.split (mid:=8575) (ChainAt.cons partextraL575k15h15_39 (ChainAt.cons partextraL575k15h15_40 (chainextraL575k15h15_41))) (ChainAt.cons partextraL575k15h15_52 (ChainAt.cons partextraL575k15h15_53 (chainextraL575k15h15_54)))

private theorem partextraL575k15h15_65 : entry false policyextraL575k15h15 15 15 45948 44693 4 812347 17150 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_66 : entry false policyextraL575k15h15 15 15 44693 43820 4 799265 17150 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_67 : entry false policyextraL575k15h15 15 15 43820 43292 4 790031 17150 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_68 : entry false policyextraL575k15h15 15 15 43292 42954 4 784391 17150 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_69 : entry false policyextraL575k15h15 15 15 42954 42732 4 780757 17150 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_71 : entry false policyextraL575k15h15 15 15 42732 41902 4 778361 17150 25725 = true := by
  decide +kernel

private theorem partextraL575k15h15_72 : entry false policyextraL575k15h15 15 15 41902 41305 4 769335 17150 25725 = true := by
  decide +kernel

private theorem partextraL575k15h15_73 : entry false policyextraL575k15h15 15 15 41305 40841 5 762771 17150 25725 = true := by
  decide +kernel

private theorem partextraL575k15h15_74 : entry false policyextraL575k15h15 15 15 40841 40459 5 757629 17150 25725 = true := by
  decide +kernel

private theorem partextraL575k15h15_75 : entry false policyextraL575k15h15 15 15 40459 39903 4 856085609452 17150 25725 = true := by
  decide +kernel

private theorem partextraL575k15h15_76 : entry false policyextraL575k15h15 15 15 39903 38850 4 858607605726 17150 25725 = true := by
  decide +kernel

private theorem partextraL575k15h15_77 : entry false policyextraL575k15h15 15 15 38850 36782 4 863393598526 17150 25725 = true := by
  decide +kernel

private theorem partextraL575k15h15_78 : entry false policyextraL575k15h15 15 15 36782 32715 4 872831583804 17150 25725 = true := by
  decide +kernel

private theorem partextraL575k15h15_79 : entry false policyextraL575k15h15 15 15 32715 24588 4 891543552270 17150 25725 = true := by
  decide +kernel

private theorem partextraL575k15h15_80 : entry false policyextraL575k15h15 15 15 24588 7857 4 929557475188 17150 25725 = true := by
  decide +kernel

private theorem chainextraL575k15h15_81 : ChainAt false policyextraL575k15h15 15 15 7857 17150 25725 :=
  ChainAt.close (by decide +kernel : min 25725 (Maple.exteriorCost 7857) < 17150)

private theorem chainextraL575k15h15_72 : ChainAt false policyextraL575k15h15 15 15 41902 17150 25725 :=
  ChainAt.cons partextraL575k15h15_72 (ChainAt.cons partextraL575k15h15_73 (ChainAt.cons partextraL575k15h15_74 (ChainAt.cons partextraL575k15h15_75 (ChainAt.cons partextraL575k15h15_76 (ChainAt.cons partextraL575k15h15_77 (ChainAt.cons partextraL575k15h15_78 (ChainAt.cons partextraL575k15h15_79 (ChainAt.cons partextraL575k15h15_80 (chainextraL575k15h15_81)))))))))

private theorem partextraL575k15h15_82 : entry false policyextraL575k15h15 15 15 42732 41803 4 748675 25725 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_83 : entry false policyextraL575k15h15 15 15 41803 40980 5 737871 25725 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_84 : entry false policyextraL575k15h15 15 15 40980 40239 5 728153 25725 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_85 : entry false policyextraL575k15h15 15 15 40239 39284 4 823673542954 25725 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_86 : entry false policyextraL575k15h15 15 15 39284 37428 4 827985535656 25725 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_87 : entry false policyextraL575k15h15 15 15 37428 33754 4 836393520886 25725 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_88 : entry false policyextraL575k15h15 15 15 33754 26325 4 853157489048 25725 34301 = true := by
  decide +kernel

private theorem partextraL575k15h15_89 : entry false policyextraL575k15h15 15 15 26325 10969 4 887555409960 25725 34301 = true := by
  decide +kernel

private theorem chainextraL575k15h15_90 : ChainAt false policyextraL575k15h15 15 15 10969 25725 34301 :=
  ChainAt.close (by decide +kernel : min 34301 (Maple.exteriorCost 10969) < 25725)

private theorem chainextraL575k15h15_83 : ChainAt false policyextraL575k15h15 15 15 41803 25725 34301 :=
  ChainAt.cons partextraL575k15h15_83 (ChainAt.cons partextraL575k15h15_84 (ChainAt.cons partextraL575k15h15_85 (ChainAt.cons partextraL575k15h15_86 (ChainAt.cons partextraL575k15h15_87 (ChainAt.cons partextraL575k15h15_88 (ChainAt.cons partextraL575k15h15_89 (chainextraL575k15h15_90)))))))

private theorem chainextraL575k15h15_70 : ChainAt false policyextraL575k15h15 15 15 42732 17150 34301 :=
  ChainAt.split (mid:=25725) (ChainAt.cons partextraL575k15h15_71 (chainextraL575k15h15_72)) (ChainAt.cons partextraL575k15h15_82 (chainextraL575k15h15_83))

private theorem chainextraL575k15h15_33 : ChainAt false policyextraL575k15h15 15 15 45948 0 34301 :=
  ChainAt.split (mid:=17150) (ChainAt.cons partextraL575k15h15_34 (ChainAt.cons partextraL575k15h15_35 (ChainAt.cons partextraL575k15h15_36 (ChainAt.cons partextraL575k15h15_37 (chainextraL575k15h15_38))))) (ChainAt.cons partextraL575k15h15_65 (ChainAt.cons partextraL575k15h15_66 (ChainAt.cons partextraL575k15h15_67 (ChainAt.cons partextraL575k15h15_68 (ChainAt.cons partextraL575k15h15_69 (chainextraL575k15h15_70))))))

private theorem chainextraL575k15h15_27 : ChainAt false policyextraL575k15h15 15 15 52066 0 34301 :=
  ChainAt.cons partextraL575k15h15_27 (ChainAt.cons partextraL575k15h15_28 (ChainAt.cons partextraL575k15h15_29 (ChainAt.cons partextraL575k15h15_30 (ChainAt.cons partextraL575k15h15_31 (ChainAt.cons partextraL575k15h15_32 (chainextraL575k15h15_33))))))

private theorem partextraL575k15h15_91 : entry false policyextraL575k15h15 15 15 52066 49916 4 823173 34301 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_92 : entry false policyextraL575k15h15 15 15 49916 48506 4 799897 34301 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_93 : entry false policyextraL575k15h15 15 15 48506 47580 4 784217 34301 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_94 : entry false policyextraL575k15h15 15 15 47580 46897 4 773731 34301 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_95 : entry false policyextraL575k15h15 15 15 46897 46448 4 765893 34301 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_96 : entry false policyextraL575k15h15 15 15 46448 46104 4 760693 34301 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_98 : entry false policyextraL575k15h15 15 15 46104 44659 4 756681 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_99 : entry false policyextraL575k15h15 15 15 44659 43630 4 739569 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_100 : entry false policyextraL575k15h15 15 15 43630 42929 4 727111 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_101 : entry false policyextraL575k15h15 15 15 42929 42494 4 718485 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_102 : entry false policyextraL575k15h15 15 15 42494 42159 5 713075 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_103 : entry false policyextraL575k15h15 15 15 42159 41798 5 708877 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_104 : entry false policyextraL575k15h15 15 15 41798 41387 5 704321 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_105 : entry false policyextraL575k15h15 15 15 41387 40983 5 699095 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_106 : entry false policyextraL575k15h15 15 15 40983 40617 5 693915 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_107 : entry false policyextraL575k15h15 15 15 40617 40241 5 689183 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_108 : entry false policyextraL575k15h15 15 15 40241 39914 5 684285 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_109 : entry false policyextraL575k15h15 15 15 39914 39623 5 679993 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_110 : entry false policyextraL575k15h15 15 15 39623 39342 5 676149 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_111 : entry false policyextraL575k15h15 15 15 39342 39056 5 672413 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_112 : entry false policyextraL575k15h15 15 15 39056 38697 5 668585 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_113 : entry false policyextraL575k15h15 15 15 38697 38366 5 663747 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_114 : entry false policyextraL575k15h15 15 15 38366 37857 4 798833458082 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_115 : entry false policyextraL575k15h15 15 15 37857 36863 4 801127453392 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_116 : entry false policyextraL575k15h15 15 15 36863 34935 4 805615443996 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_117 : entry false policyextraL575k15h15 15 15 34935 31147 4 814353424782 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_118 : entry false policyextraL575k15h15 15 15 31147 23408 4 831647382422 34301 51452 = true := by
  decide +kernel

private theorem partextraL575k15h15_119 : entry false policyextraL575k15h15 15 15 23408 4540 4 396372 34301 51452 = true := by
  decide +kernel

private theorem chainextraL575k15h15_120 : ChainAt false policyextraL575k15h15 15 15 4540 34301 51452 :=
  ChainAt.close (by decide +kernel : min 51452 (Maple.exteriorCost 4540) < 34301)

private theorem chainextraL575k15h15_119 : ChainAt false policyextraL575k15h15 15 15 23408 34301 51452 :=
  ChainAt.cons partextraL575k15h15_119 (chainextraL575k15h15_120)

private theorem chainextraL575k15h15_105 : ChainAt false policyextraL575k15h15 15 15 41387 34301 51452 :=
  ChainAt.cons partextraL575k15h15_105 (ChainAt.cons partextraL575k15h15_106 (ChainAt.cons partextraL575k15h15_107 (ChainAt.cons partextraL575k15h15_108 (ChainAt.cons partextraL575k15h15_109 (ChainAt.cons partextraL575k15h15_110 (ChainAt.cons partextraL575k15h15_111 (ChainAt.cons partextraL575k15h15_112 (ChainAt.cons partextraL575k15h15_113 (ChainAt.cons partextraL575k15h15_114 (ChainAt.cons partextraL575k15h15_115 (ChainAt.cons partextraL575k15h15_116 (ChainAt.cons partextraL575k15h15_117 (ChainAt.cons partextraL575k15h15_118 (chainextraL575k15h15_119))))))))))))))

private theorem partextraL575k15h15_121 : entry false policyextraL575k15h15 15 15 46104 44182 4 687111 51452 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_122 : entry false policyextraL575k15h15 15 15 44182 42460 5 659975 51452 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_123 : entry false policyextraL575k15h15 15 15 42460 40735 5 634479 51452 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_124 : entry false policyextraL575k15h15 15 15 40735 38865 5 607639 51452 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_125 : entry false policyextraL575k15h15 15 15 38865 36685 5 576813 51452 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_126 : entry false policyextraL575k15h15 15 15 36685 33484 4 740177278280 51452 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_127 : entry false policyextraL575k15h15 15 15 33484 26416 4 473944 51452 68603 = true := by
  decide +kernel

private theorem partextraL575k15h15_128 : entry false policyextraL575k15h15 15 15 26416 5974 4 786695040668 51452 68603 = true := by
  decide +kernel

private theorem chainextraL575k15h15_129 : ChainAt false policyextraL575k15h15 15 15 5974 51452 68603 :=
  ChainAt.close (by decide +kernel : min 68603 (Maple.exteriorCost 5974) < 51452)

private theorem chainextraL575k15h15_128 : ChainAt false policyextraL575k15h15 15 15 26416 51452 68603 :=
  ChainAt.cons partextraL575k15h15_128 (chainextraL575k15h15_129)

private theorem chainextraL575k15h15_97 : ChainAt false policyextraL575k15h15 15 15 46104 34301 68603 :=
  ChainAt.split (mid:=51452) (ChainAt.cons partextraL575k15h15_98 (ChainAt.cons partextraL575k15h15_99 (ChainAt.cons partextraL575k15h15_100 (ChainAt.cons partextraL575k15h15_101 (ChainAt.cons partextraL575k15h15_102 (ChainAt.cons partextraL575k15h15_103 (ChainAt.cons partextraL575k15h15_104 (chainextraL575k15h15_105)))))))) (ChainAt.cons partextraL575k15h15_121 (ChainAt.cons partextraL575k15h15_122 (ChainAt.cons partextraL575k15h15_123 (ChainAt.cons partextraL575k15h15_124 (ChainAt.cons partextraL575k15h15_125 (ChainAt.cons partextraL575k15h15_126 (ChainAt.cons partextraL575k15h15_127 (chainextraL575k15h15_128))))))))

private theorem chainextraL575k15h15_91 : ChainAt false policyextraL575k15h15 15 15 52066 34301 68603 :=
  ChainAt.cons partextraL575k15h15_91 (ChainAt.cons partextraL575k15h15_92 (ChainAt.cons partextraL575k15h15_93 (ChainAt.cons partextraL575k15h15_94 (ChainAt.cons partextraL575k15h15_95 (ChainAt.cons partextraL575k15h15_96 (chainextraL575k15h15_97))))))

private theorem chainextraL575k15h15_26 : ChainAt false policyextraL575k15h15 15 15 52066 0 68603 :=
  ChainAt.split (mid:=34301) (chainextraL575k15h15_27) (chainextraL575k15h15_91)

private theorem partextraL575k15h15_130 : entry false policyextraL575k15h15 15 15 63896 59672 4 842875 68603 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_131 : entry false policyextraL575k15h15 15 15 59672 56044 4 792939 68603 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_132 : entry false policyextraL575k15h15 15 15 56044 52849 4 746771 68603 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_133 : entry false policyextraL575k15h15 15 15 52849 50041 4 702977 68603 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_134 : entry false policyextraL575k15h15 15 15 50041 47479 4 661455 68603 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_135 : entry false policyextraL575k15h15 15 15 47479 45040 5 620443 68603 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_136 : entry false policyextraL575k15h15 15 15 45040 41847 5 577833 68603 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_137 : entry false policyextraL575k15h15 15 15 41847 37324 5 514777 68603 1000000 = true := by
  decide +kernel

private theorem partextraL575k15h15_138 : entry false policyextraL575k15h15 15 15 37324 30068 4 671707072114 68603 1000000 = true := by
  decide +kernel

private theorem chainextraL575k15h15_139 : ChainAt false policyextraL575k15h15 15 15 30068 68603 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 30068) < 68603)

private theorem chainextraL575k15h15_138 : ChainAt false policyextraL575k15h15 15 15 37324 68603 1000000 :=
  ChainAt.cons partextraL575k15h15_138 (chainextraL575k15h15_139)

private theorem chainextraL575k15h15_18 : ChainAt false policyextraL575k15h15 15 15 63896 0 1000000 :=
  ChainAt.split (mid:=68603) (ChainAt.cons partextraL575k15h15_19 (ChainAt.cons partextraL575k15h15_20 (ChainAt.cons partextraL575k15h15_21 (ChainAt.cons partextraL575k15h15_22 (ChainAt.cons partextraL575k15h15_23 (ChainAt.cons partextraL575k15h15_24 (ChainAt.cons partextraL575k15h15_25 (chainextraL575k15h15_26)))))))) (ChainAt.cons partextraL575k15h15_130 (ChainAt.cons partextraL575k15h15_131 (ChainAt.cons partextraL575k15h15_132 (ChainAt.cons partextraL575k15h15_133 (ChainAt.cons partextraL575k15h15_134 (ChainAt.cons partextraL575k15h15_135 (ChainAt.cons partextraL575k15h15_136 (ChainAt.cons partextraL575k15h15_137 (chainextraL575k15h15_138)))))))))

private theorem chainextraL575k15h15_13 : ChainAt false policyextraL575k15h15 15 15 66865 0 1000000 :=
  ChainAt.cons partextraL575k15h15_13 (ChainAt.cons partextraL575k15h15_14 (ChainAt.cons partextraL575k15h15_15 (ChainAt.cons partextraL575k15h15_16 (ChainAt.cons partextraL575k15h15_17 (chainextraL575k15h15_18)))))

private theorem coverextraL575k15h15 : Covers false policyextraL575k15h15 15 15 :=
  ChainAt.cons partextraL575k15h15_0 (ChainAt.cons partextraL575k15h15_1 (ChainAt.cons partextraL575k15h15_2 (ChainAt.cons partextraL575k15h15_3 (ChainAt.cons partextraL575k15h15_4 (ChainAt.cons partextraL575k15h15_5 (ChainAt.cons partextraL575k15h15_6 (ChainAt.cons partextraL575k15h15_7 (ChainAt.cons partextraL575k15h15_8 (ChainAt.cons partextraL575k15h15_9 (ChainAt.cons partextraL575k15h15_10 (ChainAt.cons partextraL575k15h15_11 (ChainAt.cons partextraL575k15h15_12 (chainextraL575k15h15_13)))))))))))))

theorem rangeextraL575k15h15 : Section 575 589 15 15 :=
  section_of (k:=15) (H:=15) (N:=575) (M:=589) (p:=9594) (u:=99603) (P:=33499) coverextraL575k15h15 tollextraL575k15h15 gainextraL575k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
