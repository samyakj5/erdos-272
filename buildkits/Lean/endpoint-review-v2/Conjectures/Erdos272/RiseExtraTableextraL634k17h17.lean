module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 634 to 635, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL634k17h17 : Mid.Policy := ⟨634, 635, 7, 4, 9680, 101574, false⟩

private theorem gainextraL634k17h17 : WorstPoint.Gram.checkGain true 16 41008 634 2 = true := by
  decide +kernel

private theorem tollextraL634k17h17 : WorstPoint.hitToll policyextraL634k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL634k17h17_0 : entry false policyextraL634k17h17 17 17 254000 147395 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_1 : entry false policyextraL634k17h17 17 17 147395 126099 4 1538885 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_2 : entry false policyextraL634k17h17 17 17 126099 114556 4 1423619 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_3 : entry false policyextraL634k17h17 17 17 114556 100896 4 1357047 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_4 : entry false policyextraL634k17h17 17 17 100896 91792 4 1273767 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_5 : entry false policyextraL634k17h17 17 17 91792 85798 4 1215089 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_6 : entry false policyextraL634k17h17 17 17 85798 81969 4 1174853 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_7 : entry false policyextraL634k17h17 17 17 81969 79474 4 1148411 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_8 : entry false policyextraL634k17h17 17 17 79474 77592 4 1130847 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_9 : entry false policyextraL634k17h17 17 17 77592 76366 4 1117415 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_10 : entry false policyextraL634k17h17 17 17 76366 75625 4 1108577 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_11 : entry false policyextraL634k17h17 17 17 75625 75179 4 1103203 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_12 : entry false policyextraL634k17h17 17 17 75179 74867 4 1099953 0 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_14 : entry false policyextraL634k17h17 17 17 74867 70344 4 1097675 0 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_15 : entry false policyextraL634k17h17 17 17 70344 68007 4 1064099 0 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_16 : entry false policyextraL634k17h17 17 17 68007 66736 4 1046329 0 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_17 : entry false policyextraL634k17h17 17 17 66736 66100 4 1036535 0 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_18 : entry false policyextraL634k17h17 17 17 66100 65806 4 1031599 0 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_20 : entry false policyextraL634k17h17 17 17 65806 63366 4 1029309 0 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_21 : entry false policyextraL634k17h17 17 17 63366 62099 4 1010107 0 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_22 : entry false policyextraL634k17h17 17 17 62099 61422 4 999989 0 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_23 : entry false policyextraL634k17h17 17 17 61422 61067 4 994541 0 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_25 : entry false policyextraL634k17h17 17 17 61067 59514 5 991671 0 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_26 : entry false policyextraL634k17h17 17 17 59514 58409 5 979021 0 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_27 : entry false policyextraL634k17h17 17 17 58409 57600 5 969921 0 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_28 : entry false policyextraL634k17h17 17 17 57600 56967 5 963203 0 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_29 : entry false policyextraL634k17h17 17 17 56967 56525 5 957913 0 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_30 : entry false policyextraL634k17h17 17 17 56525 56201 5 954201 0 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_31 : entry false policyextraL634k17h17 17 17 56201 55970 5 951473 0 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_33 : entry false policyextraL634k17h17 17 17 55970 55056 5 949521 0 10188 = true := by
  decide +kernel

private theorem partextraL634k17h17_34 : entry false policyextraL634k17h17 17 17 55056 54283 4 941762 0 10188 = true := by
  decide +kernel

private theorem partextraL634k17h17_35 : entry false policyextraL634k17h17 17 17 54283 52870 4 935150 0 10188 = true := by
  decide +kernel

private theorem partextraL634k17h17_36 : entry false policyextraL634k17h17 17 17 52870 50221 4 922940 0 10188 = true := by
  decide +kernel

private theorem partextraL634k17h17_37 : entry false policyextraL634k17h17 17 17 50221 45298 4 899602 0 10188 = true := by
  decide +kernel

private theorem partextraL634k17h17_38 : entry false policyextraL634k17h17 17 17 45298 36010 4 854534 0 10188 = true := by
  decide +kernel

private theorem partextraL634k17h17_39 : entry false policyextraL634k17h17 17 17 36010 17994 4 762254 0 10188 = true := by
  decide +kernel

private theorem partextraL634k17h17_40 : entry false policyextraL634k17h17 17 17 17994 0 2 539768 0 10188 = true := by
  decide +kernel

private theorem partextraL634k17h17_41 : entry false policyextraL634k17h17 17 17 55970 54974 5 926037 10188 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_42 : entry false policyextraL634k17h17 17 17 54974 53783 4 917162 10188 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_43 : entry false policyextraL634k17h17 17 17 53783 51571 4 906436 10188 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_44 : entry false policyextraL634k17h17 17 17 51571 47452 4 886158 10188 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_45 : entry false policyextraL634k17h17 17 17 47452 39727 4 847072 10188 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_46 : entry false policyextraL634k17h17 17 17 39727 24910 4 768254 10188 20377 = true := by
  decide +kernel

private theorem partextraL634k17h17_47 : entry false policyextraL634k17h17 17 17 24910 0 3 587022 10188 20377 = true := by
  decide +kernel

private theorem chainextraL634k17h17_32 : ChainAt false policyextraL634k17h17 17 17 55970 0 20377 :=
  ChainAt.split (mid:=10188) (ChainAt.cons partextraL634k17h17_33 (ChainAt.cons partextraL634k17h17_34 (ChainAt.cons partextraL634k17h17_35 (ChainAt.cons partextraL634k17h17_36 (ChainAt.cons partextraL634k17h17_37 (ChainAt.cons partextraL634k17h17_38 (ChainAt.cons partextraL634k17h17_39 (ChainAt.endAt partextraL634k17h17_40)))))))) (ChainAt.cons partextraL634k17h17_41 (ChainAt.cons partextraL634k17h17_42 (ChainAt.cons partextraL634k17h17_43 (ChainAt.cons partextraL634k17h17_44 (ChainAt.cons partextraL634k17h17_45 (ChainAt.cons partextraL634k17h17_46 (ChainAt.endAt partextraL634k17h17_47)))))))

private theorem chainextraL634k17h17_27 : ChainAt false policyextraL634k17h17 17 17 58409 0 20377 :=
  ChainAt.cons partextraL634k17h17_27 (ChainAt.cons partextraL634k17h17_28 (ChainAt.cons partextraL634k17h17_29 (ChainAt.cons partextraL634k17h17_30 (ChainAt.cons partextraL634k17h17_31 (chainextraL634k17h17_32)))))

private theorem partextraL634k17h17_48 : entry false policyextraL634k17h17 17 17 61067 59433 5 947127 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_49 : entry false policyextraL634k17h17 17 17 59433 58239 5 932535 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_50 : entry false policyextraL634k17h17 17 17 58239 57292 5 921719 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_51 : entry false policyextraL634k17h17 17 17 57292 56592 5 913045 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_52 : entry false policyextraL634k17h17 17 17 56592 56055 5 906579 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_53 : entry false policyextraL634k17h17 17 17 56055 55643 5 901583 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_54 : entry false policyextraL634k17h17 17 17 55643 55221 4 897730 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_55 : entry false policyextraL634k17h17 17 17 55221 54467 4 893768 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_56 : entry false policyextraL634k17h17 17 17 54467 53104 4 886640 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_57 : entry false policyextraL634k17h17 17 17 53104 50515 4 873598 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_58 : entry false policyextraL634k17h17 17 17 50515 45680 4 848246 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_59 : entry false policyextraL634k17h17 17 17 45680 36567 4 798624 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_60 : entry false policyextraL634k17h17 17 17 36567 18813 4 694890 20377 40755 = true := by
  decide +kernel

private theorem partextraL634k17h17_61 : entry false policyextraL634k17h17 17 17 18813 0 2 417656 20377 40755 = true := by
  decide +kernel

private theorem chainextraL634k17h17_50 : ChainAt false policyextraL634k17h17 17 17 58239 20377 40755 :=
  ChainAt.cons partextraL634k17h17_50 (ChainAt.cons partextraL634k17h17_51 (ChainAt.cons partextraL634k17h17_52 (ChainAt.cons partextraL634k17h17_53 (ChainAt.cons partextraL634k17h17_54 (ChainAt.cons partextraL634k17h17_55 (ChainAt.cons partextraL634k17h17_56 (ChainAt.cons partextraL634k17h17_57 (ChainAt.cons partextraL634k17h17_58 (ChainAt.cons partextraL634k17h17_59 (ChainAt.cons partextraL634k17h17_60 (ChainAt.endAt partextraL634k17h17_61)))))))))))

private theorem chainextraL634k17h17_24 : ChainAt false policyextraL634k17h17 17 17 61067 0 40755 :=
  ChainAt.split (mid:=20377) (ChainAt.cons partextraL634k17h17_25 (ChainAt.cons partextraL634k17h17_26 (chainextraL634k17h17_27))) (ChainAt.cons partextraL634k17h17_48 (ChainAt.cons partextraL634k17h17_49 (chainextraL634k17h17_50)))

private theorem partextraL634k17h17_62 : entry false policyextraL634k17h17 17 17 65806 63792 4 941159 40755 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_63 : entry false policyextraL634k17h17 17 17 63792 62601 5 922135 40755 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_64 : entry false policyextraL634k17h17 17 17 62601 61663 5 910679 40755 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_65 : entry false policyextraL634k17h17 17 17 61663 60947 5 901543 40755 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_66 : entry false policyextraL634k17h17 17 17 60947 60420 5 894499 40755 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_67 : entry false policyextraL634k17h17 17 17 60420 60029 5 889277 40755 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_68 : entry false policyextraL634k17h17 17 17 60029 59768 5 885379 40755 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_70 : entry false policyextraL634k17h17 17 17 59768 58014 5 882767 40755 61133 = true := by
  decide +kernel

private theorem partextraL634k17h17_71 : entry false policyextraL634k17h17 17 17 58014 56529 5 864987 40755 61133 = true := by
  decide +kernel

private theorem partextraL634k17h17_72 : entry false policyextraL634k17h17 17 17 56529 55387 5 849609 40755 61133 = true := by
  decide +kernel

private theorem partextraL634k17h17_73 : entry false policyextraL634k17h17 17 17 55387 53821 4 837570 40755 61133 = true := by
  decide +kernel

private theorem partextraL634k17h17_74 : entry false policyextraL634k17h17 17 17 53821 50951 4 820740 40755 61133 = true := by
  decide +kernel

private theorem partextraL634k17h17_75 : entry false policyextraL634k17h17 17 17 50951 45492 4 788856 40755 61133 = true := by
  decide +kernel

private theorem partextraL634k17h17_76 : entry false policyextraL634k17h17 17 17 45492 35080 4 723832 40755 61133 = true := by
  decide +kernel

private theorem partextraL634k17h17_77 : entry false policyextraL634k17h17 17 17 35080 14319 4 576528 40755 61133 = true := by
  decide +kernel

private theorem chainextraL634k17h17_78 : ChainAt false policyextraL634k17h17 17 17 14319 40755 61133 :=
  ChainAt.close (by decide +kernel : min 61133 (Maple.exteriorCost 14319) < 40755)

private theorem partextraL634k17h17_79 : entry false policyextraL634k17h17 17 17 59768 57028 5 819855 61133 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_80 : entry false policyextraL634k17h17 17 17 57028 54583 5 787535 61133 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_81 : entry false policyextraL634k17h17 17 17 54583 51080 4 757300 61133 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_82 : entry false policyextraL634k17h17 17 17 51080 44291 4 711270 61133 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_83 : entry false policyextraL634k17h17 17 17 44291 30946 4 609762 61133 81511 = true := by
  decide +kernel

private theorem partextraL634k17h17_84 : entry false policyextraL634k17h17 17 17 30946 1122 4 270454 61133 81511 = true := by
  decide +kernel

private theorem chainextraL634k17h17_85 : ChainAt false policyextraL634k17h17 17 17 1122 61133 81511 :=
  ChainAt.close (by decide +kernel : min 81511 (Maple.exteriorCost 1122) < 61133)

private theorem chainextraL634k17h17_69 : ChainAt false policyextraL634k17h17 17 17 59768 40755 81511 :=
  ChainAt.split (mid:=61133) (ChainAt.cons partextraL634k17h17_70 (ChainAt.cons partextraL634k17h17_71 (ChainAt.cons partextraL634k17h17_72 (ChainAt.cons partextraL634k17h17_73 (ChainAt.cons partextraL634k17h17_74 (ChainAt.cons partextraL634k17h17_75 (ChainAt.cons partextraL634k17h17_76 (ChainAt.cons partextraL634k17h17_77 (chainextraL634k17h17_78))))))))) (ChainAt.cons partextraL634k17h17_79 (ChainAt.cons partextraL634k17h17_80 (ChainAt.cons partextraL634k17h17_81 (ChainAt.cons partextraL634k17h17_82 (ChainAt.cons partextraL634k17h17_83 (ChainAt.cons partextraL634k17h17_84 (chainextraL634k17h17_85)))))))

private theorem chainextraL634k17h17_19 : ChainAt false policyextraL634k17h17 17 17 65806 0 81511 :=
  ChainAt.split (mid:=40755) (ChainAt.cons partextraL634k17h17_20 (ChainAt.cons partextraL634k17h17_21 (ChainAt.cons partextraL634k17h17_22 (ChainAt.cons partextraL634k17h17_23 (chainextraL634k17h17_24))))) (ChainAt.cons partextraL634k17h17_62 (ChainAt.cons partextraL634k17h17_63 (ChainAt.cons partextraL634k17h17_64 (ChainAt.cons partextraL634k17h17_65 (ChainAt.cons partextraL634k17h17_66 (ChainAt.cons partextraL634k17h17_67 (ChainAt.cons partextraL634k17h17_68 (chainextraL634k17h17_69))))))))

private theorem partextraL634k17h17_86 : entry false policyextraL634k17h17 17 17 74867 70750 4 922769 81511 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_87 : entry false policyextraL634k17h17 17 17 70750 67779 4 877903 81511 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_88 : entry false policyextraL634k17h17 17 17 67779 65338 5 843685 81511 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_89 : entry false policyextraL634k17h17 17 17 65338 62696 5 814217 81511 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_90 : entry false policyextraL634k17h17 17 17 62696 60020 5 780735 81511 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_91 : entry false policyextraL634k17h17 17 17 60020 57204 5 744851 81511 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_92 : entry false policyextraL634k17h17 17 17 57204 53988 5 704511 81511 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_93 : entry false policyextraL634k17h17 17 17 53988 48698 4 654378 81511 1000000 = true := by
  decide +kernel

private theorem partextraL634k17h17_94 : entry false policyextraL634k17h17 17 17 48698 37326 4 558214 81511 1000000 = true := by
  decide +kernel

private theorem chainextraL634k17h17_95 : ChainAt false policyextraL634k17h17 17 17 37326 81511 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 37326) < 81511)

private theorem chainextraL634k17h17_13 : ChainAt false policyextraL634k17h17 17 17 74867 0 1000000 :=
  ChainAt.split (mid:=81511) (ChainAt.cons partextraL634k17h17_14 (ChainAt.cons partextraL634k17h17_15 (ChainAt.cons partextraL634k17h17_16 (ChainAt.cons partextraL634k17h17_17 (ChainAt.cons partextraL634k17h17_18 (chainextraL634k17h17_19)))))) (ChainAt.cons partextraL634k17h17_86 (ChainAt.cons partextraL634k17h17_87 (ChainAt.cons partextraL634k17h17_88 (ChainAt.cons partextraL634k17h17_89 (ChainAt.cons partextraL634k17h17_90 (ChainAt.cons partextraL634k17h17_91 (ChainAt.cons partextraL634k17h17_92 (ChainAt.cons partextraL634k17h17_93 (ChainAt.cons partextraL634k17h17_94 (chainextraL634k17h17_95))))))))))

private theorem coverextraL634k17h17 : Covers false policyextraL634k17h17 17 17 :=
  ChainAt.cons partextraL634k17h17_0 (ChainAt.cons partextraL634k17h17_1 (ChainAt.cons partextraL634k17h17_2 (ChainAt.cons partextraL634k17h17_3 (ChainAt.cons partextraL634k17h17_4 (ChainAt.cons partextraL634k17h17_5 (ChainAt.cons partextraL634k17h17_6 (ChainAt.cons partextraL634k17h17_7 (ChainAt.cons partextraL634k17h17_8 (ChainAt.cons partextraL634k17h17_9 (ChainAt.cons partextraL634k17h17_10 (ChainAt.cons partextraL634k17h17_11 (ChainAt.cons partextraL634k17h17_12 (chainextraL634k17h17_13)))))))))))))

theorem rangeextraL634k17h17 : Section 634 635 17 17 :=
  section_of (p:=9680) (u:=101574) (P:=41008) coverextraL634k17h17 tollextraL634k17h17 gainextraL634k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
