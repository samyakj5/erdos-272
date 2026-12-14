module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 661 to 689, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL661k17h17 : Mid.Policy := ⟨661, 689, 8, 5, 9436, 99980, false⟩

private theorem gainL661k17h17 : WorstPoint.Gram.checkGain true 16 39979 661 29 = true := by
  decide +kernel

private theorem tollL661k17h17 : WorstPoint.hitToll policyL661k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL661k17h17_0 : entry false policyL661k17h17 17 17 254000 148160 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_1 : entry false policyL661k17h17 17 17 148160 125411 4 1542865 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_2 : entry false policyL661k17h17 17 17 125411 112952 4 1419739 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_3 : entry false policyL661k17h17 17 17 112952 97994 4 1347535 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_4 : entry false policyL661k17h17 17 17 97994 87637 4 1255361 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_5 : entry false policyL661k17h17 17 17 87637 80907 4 1187343 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_6 : entry false policyL661k17h17 17 17 80907 76266 4 1140969 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_7 : entry false policyL661k17h17 17 17 76266 73212 4 1107853 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_8 : entry false policyL661k17h17 17 17 73212 70968 4 1085511 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_9 : entry false policyL661k17h17 17 17 70968 69516 4 1068795 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_10 : entry false policyL661k17h17 17 17 69516 68503 4 1057837 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_11 : entry false policyL661k17h17 17 17 68503 67872 4 1050125 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_12 : entry false policyL661k17h17 17 17 67872 67462 4 1045293 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_13 : entry false policyL661k17h17 17 17 67462 67223 4 1042139 0 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_15 : entry false policyL661k17h17 17 17 67223 62982 4 1040297 0 72476 = true := by
  decide +kernel

private theorem partL661k17h17_16 : entry false policyL661k17h17 17 17 62982 60722 4 1007051 0 72476 = true := by
  decide +kernel

private theorem partL661k17h17_17 : entry false policyL661k17h17 17 17 60722 59570 4 988875 0 72476 = true := by
  decide +kernel

private theorem partL661k17h17_18 : entry false policyL661k17h17 17 17 59570 58845 4 979481 0 72476 = true := by
  decide +kernel

private theorem partL661k17h17_19 : entry false policyL661k17h17 17 17 58845 58481 4 973521 0 72476 = true := by
  decide +kernel

private theorem partL661k17h17_21 : entry false policyL661k17h17 17 17 58481 56182 4 970515 0 36238 = true := by
  decide +kernel

private theorem partL661k17h17_22 : entry false policyL661k17h17 17 17 56182 55011 4 951311 0 36238 = true := by
  decide +kernel

private theorem partL661k17h17_23 : entry false policyL661k17h17 17 17 55011 54366 4 941379 0 36238 = true := by
  decide +kernel

private theorem partL661k17h17_24 : entry false policyL661k17h17 17 17 54366 53908 5 935863 0 36238 = true := by
  decide +kernel

private theorem partL661k17h17_25 : entry false policyL661k17h17 17 17 53908 53594 5 931925 0 36238 = true := by
  decide +kernel

private theorem partL661k17h17_26 : entry false policyL661k17h17 17 17 53594 53373 5 929217 0 36238 = true := by
  decide +kernel

private theorem partL661k17h17_28 : entry false policyL661k17h17 17 17 53373 51844 5 927305 0 18119 = true := by
  decide +kernel

private theorem partL661k17h17_29 : entry false policyL661k17h17 17 17 51844 50659 5 913973 0 18119 = true := by
  decide +kernel

private theorem partL661k17h17_30 : entry false policyL661k17h17 17 17 50659 49808 5 903505 0 18119 = true := by
  decide +kernel

private theorem partL661k17h17_31 : entry false policyL661k17h17 17 17 49808 49160 5 895911 0 18119 = true := by
  decide +kernel

private theorem partL661k17h17_32 : entry false policyL661k17h17 17 17 49160 48680 5 890085 0 18119 = true := by
  decide +kernel

private theorem partL661k17h17_33 : entry false policyL661k17h17 17 17 48680 48273 5 885743 0 18119 = true := by
  decide +kernel

private theorem partL661k17h17_34 : entry false policyL661k17h17 17 17 48273 47915 5 882047 0 18119 = true := by
  decide +kernel

private theorem partL661k17h17_35 : entry false policyL661k17h17 17 17 47915 47640 5 878781 0 18119 = true := by
  decide +kernel

private theorem partL661k17h17_37 : entry false policyL661k17h17 17 17 47640 46782 5 876265 0 9059 = true := by
  decide +kernel

private theorem partL661k17h17_38 : entry false policyL661k17h17 17 17 46782 45630 4 868366 0 9059 = true := by
  decide +kernel

private theorem partL661k17h17_39 : entry false policyL661k17h17 17 17 45630 43352 4 857648 0 9059 = true := by
  decide +kernel

private theorem partL661k17h17_40 : entry false policyL661k17h17 17 17 43352 38862 4 836046 0 9059 = true := by
  decide +kernel

private theorem partL661k17h17_41 : entry false policyL661k17h17 17 17 38862 29877 4 791738 0 9059 = true := by
  decide +kernel

private theorem partL661k17h17_42 : entry false policyL661k17h17 17 17 29877 11340 4 694600 0 9059 = true := by
  decide +kernel

private theorem partL661k17h17_43 : entry false policyL661k17h17 17 17 11340 0 2 429158 0 9059 = true := by
  decide +kernel

private theorem chainL661k17h17_41 : ChainAt false policyL661k17h17 17 17 38862 0 9059 :=
  ChainAt.cons partL661k17h17_41 (ChainAt.cons partL661k17h17_42 (ChainAt.endAt partL661k17h17_43))

private theorem partL661k17h17_44 : entry false policyL661k17h17 17 17 47640 46610 5 852041 9059 18119 = true := by
  decide +kernel

private theorem partL661k17h17_45 : entry false policyL661k17h17 17 17 46610 44961 4 842060 9059 18119 = true := by
  decide +kernel

private theorem partL661k17h17_46 : entry false policyL661k17h17 17 17 44961 41693 4 825826 9059 18119 = true := by
  decide +kernel

private theorem partL661k17h17_47 : entry false policyL661k17h17 17 17 41693 35225 4 792646 9059 18119 = true := by
  decide +kernel

private theorem partL661k17h17_48 : entry false policyL661k17h17 17 17 35225 22090 4 722358 9059 18119 = true := by
  decide +kernel

private theorem partL661k17h17_49 : entry false policyL661k17h17 17 17 22090 0 3 551692 9059 18119 = true := by
  decide +kernel

private theorem chainL661k17h17_48 : ChainAt false policyL661k17h17 17 17 35225 9059 18119 :=
  ChainAt.cons partL661k17h17_48 (ChainAt.endAt partL661k17h17_49)

private theorem chainL661k17h17_36 : ChainAt false policyL661k17h17 17 17 47640 0 18119 :=
  ChainAt.split (mid:=9059) (ChainAt.cons partL661k17h17_37 (ChainAt.cons partL661k17h17_38 (ChainAt.cons partL661k17h17_39 (ChainAt.cons partL661k17h17_40 (chainL661k17h17_41))))) (ChainAt.cons partL661k17h17_44 (ChainAt.cons partL661k17h17_45 (ChainAt.cons partL661k17h17_46 (ChainAt.cons partL661k17h17_47 (chainL661k17h17_48)))))

private theorem partL661k17h17_50 : entry false policyL661k17h17 17 17 53373 51607 5 882251 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_51 : entry false policyL661k17h17 17 17 51607 50222 5 865317 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_52 : entry false policyL661k17h17 17 17 50222 49230 5 851791 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_53 : entry false policyL661k17h17 17 17 49230 48385 5 841961 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_54 : entry false policyL661k17h17 17 17 48385 47683 5 833493 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_55 : entry false policyL661k17h17 17 17 47683 47112 5 826389 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_56 : entry false policyL661k17h17 17 17 47112 46077 4 820562 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_57 : entry false policyL661k17h17 17 17 46077 44089 4 809888 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_58 : entry false policyL661k17h17 17 17 44089 40061 4 788962 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_59 : entry false policyL661k17h17 17 17 40061 32027 4 744660 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_60 : entry false policyL661k17h17 17 17 32027 15447 4 646722 18119 36238 = true := by
  decide +kernel

private theorem partL661k17h17_61 : entry false policyL661k17h17 17 17 15447 0 2 361174 18119 36238 = true := by
  decide +kernel

private theorem chainL661k17h17_27 : ChainAt false policyL661k17h17 17 17 53373 0 36238 :=
  ChainAt.split (mid:=18119) (ChainAt.cons partL661k17h17_28 (ChainAt.cons partL661k17h17_29 (ChainAt.cons partL661k17h17_30 (ChainAt.cons partL661k17h17_31 (ChainAt.cons partL661k17h17_32 (ChainAt.cons partL661k17h17_33 (ChainAt.cons partL661k17h17_34 (ChainAt.cons partL661k17h17_35 (chainL661k17h17_36))))))))) (ChainAt.cons partL661k17h17_50 (ChainAt.cons partL661k17h17_51 (ChainAt.cons partL661k17h17_52 (ChainAt.cons partL661k17h17_53 (ChainAt.cons partL661k17h17_54 (ChainAt.cons partL661k17h17_55 (ChainAt.cons partL661k17h17_56 (ChainAt.cons partL661k17h17_57 (ChainAt.cons partL661k17h17_58 (ChainAt.cons partL661k17h17_59 (ChainAt.cons partL661k17h17_60 (ChainAt.endAt partL661k17h17_61))))))))))))

private theorem partL661k17h17_62 : entry false policyL661k17h17 17 17 58481 56378 4 882551 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_63 : entry false policyL661k17h17 17 17 56378 54843 5 861423 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_64 : entry false policyL661k17h17 17 17 54843 53625 5 845637 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_65 : entry false policyL661k17h17 17 17 53625 52555 5 832875 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_66 : entry false policyL661k17h17 17 17 52555 51639 5 821485 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_67 : entry false policyL661k17h17 17 17 51639 50929 5 811595 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_68 : entry false policyL661k17h17 17 17 50929 50390 5 803835 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_69 : entry false policyL661k17h17 17 17 50390 49963 5 797889 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_70 : entry false policyL661k17h17 17 17 49963 49576 5 793143 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_71 : entry false policyL661k17h17 17 17 49576 49266 5 788815 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_72 : entry false policyL661k17h17 17 17 49266 48874 5 785329 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_73 : entry false policyL661k17h17 17 17 48874 48546 5 780897 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_74 : entry false policyL661k17h17 17 17 48546 48305 5 777165 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_75 : entry false policyL661k17h17 17 17 48305 48061 5 774411 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_76 : entry false policyL661k17h17 17 17 48061 47832 5 771613 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_77 : entry false policyL661k17h17 17 17 47832 47547 4 768974 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_78 : entry false policyL661k17h17 17 17 47547 46996 4 765678 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_79 : entry false policyL661k17h17 17 17 46996 45913 4 759260 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_80 : entry false policyL661k17h17 17 17 45913 43811 4 746466 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_81 : entry false policyL661k17h17 17 17 43811 39523 4 720910 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_82 : entry false policyL661k17h17 17 17 39523 30809 4 665352 36238 72476 = true := by
  decide +kernel

private theorem partL661k17h17_83 : entry false policyL661k17h17 17 17 30809 11878 4 532068 36238 72476 = true := by
  decide +kernel

private theorem chainL661k17h17_84 : ChainAt false policyL661k17h17 17 17 11878 36238 72476 :=
  ChainAt.close (by decide +kernel : min 72476 (Maple.exteriorCost 11878) < 36238)

private theorem chainL661k17h17_82 : ChainAt false policyL661k17h17 17 17 39523 36238 72476 :=
  ChainAt.cons partL661k17h17_82 (ChainAt.cons partL661k17h17_83 (chainL661k17h17_84))

private theorem chainL661k17h17_68 : ChainAt false policyL661k17h17 17 17 50929 36238 72476 :=
  ChainAt.cons partL661k17h17_68 (ChainAt.cons partL661k17h17_69 (ChainAt.cons partL661k17h17_70 (ChainAt.cons partL661k17h17_71 (ChainAt.cons partL661k17h17_72 (ChainAt.cons partL661k17h17_73 (ChainAt.cons partL661k17h17_74 (ChainAt.cons partL661k17h17_75 (ChainAt.cons partL661k17h17_76 (ChainAt.cons partL661k17h17_77 (ChainAt.cons partL661k17h17_78 (ChainAt.cons partL661k17h17_79 (ChainAt.cons partL661k17h17_80 (ChainAt.cons partL661k17h17_81 (chainL661k17h17_82))))))))))))))

private theorem chainL661k17h17_20 : ChainAt false policyL661k17h17 17 17 58481 0 72476 :=
  ChainAt.split (mid:=36238) (ChainAt.cons partL661k17h17_21 (ChainAt.cons partL661k17h17_22 (ChainAt.cons partL661k17h17_23 (ChainAt.cons partL661k17h17_24 (ChainAt.cons partL661k17h17_25 (ChainAt.cons partL661k17h17_26 (chainL661k17h17_27))))))) (ChainAt.cons partL661k17h17_62 (ChainAt.cons partL661k17h17_63 (ChainAt.cons partL661k17h17_64 (ChainAt.cons partL661k17h17_65 (ChainAt.cons partL661k17h17_66 (ChainAt.cons partL661k17h17_67 (chainL661k17h17_68)))))))

private theorem partL661k17h17_85 : entry false policyL661k17h17 17 17 67223 63091 4 867021 72476 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_86 : entry false policyL661k17h17 17 17 63091 59995 4 819465 72476 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_87 : entry false policyL661k17h17 17 17 59995 56797 5 781497 72476 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_88 : entry false policyL661k17h17 17 17 56797 53379 5 739725 72476 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_89 : entry false policyL661k17h17 17 17 53379 49556 5 691539 72476 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_90 : entry false policyL661k17h17 17 17 49556 45204 5 631991 72476 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_91 : entry false policyL661k17h17 17 17 45204 38015 4 553698 72476 1000000 = true := by
  decide +kernel

private theorem partL661k17h17_92 : entry false policyL661k17h17 17 17 38015 20769 4 370512 72476 1000000 = true := by
  decide +kernel

private theorem chainL661k17h17_93 : ChainAt false policyL661k17h17 17 17 20769 72476 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20769) < 72476)

private theorem chainL661k17h17_14 : ChainAt false policyL661k17h17 17 17 67223 0 1000000 :=
  ChainAt.split (mid:=72476) (ChainAt.cons partL661k17h17_15 (ChainAt.cons partL661k17h17_16 (ChainAt.cons partL661k17h17_17 (ChainAt.cons partL661k17h17_18 (ChainAt.cons partL661k17h17_19 (chainL661k17h17_20)))))) (ChainAt.cons partL661k17h17_85 (ChainAt.cons partL661k17h17_86 (ChainAt.cons partL661k17h17_87 (ChainAt.cons partL661k17h17_88 (ChainAt.cons partL661k17h17_89 (ChainAt.cons partL661k17h17_90 (ChainAt.cons partL661k17h17_91 (ChainAt.cons partL661k17h17_92 (chainL661k17h17_93)))))))))

private theorem chainL661k17h17_13 : ChainAt false policyL661k17h17 17 17 67462 0 1000000 :=
  ChainAt.cons partL661k17h17_13 (chainL661k17h17_14)

private theorem coverL661k17h17 : Covers false policyL661k17h17 17 17 :=
  ChainAt.cons partL661k17h17_0 (ChainAt.cons partL661k17h17_1 (ChainAt.cons partL661k17h17_2 (ChainAt.cons partL661k17h17_3 (ChainAt.cons partL661k17h17_4 (ChainAt.cons partL661k17h17_5 (ChainAt.cons partL661k17h17_6 (ChainAt.cons partL661k17h17_7 (ChainAt.cons partL661k17h17_8 (ChainAt.cons partL661k17h17_9 (ChainAt.cons partL661k17h17_10 (ChainAt.cons partL661k17h17_11 (ChainAt.cons partL661k17h17_12 (chainL661k17h17_13)))))))))))))

theorem rangeL661k17h17 : Section 661 689 17 17 :=
  section_of (p:=9436) (u:=99980) (P:=39979) coverL661k17h17 tollL661k17h17 gainL661k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
