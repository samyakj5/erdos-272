module

public import Conjectures.Erdos272.RiseLiteChain

/-! Refined column bounds for boards 640 to 646, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL640k17h17 : Mid.Policy := ⟨640, 646, 8, 5, 9618, 101037, false⟩

private theorem gainL640k17h17 : WorstPoint.Gram.checkGain true 16 40308 640 7 = true := by
  decide +kernel

private theorem tollL640k17h17 : WorstPoint.hitToll policyL640k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL640k17h17_0 : entry false policyL640k17h17 17 17 254000 147637 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_1 : entry false policyL640k17h17 17 17 147637 125788 4 1540145 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_2 : entry false policyL640k17h17 17 17 125788 114055 4 1421867 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_3 : entry false policyL640k17h17 17 17 114055 100002 4 1354083 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_4 : entry false policyL640k17h17 17 17 100002 90378 4 1268125 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_5 : entry false policyL640k17h17 17 17 90378 83937 4 1205719 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_6 : entry false policyL640k17h17 17 17 83937 79654 4 1162077 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_7 : entry false policyL640k17h17 17 17 79654 76933 4 1132123 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_8 : entry false policyL640k17h17 17 17 76933 74945 4 1112673 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_9 : entry false policyL640k17h17 17 17 74945 73695 4 1098245 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_10 : entry false policyL640k17h17 17 17 73695 72838 4 1089075 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_11 : entry false policyL640k17h17 17 17 72838 72316 4 1082743 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_12 : entry false policyL640k17h17 17 17 72316 71991 4 1078867 0 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_14 : entry false policyL640k17h17 17 17 71991 67593 4 1076447 0 78089 = true := by
  decide +kernel

private theorem partL640k17h17_15 : entry false policyL640k17h17 17 17 67593 65211 4 1043149 0 78089 = true := by
  decide +kernel

private theorem partL640k17h17_16 : entry false policyL640k17h17 17 17 65211 64031 4 1024659 0 78089 = true := by
  decide +kernel

private theorem partL640k17h17_17 : entry false policyL640k17h17 17 17 64031 63415 4 1015375 0 78089 = true := by
  decide +kernel

private theorem partL640k17h17_18 : entry false policyL640k17h17 17 17 63415 63038 4 1010495 0 78089 = true := by
  decide +kernel

private theorem partL640k17h17_20 : entry false policyL640k17h17 17 17 63038 60675 4 1007497 0 39044 = true := by
  decide +kernel

private theorem partL640k17h17_21 : entry false policyL640k17h17 17 17 60675 59435 4 988493 0 39044 = true := by
  decide +kernel

private theorem partL640k17h17_22 : entry false policyL640k17h17 17 17 59435 58805 4 978373 0 39044 = true := by
  decide +kernel

private theorem partL640k17h17_23 : entry false policyL640k17h17 17 17 58805 58436 4 973191 0 39044 = true := by
  decide +kernel

private theorem partL640k17h17_24 : entry false policyL640k17h17 17 17 58436 58139 5 970143 0 39044 = true := by
  decide +kernel

private theorem partL640k17h17_25 : entry false policyL640k17h17 17 17 58139 57915 5 967683 0 39044 = true := by
  decide +kernel

private theorem partL640k17h17_27 : entry false policyL640k17h17 17 17 57915 56335 5 965823 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_28 : entry false policyL640k17h17 17 17 56335 55200 5 952601 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_29 : entry false policyL640k17h17 17 17 55200 54329 5 942989 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_30 : entry false policyL640k17h17 17 17 54329 53697 5 935545 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_31 : entry false policyL640k17h17 17 17 53697 53264 5 930107 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_32 : entry false policyL640k17h17 17 17 53264 52971 5 926361 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_33 : entry false policyL640k17h17 17 17 52971 52687 4 923818 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_34 : entry false policyL640k17h17 17 17 52687 52162 4 921346 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_35 : entry false policyL640k17h17 17 17 52162 51160 4 916762 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_36 : entry false policyL640k17h17 17 17 51160 49253 4 907944 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_37 : entry false policyL640k17h17 17 17 49253 45691 4 890922 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_38 : entry false policyL640k17h17 17 17 45691 38906 4 858220 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_39 : entry false policyL640k17h17 17 17 38906 25744 4 792186 0 19522 = true := by
  decide +kernel

private theorem partL640k17h17_40 : entry false policyL640k17h17 17 17 25744 0 4 644998 0 19522 = true := by
  decide +kernel

private theorem chainL640k17h17_27 : ChainAt false policyL640k17h17 17 17 57915 0 19522 :=
  ChainAt.cons partL640k17h17_27 (ChainAt.cons partL640k17h17_28 (ChainAt.cons partL640k17h17_29 (ChainAt.cons partL640k17h17_30 (ChainAt.cons partL640k17h17_31 (ChainAt.cons partL640k17h17_32 (ChainAt.cons partL640k17h17_33 (ChainAt.cons partL640k17h17_34 (ChainAt.cons partL640k17h17_35 (ChainAt.cons partL640k17h17_36 (ChainAt.cons partL640k17h17_37 (ChainAt.cons partL640k17h17_38 (ChainAt.cons partL640k17h17_39 (ChainAt.endAt partL640k17h17_40)))))))))))))

private theorem partL640k17h17_41 : entry false policyL640k17h17 17 17 57915 56194 5 920875 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_42 : entry false policyL640k17h17 17 17 56194 54911 5 905063 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_43 : entry false policyL640k17h17 17 17 54911 53916 5 893083 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_44 : entry false policyL640k17h17 17 17 53916 53183 5 883675 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_45 : entry false policyL640k17h17 17 17 53183 52443 4 876676 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_46 : entry false policyL640k17h17 17 17 52443 51013 4 869552 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_47 : entry false policyL640k17h17 17 17 51013 48287 4 855606 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_48 : entry false policyL640k17h17 17 17 48287 43132 4 828336 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_49 : entry false policyL640k17h17 17 17 43132 33240 4 773996 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_50 : entry false policyL640k17h17 17 17 33240 13518 4 656402 19522 39044 = true := by
  decide +kernel

private theorem partL640k17h17_51 : entry false policyL640k17h17 17 17 13518 0 2 290512 19522 39044 = true := by
  decide +kernel

private theorem chainL640k17h17_41 : ChainAt false policyL640k17h17 17 17 57915 19522 39044 :=
  ChainAt.cons partL640k17h17_41 (ChainAt.cons partL640k17h17_42 (ChainAt.cons partL640k17h17_43 (ChainAt.cons partL640k17h17_44 (ChainAt.cons partL640k17h17_45 (ChainAt.cons partL640k17h17_46 (ChainAt.cons partL640k17h17_47 (ChainAt.cons partL640k17h17_48 (ChainAt.cons partL640k17h17_49 (ChainAt.cons partL640k17h17_50 (ChainAt.endAt partL640k17h17_51))))))))))

private theorem chainL640k17h17_26 : ChainAt false policyL640k17h17 17 17 57915 0 39044 :=
  ChainAt.split (mid:=19522) (chainL640k17h17_27) (chainL640k17h17_41)

private theorem partL640k17h17_52 : entry false policyL640k17h17 17 17 63038 61018 4 919355 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_53 : entry false policyL640k17h17 17 17 61018 59644 5 899845 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_54 : entry false policyL640k17h17 17 17 59644 58603 5 886305 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_55 : entry false policyL640k17h17 17 17 58603 57642 5 875893 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_56 : entry false policyL640k17h17 17 17 57642 56826 5 866157 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_57 : entry false policyL640k17h17 17 17 56826 56195 5 857797 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_58 : entry false policyL640k17h17 17 17 56195 55653 5 851267 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_59 : entry false policyL640k17h17 17 17 55653 55231 5 845615 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_60 : entry false policyL640k17h17 17 17 55231 54895 5 841185 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_61 : entry false policyL640k17h17 17 17 54895 54644 5 837641 39044 78089 = true := by
  decide +kernel

private theorem partL640k17h17_63 : entry false policyL640k17h17 17 17 54644 53098 5 834981 39044 58566 = true := by
  decide +kernel

private theorem partL640k17h17_64 : entry false policyL640k17h17 17 17 53098 51350 4 818388 39044 58566 = true := by
  decide +kernel

private theorem partL640k17h17_65 : entry false policyL640k17h17 17 17 51350 48022 4 799164 39044 58566 = true := by
  decide +kernel

private theorem partL640k17h17_66 : entry false policyL640k17h17 17 17 48022 41636 4 761066 39044 58566 = true := by
  decide +kernel

private theorem partL640k17h17_67 : entry false policyL640k17h17 17 17 41636 29198 4 681224 39044 58566 = true := by
  decide +kernel

private theorem partL640k17h17_68 : entry false policyL640k17h17 17 17 29198 3487 4 482430 39044 58566 = true := by
  decide +kernel

private theorem chainL640k17h17_69 : ChainAt false policyL640k17h17 17 17 3487 39044 58566 :=
  ChainAt.close (by decide +kernel : min 58566 (Maple.exteriorCost 3487) < 39044)

private theorem partL640k17h17_70 : entry false policyL640k17h17 17 17 54644 51859 5 768019 58566 78089 = true := by
  decide +kernel

private theorem partL640k17h17_71 : entry false policyL640k17h17 17 17 51859 47660 4 732654 58566 78089 = true := by
  decide +kernel

private theorem partL640k17h17_72 : entry false policyL640k17h17 17 17 47660 39510 4 675086 58566 78089 = true := by
  decide +kernel

private theorem partL640k17h17_73 : entry false policyL640k17h17 17 17 39510 22938 4 541464 58566 78089 = true := by
  decide +kernel

private theorem chainL640k17h17_74 : ChainAt false policyL640k17h17 17 17 22938 58566 78089 :=
  ChainAt.close (by decide +kernel : min 78089 (Maple.exteriorCost 22938) < 58566)

private theorem chainL640k17h17_62 : ChainAt false policyL640k17h17 17 17 54644 39044 78089 :=
  ChainAt.split (mid:=58566) (ChainAt.cons partL640k17h17_63 (ChainAt.cons partL640k17h17_64 (ChainAt.cons partL640k17h17_65 (ChainAt.cons partL640k17h17_66 (ChainAt.cons partL640k17h17_67 (ChainAt.cons partL640k17h17_68 (chainL640k17h17_69))))))) (ChainAt.cons partL640k17h17_70 (ChainAt.cons partL640k17h17_71 (ChainAt.cons partL640k17h17_72 (ChainAt.cons partL640k17h17_73 (chainL640k17h17_74)))))

private theorem chainL640k17h17_59 : ChainAt false policyL640k17h17 17 17 55653 39044 78089 :=
  ChainAt.cons partL640k17h17_59 (ChainAt.cons partL640k17h17_60 (ChainAt.cons partL640k17h17_61 (chainL640k17h17_62)))

private theorem chainL640k17h17_19 : ChainAt false policyL640k17h17 17 17 63038 0 78089 :=
  ChainAt.split (mid:=39044) (ChainAt.cons partL640k17h17_20 (ChainAt.cons partL640k17h17_21 (ChainAt.cons partL640k17h17_22 (ChainAt.cons partL640k17h17_23 (ChainAt.cons partL640k17h17_24 (ChainAt.cons partL640k17h17_25 (chainL640k17h17_26))))))) (ChainAt.cons partL640k17h17_52 (ChainAt.cons partL640k17h17_53 (ChainAt.cons partL640k17h17_54 (ChainAt.cons partL640k17h17_55 (ChainAt.cons partL640k17h17_56 (ChainAt.cons partL640k17h17_57 (ChainAt.cons partL640k17h17_58 (chainL640k17h17_59))))))))

private theorem partL640k17h17_75 : entry false policyL640k17h17 17 17 71991 67892 4 902035 78089 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_76 : entry false policyL640k17h17 17 17 67892 64835 4 856483 78089 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_77 : entry false policyL640k17h17 17 17 64835 62209 5 820469 78089 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_78 : entry false policyL640k17h17 17 17 62209 59238 5 787889 78089 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_79 : entry false policyL640k17h17 17 17 59238 56163 5 748861 78089 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_80 : entry false policyL640k17h17 17 17 56163 52722 5 705537 78089 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_81 : entry false policyL640k17h17 17 17 52722 48304 4 652564 78089 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_82 : entry false policyL640k17h17 17 17 48304 38776 4 574762 78089 1000000 = true := by
  decide +kernel

private theorem partL640k17h17_83 : entry false policyL640k17h17 17 17 38776 16263 4 301138 78089 1000000 = true := by
  decide +kernel

private theorem chainL640k17h17_84 : ChainAt false policyL640k17h17 17 17 16263 78089 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 16263) < 78089)

private theorem chainL640k17h17_13 : ChainAt false policyL640k17h17 17 17 71991 0 1000000 :=
  ChainAt.split (mid:=78089) (ChainAt.cons partL640k17h17_14 (ChainAt.cons partL640k17h17_15 (ChainAt.cons partL640k17h17_16 (ChainAt.cons partL640k17h17_17 (ChainAt.cons partL640k17h17_18 (chainL640k17h17_19)))))) (ChainAt.cons partL640k17h17_75 (ChainAt.cons partL640k17h17_76 (ChainAt.cons partL640k17h17_77 (ChainAt.cons partL640k17h17_78 (ChainAt.cons partL640k17h17_79 (ChainAt.cons partL640k17h17_80 (ChainAt.cons partL640k17h17_81 (ChainAt.cons partL640k17h17_82 (ChainAt.cons partL640k17h17_83 (chainL640k17h17_84))))))))))

private theorem coverL640k17h17 : Covers false policyL640k17h17 17 17 :=
  ChainAt.cons partL640k17h17_0 (ChainAt.cons partL640k17h17_1 (ChainAt.cons partL640k17h17_2 (ChainAt.cons partL640k17h17_3 (ChainAt.cons partL640k17h17_4 (ChainAt.cons partL640k17h17_5 (ChainAt.cons partL640k17h17_6 (ChainAt.cons partL640k17h17_7 (ChainAt.cons partL640k17h17_8 (ChainAt.cons partL640k17h17_9 (ChainAt.cons partL640k17h17_10 (ChainAt.cons partL640k17h17_11 (ChainAt.cons partL640k17h17_12 (chainL640k17h17_13)))))))))))))

theorem rangeL640k17h17 : Section 640 646 17 17 :=
  section_of (p:=9618) (u:=101037) (P:=40308) coverL640k17h17 tollL640k17h17 gainL640k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseLiteCheck
