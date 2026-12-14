module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 583 to 589, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL583k15h15 : Mid.Policy := ⟨583, 589, 8, 5, 9342, 99909, false⟩

private theorem gainL583k15h15 : WorstPoint.Gram.checkGain true 14 34221 583 7 = true := by
  decide +kernel

private theorem tollL583k15h15 : WorstPoint.crestToll policyL583k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL583k15h15_0 : entry false policyL583k15h15 15 15 254000 149713 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_1 : entry false policyL583k15h15 15 15 149713 125351 3 1551223 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_2 : entry false policyL583k15h15 15 15 125351 113227 3 1419709 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_3 : entry false policyL583k15h15 15 15 113227 99921 3 1349481 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_4 : entry false policyL583k15h15 15 15 99921 90425 4 1267923 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_5 : entry false policyL583k15h15 15 15 90425 82811 4 1206341 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_6 : entry false policyL583k15h15 15 15 82811 76993 4 1154589 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_7 : entry false policyL583k15h15 15 15 76993 72284 4 1113417 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_8 : entry false policyL583k15h15 15 15 72284 68748 4 1078939 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_9 : entry false policyL583k15h15 15 15 68748 65756 4 1052305 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_10 : entry false policyL583k15h15 15 15 65756 63449 4 1029229 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_11 : entry false policyL583k15h15 15 15 63449 61780 4 1011075 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_12 : entry false policyL583k15h15 15 15 61780 60220 4 997735 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_13 : entry false policyL583k15h15 15 15 60220 59070 4 985103 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_14 : entry false policyL583k15h15 15 15 59070 58200 4 975685 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_15 : entry false policyL583k15h15 15 15 58200 57567 4 968499 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_16 : entry false policyL583k15h15 15 15 57567 57068 4 963237 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_17 : entry false policyL583k15h15 15 15 57068 56517 4 959069 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_18 : entry false policyL583k15h15 15 15 56517 56126 4 954445 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_19 : entry false policyL583k15h15 15 15 56126 55807 4 951149 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_20 : entry false policyL583k15h15 15 15 55807 55549 4 948453 0 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_22 : entry false policyL583k15h15 15 15 55549 51644 4 946265 0 59034 = true := by
  decide +kernel

private theorem partL583k15h15_23 : entry false policyL583k15h15 15 15 51644 49069 4 912525 0 59034 = true := by
  decide +kernel

private theorem partL583k15h15_24 : entry false policyL583k15h15 15 15 49069 47430 4 889573 0 59034 = true := by
  decide +kernel

private theorem partL583k15h15_25 : entry false policyL583k15h15 15 15 47430 46269 4 874649 0 59034 = true := by
  decide +kernel

private theorem partL583k15h15_26 : entry false policyL583k15h15 15 15 46269 45488 4 863921 0 59034 = true := by
  decide +kernel

private theorem partL583k15h15_27 : entry false policyL583k15h15 15 15 45488 44988 4 856629 0 59034 = true := by
  decide +kernel

private theorem partL583k15h15_28 : entry false policyL583k15h15 15 15 44988 44598 4 851927 0 59034 = true := by
  decide +kernel

private theorem partL583k15h15_29 : entry false policyL583k15h15 15 15 44598 44324 4 848241 0 59034 = true := by
  decide +kernel

private theorem partL583k15h15_31 : entry false policyL583k15h15 15 15 44324 42229 4 845643 0 29517 = true := by
  decide +kernel

private theorem partL583k15h15_32 : entry false policyL583k15h15 15 15 42229 40812 4 825499 0 29517 = true := by
  decide +kernel

private theorem partL583k15h15_33 : entry false policyL583k15h15 15 15 40812 39841 4 811591 0 29517 = true := by
  decide +kernel

private theorem partL583k15h15_34 : entry false policyL583k15h15 15 15 39841 39195 4 801921 0 29517 = true := by
  decide +kernel

private theorem partL583k15h15_35 : entry false policyL583k15h15 15 15 39195 38777 4 795421 0 29517 = true := by
  decide +kernel

private theorem partL583k15h15_36 : entry false policyL583k15h15 15 15 38777 38376 4 791187 0 29517 = true := by
  decide +kernel

private theorem partL583k15h15_37 : entry false policyL583k15h15 15 15 38376 38129 4 787103 0 29517 = true := by
  decide +kernel

private theorem partL583k15h15_39 : entry false policyL583k15h15 15 15 38129 37030 4 784577 0 14758 = true := by
  decide +kernel

private theorem partL583k15h15_40 : entry false policyL583k15h15 15 15 37030 35705 4 943837717074 0 14758 = true := by
  decide +kernel

private theorem partL583k15h15_41 : entry false policyL583k15h15 15 15 35705 33084 4 950001709342 0 14758 = true := by
  decide +kernel

private theorem partL583k15h15_42 : entry false policyL583k15h15 15 15 33084 27903 4 962259693330 0 14758 = true := by
  decide +kernel

private theorem partL583k15h15_43 : entry false policyL583k15h15 15 15 27903 17478 4 986753658430 0 14758 = true := by
  decide +kernel

private theorem partL583k15h15_44 : entry false policyL583k15h15 15 15 17478 0 3 1083683616010 0 14758 = true := by
  decide +kernel

private theorem chainL583k15h15_41 : ChainAt false policyL583k15h15 15 15 35705 0 14758 :=
  ChainAt.cons partL583k15h15_41 (ChainAt.cons partL583k15h15_42 (ChainAt.cons partL583k15h15_43 (ChainAt.endAt partL583k15h15_44)))

private theorem partL583k15h15_45 : entry false policyL583k15h15 15 15 38129 36788 4 735075 14758 29517 = true := by
  decide +kernel

private theorem partL583k15h15_46 : entry false policyL583k15h15 15 15 36788 34596 4 886803606426 14758 29517 = true := by
  decide +kernel

private theorem partL583k15h15_47 : entry false policyL583k15h15 15 15 34596 30247 4 896907590496 14758 29517 = true := by
  decide +kernel

private theorem partL583k15h15_48 : entry false policyL583k15h15 15 15 30247 21401 4 917131555764 14758 29517 = true := by
  decide +kernel

private theorem partL583k15h15_49 : entry false policyL583k15h15 15 15 21401 2825 4 959025466628 14758 29517 = true := by
  decide +kernel

private theorem chainL583k15h15_50 : ChainAt false policyL583k15h15 15 15 2825 14758 29517 :=
  ChainAt.close (by decide +kernel : min 29517 (Maple.exteriorCost 2825) < 14758)

private theorem chainL583k15h15_47 : ChainAt false policyL583k15h15 15 15 34596 14758 29517 :=
  ChainAt.cons partL583k15h15_47 (ChainAt.cons partL583k15h15_48 (ChainAt.cons partL583k15h15_49 (chainL583k15h15_50)))

private theorem chainL583k15h15_38 : ChainAt false policyL583k15h15 15 15 38129 0 29517 :=
  ChainAt.split (mid:=14758) (ChainAt.cons partL583k15h15_39 (ChainAt.cons partL583k15h15_40 (chainL583k15h15_41))) (ChainAt.cons partL583k15h15_45 (ChainAt.cons partL583k15h15_46 (chainL583k15h15_47)))

private theorem partL583k15h15_51 : entry false policyL583k15h15 15 15 44324 41915 4 752859 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_52 : entry false policyL583k15h15 15 15 41915 40115 4 724353 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_53 : entry false policyL583k15h15 15 15 40115 38813 4 702225 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_54 : entry false policyL583k15h15 15 15 38813 37708 4 685729 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_55 : entry false policyL583k15h15 15 15 37708 36913 4 671379 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_56 : entry false policyL583k15h15 15 15 36913 36303 4 660841 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_57 : entry false policyL583k15h15 15 15 36303 35852 4 652629 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_58 : entry false policyL583k15h15 15 15 35852 35516 4 646481 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_59 : entry false policyL583k15h15 15 15 35516 35274 4 641861 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_60 : entry false policyL583k15h15 15 15 35274 34904 4 836015474522 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_61 : entry false policyL583k15h15 15 15 34904 34182 4 837707471052 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_62 : entry false policyL583k15h15 15 15 34182 32680 4 841009464142 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_63 : entry false policyL583k15h15 15 15 32680 29083 4 601274 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_64 : entry false policyL583k15h15 15 15 29083 20210 4 544912 29517 59034 = true := by
  decide +kernel

private theorem partL583k15h15_65 : entry false policyL583k15h15 15 15 20210 0 3 363724 29517 59034 = true := by
  decide +kernel

private theorem chainL583k15h15_61 : ChainAt false policyL583k15h15 15 15 34904 29517 59034 :=
  ChainAt.cons partL583k15h15_61 (ChainAt.cons partL583k15h15_62 (ChainAt.cons partL583k15h15_63 (ChainAt.cons partL583k15h15_64 (ChainAt.endAt partL583k15h15_65))))

private theorem chainL583k15h15_30 : ChainAt false policyL583k15h15 15 15 44324 0 59034 :=
  ChainAt.split (mid:=29517) (ChainAt.cons partL583k15h15_31 (ChainAt.cons partL583k15h15_32 (ChainAt.cons partL583k15h15_33 (ChainAt.cons partL583k15h15_34 (ChainAt.cons partL583k15h15_35 (ChainAt.cons partL583k15h15_36 (ChainAt.cons partL583k15h15_37 (chainL583k15h15_38)))))))) (ChainAt.cons partL583k15h15_51 (ChainAt.cons partL583k15h15_52 (ChainAt.cons partL583k15h15_53 (ChainAt.cons partL583k15h15_54 (ChainAt.cons partL583k15h15_55 (ChainAt.cons partL583k15h15_56 (ChainAt.cons partL583k15h15_57 (ChainAt.cons partL583k15h15_58 (ChainAt.cons partL583k15h15_59 (ChainAt.cons partL583k15h15_60 (chainL583k15h15_61)))))))))))

private theorem chainL583k15h15_27 : ChainAt false policyL583k15h15 15 15 45488 0 59034 :=
  ChainAt.cons partL583k15h15_27 (ChainAt.cons partL583k15h15_28 (ChainAt.cons partL583k15h15_29 (chainL583k15h15_30)))

private theorem partL583k15h15_66 : entry false policyL583k15h15 15 15 55549 50951 4 777669 59034 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_67 : entry false policyL583k15h15 15 15 50951 46746 4 718977 59034 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_68 : entry false policyL583k15h15 15 15 46746 42785 4 659729 59034 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_69 : entry false policyL583k15h15 15 15 42785 38788 4 597215 59034 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_70 : entry false policyL583k15h15 15 15 38788 34444 4 524415 59034 1000000 = true := by
  decide +kernel

private theorem partL583k15h15_71 : entry false policyL583k15h15 15 15 34444 24518 4 725599151762 59034 1000000 = true := by
  decide +kernel

private theorem chainL583k15h15_72 : ChainAt false policyL583k15h15 15 15 24518 59034 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 24518) < 59034)

private theorem chainL583k15h15_71 : ChainAt false policyL583k15h15 15 15 34444 59034 1000000 :=
  ChainAt.cons partL583k15h15_71 (chainL583k15h15_72)

private theorem chainL583k15h15_21 : ChainAt false policyL583k15h15 15 15 55549 0 1000000 :=
  ChainAt.split (mid:=59034) (ChainAt.cons partL583k15h15_22 (ChainAt.cons partL583k15h15_23 (ChainAt.cons partL583k15h15_24 (ChainAt.cons partL583k15h15_25 (ChainAt.cons partL583k15h15_26 (chainL583k15h15_27)))))) (ChainAt.cons partL583k15h15_66 (ChainAt.cons partL583k15h15_67 (ChainAt.cons partL583k15h15_68 (ChainAt.cons partL583k15h15_69 (ChainAt.cons partL583k15h15_70 (chainL583k15h15_71))))))

private theorem chainL583k15h15_13 : ChainAt false policyL583k15h15 15 15 60220 0 1000000 :=
  ChainAt.cons partL583k15h15_13 (ChainAt.cons partL583k15h15_14 (ChainAt.cons partL583k15h15_15 (ChainAt.cons partL583k15h15_16 (ChainAt.cons partL583k15h15_17 (ChainAt.cons partL583k15h15_18 (ChainAt.cons partL583k15h15_19 (ChainAt.cons partL583k15h15_20 (chainL583k15h15_21))))))))

private theorem coverL583k15h15 : Covers false policyL583k15h15 15 15 :=
  ChainAt.cons partL583k15h15_0 (ChainAt.cons partL583k15h15_1 (ChainAt.cons partL583k15h15_2 (ChainAt.cons partL583k15h15_3 (ChainAt.cons partL583k15h15_4 (ChainAt.cons partL583k15h15_5 (ChainAt.cons partL583k15h15_6 (ChainAt.cons partL583k15h15_7 (ChainAt.cons partL583k15h15_8 (ChainAt.cons partL583k15h15_9 (ChainAt.cons partL583k15h15_10 (ChainAt.cons partL583k15h15_11 (ChainAt.cons partL583k15h15_12 (chainL583k15h15_13)))))))))))))

theorem rangeL583k15h15 : Section 583 589 15 15 :=
  section_of (p:=9342) (u:=99909) (P:=34221) coverL583k15h15 tollL583k15h15 gainL583k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
