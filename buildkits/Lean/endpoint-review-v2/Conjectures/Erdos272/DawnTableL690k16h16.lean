module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 690 to 739, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL690k16h16 : Mid.Policy := ⟨690, 739, 8, 5, 8744, 98214, false⟩

private theorem gainL690k16h16 : WorstPoint.Gram.checkGain true 15 37557 690 50 = true := by
  decide +kernel

private theorem tollL690k16h16 : WorstPoint.hitToll policyL690k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL690k16h16_0 : entry false policyL690k16h16 16 16 254000 140560 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_1 : entry false policyL690k16h16 16 16 140560 116627 3 1502855 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_2 : entry false policyL690k16h16 16 16 116627 98833 3 1369229 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_3 : entry false policyL690k16h16 16 16 98833 86878 4 1260711 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_4 : entry false policyL690k16h16 16 16 86878 78338 4 1182205 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_5 : entry false policyL690k16h16 16 16 78338 72193 4 1122759 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_6 : entry false policyL690k16h16 16 16 72193 67255 4 1077953 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_7 : entry false policyL690k16h16 16 16 67255 63211 4 1040545 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_8 : entry false policyL690k16h16 16 16 63211 60086 4 1008873 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_9 : entry false policyL690k16h16 16 16 60086 57342 4 983699 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_10 : entry false policyL690k16h16 16 16 57342 55179 4 961049 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_11 : entry false policyL690k16h16 16 16 55179 53393 4 942811 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_12 : entry false policyL690k16h16 16 16 53393 51994 4 927479 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_13 : entry false policyL690k16h16 16 16 51994 50869 4 915289 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_14 : entry false policyL690k16h16 16 16 50869 49910 4 905369 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_15 : entry false policyL690k16h16 16 16 49910 49201 4 896823 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_16 : entry false policyL690k16h16 16 16 49201 48510 4 890453 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_17 : entry false policyL690k16h16 16 16 48510 47983 4 884201 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_18 : entry false policyL690k16h16 16 16 47983 47586 4 879403 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_19 : entry false policyL690k16h16 16 16 47586 47282 4 875771 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_20 : entry false policyL690k16h16 16 16 47282 47046 4 872979 0 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_22 : entry false policyL690k16h16 16 16 47046 43798 4 870805 0 49496 = true := by
  decide +kernel

private theorem partL690k16h16_23 : entry false policyL690k16h16 16 16 43798 41546 4 840321 0 49496 = true := by
  decide +kernel

private theorem partL690k16h16_24 : entry false policyL690k16h16 16 16 41546 39957 4 818515 0 49496 = true := by
  decide +kernel

private theorem partL690k16h16_25 : entry false policyL690k16h16 16 16 39957 38739 4 802771 0 49496 = true := by
  decide +kernel

private theorem partL690k16h16_26 : entry false policyL690k16h16 16 16 38739 37916 4 790491 0 49496 = true := by
  decide +kernel

private theorem partL690k16h16_27 : entry false policyL690k16h16 16 16 37916 37327 4 782083 0 49496 = true := by
  decide +kernel

private theorem partL690k16h16_28 : entry false policyL690k16h16 16 16 37327 36922 4 776009 0 49496 = true := by
  decide +kernel

private theorem partL690k16h16_29 : entry false policyL690k16h16 16 16 36922 36652 4 771805 0 49496 = true := by
  decide +kernel

private theorem partL690k16h16_31 : entry false policyL690k16h16 16 16 36652 34866 4 768991 0 24748 = true := by
  decide +kernel

private theorem partL690k16h16_32 : entry false policyL690k16h16 16 16 34866 33474 4 750099 0 24748 = true := by
  decide +kernel

private theorem partL690k16h16_33 : entry false policyL690k16h16 16 16 33474 32453 4 735039 0 24748 = true := by
  decide +kernel

private theorem partL690k16h16_34 : entry false policyL690k16h16 16 16 32453 31719 4 723791 0 24748 = true := by
  decide +kernel

private theorem partL690k16h16_35 : entry false policyL690k16h16 16 16 31719 31121 4 715595 0 24748 = true := by
  decide +kernel

private theorem partL690k16h16_36 : entry false policyL690k16h16 16 16 31121 30697 4 708847 0 24748 = true := by
  decide +kernel

private theorem partL690k16h16_37 : entry false policyL690k16h16 16 16 30697 30381 4 704025 0 24748 = true := by
  decide +kernel

private theorem partL690k16h16_39 : entry false policyL690k16h16 16 16 30381 29426 4 700407 0 12374 = true := by
  decide +kernel

private theorem partL690k16h16_40 : entry false policyL690k16h16 16 16 29426 27622 4 689362 0 12374 = true := by
  decide +kernel

private theorem partL690k16h16_41 : entry false policyL690k16h16 16 16 27622 23242 4 667996 0 12374 = true := by
  decide +kernel

private theorem partL690k16h16_42 : entry false policyL690k16h16 16 16 23242 12349 4 613014 0 12374 = true := by
  decide +kernel

private theorem partL690k16h16_43 : entry false policyL690k16h16 16 16 12349 0 2 447706 0 12374 = true := by
  decide +kernel

private theorem chainL690k16h16_41 : ChainAt false policyL690k16h16 16 16 27622 0 12374 :=
  ChainAt.cons partL690k16h16_41 (ChainAt.cons partL690k16h16_42 (ChainAt.endAt partL690k16h16_43))

private theorem partL690k16h16_44 : entry false policyL690k16h16 16 16 30381 28735 4 700406 12374 24748 = true := by
  decide +kernel

private theorem partL690k16h16_45 : entry false policyL690k16h16 16 16 28735 24642 4 681258 12374 24748 = true := by
  decide +kernel

private theorem partL690k16h16_46 : entry false policyL690k16h16 16 16 24642 14353 4 631112 12374 24748 = true := by
  decide +kernel

private theorem partL690k16h16_47 : entry false policyL690k16h16 16 16 14353 0 2 482418 12374 24748 = true := by
  decide +kernel

private theorem chainL690k16h16_46 : ChainAt false policyL690k16h16 16 16 24642 12374 24748 :=
  ChainAt.cons partL690k16h16_46 (ChainAt.endAt partL690k16h16_47)

private theorem chainL690k16h16_38 : ChainAt false policyL690k16h16 16 16 30381 0 24748 :=
  ChainAt.split (mid:=12374) (ChainAt.cons partL690k16h16_39 (ChainAt.cons partL690k16h16_40 (chainL690k16h16_41))) (ChainAt.cons partL690k16h16_44 (ChainAt.cons partL690k16h16_45 (chainL690k16h16_46)))

private theorem partL690k16h16_48 : entry false policyL690k16h16 16 16 36652 35805 4 768991 24748 49496 = true := by
  decide +kernel

private theorem partL690k16h16_49 : entry false policyL690k16h16 16 16 35805 35041 4 760091 24748 49496 = true := by
  decide +kernel

private theorem partL690k16h16_50 : entry false policyL690k16h16 16 16 35041 34438 4 751971 24748 49496 = true := by
  decide +kernel

private theorem partL690k16h16_51 : entry false policyL690k16h16 16 16 34438 33997 4 745501 24748 49496 = true := by
  decide +kernel

private theorem partL690k16h16_52 : entry false policyL690k16h16 16 16 33997 33627 4 740733 24748 49496 = true := by
  decide +kernel

private theorem partL690k16h16_53 : entry false policyL690k16h16 16 16 33627 33349 4 736709 24748 49496 = true := by
  decide +kernel

private theorem partL690k16h16_55 : entry false policyL690k16h16 16 16 33349 32240 4 733671 24748 37122 = true := by
  decide +kernel

private theorem partL690k16h16_56 : entry false policyL690k16h16 16 16 32240 31392 4 721423 24748 37122 = true := by
  decide +kernel

private theorem partL690k16h16_57 : entry false policyL690k16h16 16 16 31392 29714 4 711912 24748 37122 = true := by
  decide +kernel

private theorem partL690k16h16_58 : entry false policyL690k16h16 16 16 29714 25509 4 692710 24748 37122 = true := by
  decide +kernel

private theorem partL690k16h16_59 : entry false policyL690k16h16 16 16 25509 14830 4 642062 24748 37122 = true := by
  decide +kernel

private theorem partL690k16h16_60 : entry false policyL690k16h16 16 16 14830 0 2 490314 24748 37122 = true := by
  decide +kernel

private theorem chainL690k16h16_58 : ChainAt false policyL690k16h16 16 16 29714 24748 37122 :=
  ChainAt.cons partL690k16h16_58 (ChainAt.cons partL690k16h16_59 (ChainAt.endAt partL690k16h16_60))

private theorem partL690k16h16_61 : entry false policyL690k16h16 16 16 33349 32259 4 733671 37122 49496 = true := by
  decide +kernel

private theorem partL690k16h16_62 : entry false policyL690k16h16 16 16 32259 30171 4 721632 37122 49496 = true := by
  decide +kernel

private theorem partL690k16h16_63 : entry false policyL690k16h16 16 16 30171 24882 4 697994 37122 49496 = true := by
  decide +kernel

private theorem partL690k16h16_64 : entry false policyL690k16h16 16 16 24882 10931 4 634162 37122 49496 = true := by
  decide +kernel

private theorem chainL690k16h16_65 : ChainAt false policyL690k16h16 16 16 10931 37122 49496 :=
  ChainAt.close (by decide +kernel : min 49496 (Maple.exteriorCost 10931) < 37122)

private theorem chainL690k16h16_64 : ChainAt false policyL690k16h16 16 16 24882 37122 49496 :=
  ChainAt.cons partL690k16h16_64 (chainL690k16h16_65)

private theorem chainL690k16h16_54 : ChainAt false policyL690k16h16 16 16 33349 24748 49496 :=
  ChainAt.split (mid:=37122) (ChainAt.cons partL690k16h16_55 (ChainAt.cons partL690k16h16_56 (ChainAt.cons partL690k16h16_57 (chainL690k16h16_58)))) (ChainAt.cons partL690k16h16_61 (ChainAt.cons partL690k16h16_62 (ChainAt.cons partL690k16h16_63 (chainL690k16h16_64))))

private theorem chainL690k16h16_30 : ChainAt false policyL690k16h16 16 16 36652 0 49496 :=
  ChainAt.split (mid:=24748) (ChainAt.cons partL690k16h16_31 (ChainAt.cons partL690k16h16_32 (ChainAt.cons partL690k16h16_33 (ChainAt.cons partL690k16h16_34 (ChainAt.cons partL690k16h16_35 (ChainAt.cons partL690k16h16_36 (ChainAt.cons partL690k16h16_37 (chainL690k16h16_38)))))))) (ChainAt.cons partL690k16h16_48 (ChainAt.cons partL690k16h16_49 (ChainAt.cons partL690k16h16_50 (ChainAt.cons partL690k16h16_51 (ChainAt.cons partL690k16h16_52 (ChainAt.cons partL690k16h16_53 (chainL690k16h16_54)))))))

private theorem chainL690k16h16_27 : ChainAt false policyL690k16h16 16 16 37916 0 49496 :=
  ChainAt.cons partL690k16h16_27 (ChainAt.cons partL690k16h16_28 (ChainAt.cons partL690k16h16_29 (chainL690k16h16_30)))

private theorem partL690k16h16_66 : entry false policyL690k16h16 16 16 47046 45421 4 870805 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_67 : entry false policyL690k16h16 16 16 45421 43985 4 855691 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_68 : entry false policyL690k16h16 16 16 43985 42662 4 842107 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_69 : entry false policyL690k16h16 16 16 42662 41486 4 829393 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_70 : entry false policyL690k16h16 16 16 41486 40421 4 817927 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_71 : entry false policyL690k16h16 16 16 40421 39349 4 807401 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_72 : entry false policyL690k16h16 16 16 39349 38358 4 796665 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_73 : entry false policyL690k16h16 16 16 38358 37469 4 786609 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_74 : entry false policyL690k16h16 16 16 37469 36599 4 777479 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_75 : entry false policyL690k16h16 16 16 36599 35836 4 768437 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_76 : entry false policyL690k16h16 16 16 35836 34966 4 760417 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_77 : entry false policyL690k16h16 16 16 34966 34007 4 751169 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_78 : entry false policyL690k16h16 16 16 34007 33017 4 740841 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_79 : entry false policyL690k16h16 16 16 33017 30346 4 730024 49496 1000000 = true := by
  decide +kernel

private theorem partL690k16h16_80 : entry false policyL690k16h16 16 16 30346 22970 4 700006 49496 1000000 = true := by
  decide +kernel

private theorem chainL690k16h16_81 : ChainAt false policyL690k16h16 16 16 22970 49496 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 22970) < 49496)

private theorem chainL690k16h16_71 : ChainAt false policyL690k16h16 16 16 40421 49496 1000000 :=
  ChainAt.cons partL690k16h16_71 (ChainAt.cons partL690k16h16_72 (ChainAt.cons partL690k16h16_73 (ChainAt.cons partL690k16h16_74 (ChainAt.cons partL690k16h16_75 (ChainAt.cons partL690k16h16_76 (ChainAt.cons partL690k16h16_77 (ChainAt.cons partL690k16h16_78 (ChainAt.cons partL690k16h16_79 (ChainAt.cons partL690k16h16_80 (chainL690k16h16_81))))))))))

private theorem chainL690k16h16_21 : ChainAt false policyL690k16h16 16 16 47046 0 1000000 :=
  ChainAt.split (mid:=49496) (ChainAt.cons partL690k16h16_22 (ChainAt.cons partL690k16h16_23 (ChainAt.cons partL690k16h16_24 (ChainAt.cons partL690k16h16_25 (ChainAt.cons partL690k16h16_26 (chainL690k16h16_27)))))) (ChainAt.cons partL690k16h16_66 (ChainAt.cons partL690k16h16_67 (ChainAt.cons partL690k16h16_68 (ChainAt.cons partL690k16h16_69 (ChainAt.cons partL690k16h16_70 (chainL690k16h16_71))))))

private theorem chainL690k16h16_13 : ChainAt false policyL690k16h16 16 16 51994 0 1000000 :=
  ChainAt.cons partL690k16h16_13 (ChainAt.cons partL690k16h16_14 (ChainAt.cons partL690k16h16_15 (ChainAt.cons partL690k16h16_16 (ChainAt.cons partL690k16h16_17 (ChainAt.cons partL690k16h16_18 (ChainAt.cons partL690k16h16_19 (ChainAt.cons partL690k16h16_20 (chainL690k16h16_21))))))))

private theorem coverL690k16h16 : Covers false policyL690k16h16 16 16 :=
  ChainAt.cons partL690k16h16_0 (ChainAt.cons partL690k16h16_1 (ChainAt.cons partL690k16h16_2 (ChainAt.cons partL690k16h16_3 (ChainAt.cons partL690k16h16_4 (ChainAt.cons partL690k16h16_5 (ChainAt.cons partL690k16h16_6 (ChainAt.cons partL690k16h16_7 (ChainAt.cons partL690k16h16_8 (ChainAt.cons partL690k16h16_9 (ChainAt.cons partL690k16h16_10 (ChainAt.cons partL690k16h16_11 (ChainAt.cons partL690k16h16_12 (chainL690k16h16_13)))))))))))))

theorem rangeL690k16h16 : Section 690 739 16 16 :=
  section_of (p:=8744) (u:=98214) (P:=37557) coverL690k16h16 tollL690k16h16 gainL690k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
