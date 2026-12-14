module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 604 to 617, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL604k16h16 : Mid.Policy := ⟨604, 617, 8, 5, 9348, 100407, false⟩

private theorem gainL604k16h16 : WorstPoint.Gram.checkGain true 15 37007 604 14 = true := by
  decide +kernel

private theorem tollL604k16h16 : WorstPoint.crestToll policyL604k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL604k16h16_0 : entry false policyL604k16h16 16 16 254000 152611 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_1 : entry false policyL604k16h16 16 16 152611 130390 3 1566131 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_2 : entry false policyL604k16h16 16 16 130390 117503 4 1447895 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_3 : entry false policyL604k16h16 16 16 117503 103071 4 1374661 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_4 : entry false policyL604k16h16 16 16 103071 92249 4 1287699 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_5 : entry false policyL604k16h16 16 16 92249 84736 4 1218413 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_6 : entry false policyL604k16h16 16 16 84736 79276 4 1167889 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_7 : entry false policyL604k16h16 16 16 79276 75338 4 1129751 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_8 : entry false policyL604k16h16 16 16 75338 72639 4 1101423 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_9 : entry false policyL604k16h16 16 16 72639 70695 4 1081577 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_10 : entry false policyL604k16h16 16 16 70695 69183 4 1067053 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_11 : entry false policyL604k16h16 16 16 69183 68164 4 1055619 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_12 : entry false policyL604k16h16 16 16 68164 67406 4 1047841 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_13 : entry false policyL604k16h16 16 16 67406 66844 4 1042019 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_14 : entry false policyL604k16h16 16 16 66844 66460 4 1037681 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_15 : entry false policyL604k16h16 16 16 66460 66210 4 1034705 0 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_17 : entry false policyL604k16h16 16 16 66210 61818 4 1032765 0 71293 = true := by
  decide +kernel

private theorem partL604k16h16_18 : entry false policyL604k16h16 16 16 61818 59354 4 998041 0 71293 = true := by
  decide +kernel

private theorem partL604k16h16_19 : entry false policyL604k16h16 16 16 59354 57894 4 978019 0 71293 = true := by
  decide +kernel

private theorem partL604k16h16_20 : entry false policyL604k16h16 16 16 57894 57028 4 965959 0 71293 = true := by
  decide +kernel

private theorem partL604k16h16_21 : entry false policyL604k16h16 16 16 57028 56521 4 958733 0 71293 = true := by
  decide +kernel

private theorem partL604k16h16_22 : entry false policyL604k16h16 16 16 56521 56251 4 954477 0 71293 = true := by
  decide +kernel

private theorem partL604k16h16_24 : entry false policyL604k16h16 16 16 56251 53935 4 952203 0 35646 = true := by
  decide +kernel

private theorem partL604k16h16_25 : entry false policyL604k16h16 16 16 53935 52571 4 932469 0 35646 = true := by
  decide +kernel

private theorem partL604k16h16_26 : entry false policyL604k16h16 16 16 52571 51749 4 920647 0 35646 = true := by
  decide +kernel

private theorem partL604k16h16_27 : entry false policyL604k16h16 16 16 51749 51287 4 913449 0 35646 = true := by
  decide +kernel

private theorem partL604k16h16_28 : entry false policyL604k16h16 16 16 51287 51018 4 909377 0 35646 = true := by
  decide +kernel

private theorem partL604k16h16_30 : entry false policyL604k16h16 16 16 51018 49660 4 906999 0 17823 = true := by
  decide +kernel

private theorem partL604k16h16_31 : entry false policyL604k16h16 16 16 49660 48429 4 886049780940 0 17823 = true := by
  decide +kernel

private theorem partL604k16h16_32 : entry false policyL604k16h16 16 16 48429 46246 4 891587775360 0 17823 = true := by
  decide +kernel

private theorem partL604k16h16_33 : entry false policyL604k16h16 16 16 46246 42518 4 901453765158 0 17823 = true := by
  decide +kernel

private theorem partL604k16h16_34 : entry false policyL604k16h16 16 16 42518 35978 4 918431746736 0 17823 = true := by
  decide +kernel

private theorem partL604k16h16_35 : entry false policyL604k16h16 16 16 35978 24379 4 948619710844 0 17823 = true := by
  decide +kernel

private theorem partL604k16h16_36 : entry false policyL604k16h16 16 16 24379 3145 4 1003505631566 0 17823 = true := by
  decide +kernel

private theorem partL604k16h16_37 : entry false policyL604k16h16 16 16 3145 0 2 227832 0 17823 = true := by
  decide +kernel

private theorem partL604k16h16_38 : entry false policyL604k16h16 16 16 51018 49754 4 860727 17823 35646 = true := by
  decide +kernel

private theorem partL604k16h16_39 : entry false policyL604k16h16 16 16 49754 48946 4 848325 17823 35646 = true := by
  decide +kernel

private theorem partL604k16h16_40 : entry false policyL604k16h16 16 16 48946 47591 4 819781660076 17823 35646 = true := by
  decide +kernel

private theorem partL604k16h16_41 : entry false policyL604k16h16 16 16 47591 45233 4 825817652464 17823 35646 = true := by
  decide +kernel

private theorem partL604k16h16_42 : entry false policyL604k16h16 16 16 45233 41144 4 836367638684 17823 35646 = true := by
  decide +kernel

private theorem partL604k16h16_43 : entry false policyL604k16h16 16 16 41144 33943 4 854811612988 17823 35646 = true := by
  decide +kernel

private theorem partL604k16h16_44 : entry false policyL604k16h16 16 16 33943 21001 4 887771560784 17823 35646 = true := by
  decide +kernel

private theorem partL604k16h16_45 : entry false policyL604k16h16 16 16 21001 0 3 480408 17823 35646 = true := by
  decide +kernel

private theorem chainL604k16h16_29 : ChainAt false policyL604k16h16 16 16 51018 0 35646 :=
  ChainAt.split (mid:=17823) (ChainAt.cons partL604k16h16_30 (ChainAt.cons partL604k16h16_31 (ChainAt.cons partL604k16h16_32 (ChainAt.cons partL604k16h16_33 (ChainAt.cons partL604k16h16_34 (ChainAt.cons partL604k16h16_35 (ChainAt.cons partL604k16h16_36 (ChainAt.endAt partL604k16h16_37)))))))) (ChainAt.cons partL604k16h16_38 (ChainAt.cons partL604k16h16_39 (ChainAt.cons partL604k16h16_40 (ChainAt.cons partL604k16h16_41 (ChainAt.cons partL604k16h16_42 (ChainAt.cons partL604k16h16_43 (ChainAt.cons partL604k16h16_44 (ChainAt.endAt partL604k16h16_45))))))))

private theorem chainL604k16h16_27 : ChainAt false policyL604k16h16 16 16 51749 0 35646 :=
  ChainAt.cons partL604k16h16_27 (ChainAt.cons partL604k16h16_28 (chainL604k16h16_29))

private theorem partL604k16h16_46 : entry false policyL604k16h16 16 16 56251 54057 4 862161 35646 71293 = true := by
  decide +kernel

private theorem partL604k16h16_47 : entry false policyL604k16h16 16 16 54057 52681 4 839543 35646 71293 = true := by
  decide +kernel

private theorem partL604k16h16_48 : entry false policyL604k16h16 16 16 52681 51753 4 825011 35646 71293 = true := by
  decide +kernel

private theorem partL604k16h16_49 : entry false policyL604k16h16 16 16 51753 51185 4 815049 35646 71293 = true := by
  decide +kernel

private theorem partL604k16h16_50 : entry false policyL604k16h16 16 16 51185 50863 4 808885 35646 71293 = true := by
  decide +kernel

private theorem partL604k16h16_52 : entry false policyL604k16h16 16 16 50863 49461 4 805367 35646 53469 = true := by
  decide +kernel

private theorem partL604k16h16_53 : entry false policyL604k16h16 16 16 49461 48546 4 789849 35646 53469 = true := by
  decide +kernel

private theorem partL604k16h16_54 : entry false policyL604k16h16 16 16 48546 47208 4 752717532254 35646 53469 = true := by
  decide +kernel

private theorem partL604k16h16_55 : entry false policyL604k16h16 16 16 47208 44848 4 758611522792 35646 53469 = true := by
  decide +kernel

private theorem partL604k16h16_56 : entry false policyL604k16h16 16 16 44848 40712 4 769055505282 35646 53469 = true := by
  decide +kernel

private theorem partL604k16h16_57 : entry false policyL604k16h16 16 16 40712 33306 4 787505471656 35646 53469 = true := by
  decide +kernel

private theorem partL604k16h16_58 : entry false policyL604k16h16 16 16 33306 19745 4 821029398634 35646 53469 = true := by
  decide +kernel

private theorem partL604k16h16_59 : entry false policyL604k16h16 16 16 19745 0 3 264104 35646 53469 = true := by
  decide +kernel

private theorem partL604k16h16_60 : entry false policyL604k16h16 16 16 50863 48901 4 740919 53469 71293 = true := by
  decide +kernel

private theorem partL604k16h16_61 : entry false policyL604k16h16 16 16 48901 47508 4 715511 53469 71293 = true := by
  decide +kernel

private theorem partL604k16h16_62 : entry false policyL604k16h16 16 16 47508 45301 4 689021385824 53469 71293 = true := by
  decide +kernel

private theorem partL604k16h16_63 : entry false policyL604k16h16 16 16 45301 41395 4 698667364542 53469 71293 = true := by
  decide +kernel

private theorem partL604k16h16_64 : entry false policyL604k16h16 16 16 41395 34172 4 715867322302 53469 71293 = true := by
  decide +kernel

private theorem partL604k16h16_65 : entry false policyL604k16h16 16 16 34172 19094 4 471608 53469 71293 = true := by
  decide +kernel

private theorem chainL604k16h16_66 : ChainAt false policyL604k16h16 16 16 19094 53469 71293 :=
  ChainAt.close (by decide +kernel : min 71293 (Maple.exteriorCost 19094) < 53469)

private theorem chainL604k16h16_51 : ChainAt false policyL604k16h16 16 16 50863 35646 71293 :=
  ChainAt.split (mid:=53469) (ChainAt.cons partL604k16h16_52 (ChainAt.cons partL604k16h16_53 (ChainAt.cons partL604k16h16_54 (ChainAt.cons partL604k16h16_55 (ChainAt.cons partL604k16h16_56 (ChainAt.cons partL604k16h16_57 (ChainAt.cons partL604k16h16_58 (ChainAt.endAt partL604k16h16_59)))))))) (ChainAt.cons partL604k16h16_60 (ChainAt.cons partL604k16h16_61 (ChainAt.cons partL604k16h16_62 (ChainAt.cons partL604k16h16_63 (ChainAt.cons partL604k16h16_64 (ChainAt.cons partL604k16h16_65 (chainL604k16h16_66)))))))

private theorem chainL604k16h16_49 : ChainAt false policyL604k16h16 16 16 51753 35646 71293 :=
  ChainAt.cons partL604k16h16_49 (ChainAt.cons partL604k16h16_50 (chainL604k16h16_51))

private theorem chainL604k16h16_23 : ChainAt false policyL604k16h16 16 16 56251 0 71293 :=
  ChainAt.split (mid:=35646) (ChainAt.cons partL604k16h16_24 (ChainAt.cons partL604k16h16_25 (ChainAt.cons partL604k16h16_26 (chainL604k16h16_27)))) (ChainAt.cons partL604k16h16_46 (ChainAt.cons partL604k16h16_47 (ChainAt.cons partL604k16h16_48 (chainL604k16h16_49))))

private theorem partL604k16h16_67 : entry false policyL604k16h16 16 16 66210 61830 4 859783 71293 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_68 : entry false policyL604k16h16 16 16 61830 58354 4 808871 71293 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_69 : entry false policyL604k16h16 16 16 58354 55422 4 765493 71293 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_70 : entry false policyL604k16h16 16 16 55422 53014 4 726389 71293 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_71 : entry false policyL604k16h16 16 16 53014 50807 4 692185 71293 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_72 : entry false policyL604k16h16 16 16 50807 48800 5 658835 71293 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_73 : entry false policyL604k16h16 16 16 48800 46098 5 626501 71293 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_74 : entry false policyL604k16h16 16 16 46098 42344 5 579173 71293 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_75 : entry false policyL604k16h16 16 16 42344 34490 4 503156 71293 1000000 = true := by
  decide +kernel

private theorem partL604k16h16_76 : entry false policyL604k16h16 16 16 34490 11488 4 678374867212 71293 1000000 = true := by
  decide +kernel

private theorem chainL604k16h16_77 : ChainAt false policyL604k16h16 16 16 11488 71293 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 11488) < 71293)

private theorem chainL604k16h16_16 : ChainAt false policyL604k16h16 16 16 66210 0 1000000 :=
  ChainAt.split (mid:=71293) (ChainAt.cons partL604k16h16_17 (ChainAt.cons partL604k16h16_18 (ChainAt.cons partL604k16h16_19 (ChainAt.cons partL604k16h16_20 (ChainAt.cons partL604k16h16_21 (ChainAt.cons partL604k16h16_22 (chainL604k16h16_23))))))) (ChainAt.cons partL604k16h16_67 (ChainAt.cons partL604k16h16_68 (ChainAt.cons partL604k16h16_69 (ChainAt.cons partL604k16h16_70 (ChainAt.cons partL604k16h16_71 (ChainAt.cons partL604k16h16_72 (ChainAt.cons partL604k16h16_73 (ChainAt.cons partL604k16h16_74 (ChainAt.cons partL604k16h16_75 (ChainAt.cons partL604k16h16_76 (chainL604k16h16_77)))))))))))

private theorem chainL604k16h16_13 : ChainAt false policyL604k16h16 16 16 67406 0 1000000 :=
  ChainAt.cons partL604k16h16_13 (ChainAt.cons partL604k16h16_14 (ChainAt.cons partL604k16h16_15 (chainL604k16h16_16)))

private theorem coverL604k16h16 : Covers false policyL604k16h16 16 16 :=
  ChainAt.cons partL604k16h16_0 (ChainAt.cons partL604k16h16_1 (ChainAt.cons partL604k16h16_2 (ChainAt.cons partL604k16h16_3 (ChainAt.cons partL604k16h16_4 (ChainAt.cons partL604k16h16_5 (ChainAt.cons partL604k16h16_6 (ChainAt.cons partL604k16h16_7 (ChainAt.cons partL604k16h16_8 (ChainAt.cons partL604k16h16_9 (ChainAt.cons partL604k16h16_10 (ChainAt.cons partL604k16h16_11 (ChainAt.cons partL604k16h16_12 (chainL604k16h16_13)))))))))))))

theorem rangeL604k16h16 : Section 604 617 16 16 :=
  section_of (p:=9348) (u:=100407) (P:=37007) coverL604k16h16 tollL604k16h16 gainL604k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
