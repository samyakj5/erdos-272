module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 590 to 603, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL590k17h17 : Mid.Policy := ⟨590, 603, 29, 17, 10044, 101763, false⟩

private theorem gainextraL590k17h17 : WorstPoint.Gram.checkGain true 16 39472 590 14 = true := by
  decide +kernel

private theorem tollextraL590k17h17 : WorstPoint.crestToll policyextraL590k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL590k17h17_0 : entry false policyextraL590k17h17 17 17 254000 162203 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_1 : entry false policyextraL590k17h17 17 17 162203 143102 4 1614979 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_2 : entry false policyextraL590k17h17 17 17 143102 132911 4 1517155 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_3 : entry false policyextraL590k17h17 17 17 132911 127414 4 1462281 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_4 : entry false policyextraL590k17h17 17 17 127414 124548 4 1431805 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_5 : entry false policyextraL590k17h17 17 17 124548 116680 4 1415657 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_6 : entry false policyextraL590k17h17 17 17 116680 109642 4 1370341 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_7 : entry false policyextraL590k17h17 17 17 109642 104234 4 1328491 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_8 : entry false policyextraL590k17h17 17 17 104234 100431 4 1295413 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_9 : entry false policyextraL590k17h17 17 17 100431 98068 4 1271637 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_10 : entry false policyextraL590k17h17 17 17 98068 96552 4 1256635 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_11 : entry false policyextraL590k17h17 17 17 96552 95481 4 1246915 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_12 : entry false policyextraL590k17h17 17 17 95481 94762 4 1240003 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_13 : entry false policyextraL590k17h17 17 17 94762 94230 4 1235339 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_14 : entry false policyextraL590k17h17 17 17 94230 93928 4 1231879 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_16 : entry false policyextraL590k17h17 17 17 93928 88032 4 1229909 0 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_17 : entry false policyextraL590k17h17 17 17 88032 84861 4 1190809 0 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_18 : entry false policyextraL590k17h17 17 17 84861 83368 4 1169239 0 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_19 : entry false policyextraL590k17h17 17 17 83368 82534 5 1158943 0 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_20 : entry false policyextraL590k17h17 17 17 82534 81983 5 1153151 0 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_21 : entry false policyextraL590k17h17 17 17 81983 81630 5 1149309 0 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_23 : entry false policyextraL590k17h17 17 17 81630 78127 5 1146841 0 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_24 : entry false policyextraL590k17h17 17 17 78127 75917 5 1122051 0 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_25 : entry false policyextraL590k17h17 17 17 75917 74385 5 1106123 0 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_26 : entry false policyextraL590k17h17 17 17 74385 73448 5 1094947 0 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_27 : entry false policyextraL590k17h17 17 17 73448 72795 5 1088053 0 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_28 : entry false policyextraL590k17h17 17 17 72795 72367 5 1083223 0 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_29 : entry false policyextraL590k17h17 17 17 72367 72044 5 1080047 0 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_31 : entry false policyextraL590k17h17 17 17 72044 70001 5 1077643 0 26235 = true := by
  decide +kernel

private theorem partextraL590k17h17_32 : entry false policyextraL590k17h17 17 17 70001 67953 4 785017847326 0 26235 = true := by
  decide +kernel

private theorem partextraL590k17h17_33 : entry false policyextraL590k17h17 17 17 67953 64883 4 793745840456 0 26235 = true := by
  decide +kernel

private theorem partextraL590k17h17_34 : entry false policyextraL590k17h17 17 17 64883 60222 4 806905829790 0 26235 = true := by
  decide +kernel

private theorem partextraL590k17h17_35 : entry false policyextraL590k17h17 17 17 60222 53199 4 827063812670 0 26235 = true := by
  decide +kernel

private theorem partextraL590k17h17_36 : entry false policyextraL590k17h17 17 17 53199 42550 4 857863784460 0 26235 = true := by
  decide +kernel

private theorem partextraL590k17h17_37 : entry false policyextraL590k17h17 17 17 42550 26308 4 905591734698 0 26235 = true := by
  decide +kernel

private theorem partextraL590k17h17_38 : entry false policyextraL590k17h17 17 17 26308 0 4 652790 0 26235 = true := by
  decide +kernel

private theorem partextraL590k17h17_39 : entry false policyextraL590k17h17 17 17 72044 70427 5 1028879 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_40 : entry false policyextraL590k17h17 17 17 70427 69392 5 1015485 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_41 : entry false policyextraL590k17h17 17 17 69392 68648 5 1006811 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_42 : entry false policyextraL590k17h17 17 17 68648 68130 4 690397690922 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_43 : entry false policyextraL590k17h17 17 17 68130 67374 4 692571688696 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_44 : entry false policyextraL590k17h17 17 17 67374 66241 4 695751685418 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_45 : entry false policyextraL590k17h17 17 17 66241 64578 4 700525680428 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_46 : entry false policyextraL590k17h17 17 17 64578 62112 4 707553672936 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_47 : entry false policyextraL590k17h17 17 17 62112 58530 4 718025661436 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_48 : entry false policyextraL590k17h17 17 17 58530 53150 4 733341643832 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_49 : entry false policyextraL590k17h17 17 17 53150 45148 4 756585615098 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_50 : entry false policyextraL590k17h17 17 17 45148 33063 4 791709565982 26235 52470 = true := by
  decide +kernel

private theorem partextraL590k17h17_51 : entry false policyextraL590k17h17 17 17 33063 12034 4 623816 26235 52470 = true := by
  decide +kernel

private theorem chainextraL590k17h17_52 : ChainAt false policyextraL590k17h17 17 17 12034 26235 52470 :=
  ChainAt.close (by decide +kernel : min 52470 (Maple.exteriorCost 12034) < 26235)

private theorem chainextraL590k17h17_49 : ChainAt false policyextraL590k17h17 17 17 53150 26235 52470 :=
  ChainAt.cons partextraL590k17h17_49 (ChainAt.cons partextraL590k17h17_50 (ChainAt.cons partextraL590k17h17_51 (chainextraL590k17h17_52)))

private theorem chainextraL590k17h17_30 : ChainAt false policyextraL590k17h17 17 17 72044 0 52470 :=
  ChainAt.split (mid:=26235) (ChainAt.cons partextraL590k17h17_31 (ChainAt.cons partextraL590k17h17_32 (ChainAt.cons partextraL590k17h17_33 (ChainAt.cons partextraL590k17h17_34 (ChainAt.cons partextraL590k17h17_35 (ChainAt.cons partextraL590k17h17_36 (ChainAt.cons partextraL590k17h17_37 (ChainAt.endAt partextraL590k17h17_38)))))))) (ChainAt.cons partextraL590k17h17_39 (ChainAt.cons partextraL590k17h17_40 (ChainAt.cons partextraL590k17h17_41 (ChainAt.cons partextraL590k17h17_42 (ChainAt.cons partextraL590k17h17_43 (ChainAt.cons partextraL590k17h17_44 (ChainAt.cons partextraL590k17h17_45 (ChainAt.cons partextraL590k17h17_46 (ChainAt.cons partextraL590k17h17_47 (ChainAt.cons partextraL590k17h17_48 (chainextraL590k17h17_49)))))))))))

private theorem chainextraL590k17h17_27 : ChainAt false policyextraL590k17h17 17 17 73448 0 52470 :=
  ChainAt.cons partextraL590k17h17_27 (ChainAt.cons partextraL590k17h17_28 (ChainAt.cons partextraL590k17h17_29 (chainextraL590k17h17_30)))

private theorem partextraL590k17h17_53 : entry false policyextraL590k17h17 17 17 81630 78868 5 1056219 52470 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_54 : entry false policyextraL590k17h17 17 17 78868 77028 5 1032597 52470 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_55 : entry false policyextraL590k17h17 17 17 77028 75643 5 1016521 52470 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_56 : entry false policyextraL590k17h17 17 17 75643 74694 5 1004229 52470 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_57 : entry false policyextraL590k17h17 17 17 74694 74107 5 995709 52470 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_58 : entry false policyextraL590k17h17 17 17 74107 73727 5 990397 52470 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_59 : entry false policyextraL590k17h17 17 17 73727 73414 5 986943 52470 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_61 : entry false policyextraL590k17h17 17 17 73414 71443 5 984085 52470 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_62 : entry false policyextraL590k17h17 17 17 71443 69998 5 965879 52470 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_63 : entry false policyextraL590k17h17 17 17 69998 69045 5 952281 52470 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_64 : entry false policyextraL590k17h17 17 17 69045 68326 5 943191 52470 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_65 : entry false policyextraL590k17h17 17 17 68326 67871 5 936269 52470 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_66 : entry false policyextraL590k17h17 17 17 67871 67557 5 931857 52470 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_67 : entry false policyextraL590k17h17 17 17 67557 67325 5 928799 52470 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_69 : entry false policyextraL590k17h17 17 17 67325 65066 4 596755523284 52470 65587 = true := by
  decide +kernel

private theorem partextraL590k17h17_70 : entry false policyextraL590k17h17 17 17 65066 61649 4 606143510262 52470 65587 = true := by
  decide +kernel

private theorem partextraL590k17h17_71 : entry false policyextraL590k17h17 17 17 61649 56497 4 620429489392 52470 65587 = true := by
  decide +kernel

private theorem partextraL590k17h17_72 : entry false policyextraL590k17h17 17 17 56497 48752 4 642173454820 52470 65587 = true := by
  decide +kernel

private theorem partextraL590k17h17_73 : entry false policyextraL590k17h17 17 17 48752 36734 4 675343393614 52470 65587 = true := by
  decide +kernel

private theorem partextraL590k17h17_74 : entry false policyextraL590k17h17 17 17 36734 17377 4 728023260042 52470 65587 = true := by
  decide +kernel

private theorem chainextraL590k17h17_75 : ChainAt false policyextraL590k17h17 17 17 17377 52470 65587 :=
  ChainAt.close (by decide +kernel : min 65587 (Maple.exteriorCost 17377) < 52470)

private theorem chainextraL590k17h17_71 : ChainAt false policyextraL590k17h17 17 17 61649 52470 65587 :=
  ChainAt.cons partextraL590k17h17_71 (ChainAt.cons partextraL590k17h17_72 (ChainAt.cons partextraL590k17h17_73 (ChainAt.cons partextraL590k17h17_74 (chainextraL590k17h17_75))))

private theorem partextraL590k17h17_76 : entry false policyextraL590k17h17 17 17 67325 65817 5 889967 65587 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_77 : entry false policyextraL590k17h17 17 17 65817 63784 4 553833427642 65587 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_78 : entry false policyextraL590k17h17 17 17 63784 60717 4 562243413696 65587 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_79 : entry false policyextraL590k17h17 17 17 60717 56043 4 575001391338 65587 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_80 : entry false policyextraL590k17h17 17 17 56043 48941 4 594609353640 65587 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_81 : entry false policyextraL590k17h17 17 17 48941 37907 4 624797284916 65587 78705 = true := by
  decide +kernel

private theorem partextraL590k17h17_82 : entry false policyextraL590k17h17 17 17 37907 18716 4 449854 65587 78705 = true := by
  decide +kernel

private theorem chainextraL590k17h17_83 : ChainAt false policyextraL590k17h17 17 17 18716 65587 78705 :=
  ChainAt.close (by decide +kernel : min 78705 (Maple.exteriorCost 18716) < 65587)

private theorem chainextraL590k17h17_78 : ChainAt false policyextraL590k17h17 17 17 63784 65587 78705 :=
  ChainAt.cons partextraL590k17h17_78 (ChainAt.cons partextraL590k17h17_79 (ChainAt.cons partextraL590k17h17_80 (ChainAt.cons partextraL590k17h17_81 (ChainAt.cons partextraL590k17h17_82 (chainextraL590k17h17_83)))))

private theorem chainextraL590k17h17_68 : ChainAt false policyextraL590k17h17 17 17 67325 52470 78705 :=
  ChainAt.split (mid:=65587) (ChainAt.cons partextraL590k17h17_69 (ChainAt.cons partextraL590k17h17_70 (chainextraL590k17h17_71))) (ChainAt.cons partextraL590k17h17_76 (ChainAt.cons partextraL590k17h17_77 (chainextraL590k17h17_78)))

private theorem partextraL590k17h17_84 : entry false policyextraL590k17h17 17 17 73414 71060 5 916237 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_85 : entry false policyextraL590k17h17 17 17 71060 69238 5 890863 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_86 : entry false policyextraL590k17h17 17 17 69238 67894 5 870599 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_87 : entry false policyextraL590k17h17 17 17 67894 66891 5 855273 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_88 : entry false policyextraL590k17h17 17 17 66891 66050 5 843609 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_89 : entry false policyextraL590k17h17 17 17 66050 65419 5 833675 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_90 : entry false policyextraL590k17h17 17 17 65419 64940 5 826123 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_91 : entry false policyextraL590k17h17 17 17 64940 64554 5 820333 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_92 : entry false policyextraL590k17h17 17 17 64554 64209 5 815631 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_93 : entry false policyextraL590k17h17 17 17 64209 63945 5 811399 78705 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_95 : entry false policyextraL590k17h17 17 17 63945 61802 4 512633320772 78705 91823 = true := by
  decide +kernel

private theorem partextraL590k17h17_96 : entry false policyextraL590k17h17 17 17 61802 58500 4 521471302534 78705 91823 = true := by
  decide +kernel

private theorem partextraL590k17h17_97 : entry false policyextraL590k17h17 17 17 58500 53460 4 535169272024 78705 91823 = true := by
  decide +kernel

private theorem partextraL590k17h17_98 : entry false policyextraL590k17h17 17 17 53460 45590 4 556267218174 78705 91823 = true := by
  decide +kernel

private theorem partextraL590k17h17_99 : entry false policyextraL590k17h17 17 17 45590 32740 4 589689104054 78705 91823 = true := by
  decide +kernel

private theorem chainextraL590k17h17_100 : ChainAt false policyextraL590k17h17 17 17 32740 78705 91823 :=
  ChainAt.close (by decide +kernel : min 91823 (Maple.exteriorCost 32740) < 78705)

private theorem partextraL590k17h17_101 : entry false policyextraL590k17h17 17 17 63945 61860 5 755329 91823 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_102 : entry false policyextraL590k17h17 17 17 61860 59145 4 472521197662 91823 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_103 : entry false policyextraL590k17h17 17 17 59145 54991 4 483695166782 91823 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_104 : entry false policyextraL590k17h17 17 17 54991 48337 4 500919111646 91823 104941 = true := by
  decide +kernel

private theorem partextraL590k17h17_105 : entry false policyextraL590k17h17 17 17 48337 36029 4 528832985800 91823 104941 = true := by
  decide +kernel

private theorem chainextraL590k17h17_106 : ChainAt false policyextraL590k17h17 17 17 36029 91823 104941 :=
  ChainAt.close (by decide +kernel : min 104941 (Maple.exteriorCost 36029) < 91823)

private theorem chainextraL590k17h17_94 : ChainAt false policyextraL590k17h17 17 17 63945 78705 104941 :=
  ChainAt.split (mid:=91823) (ChainAt.cons partextraL590k17h17_95 (ChainAt.cons partextraL590k17h17_96 (ChainAt.cons partextraL590k17h17_97 (ChainAt.cons partextraL590k17h17_98 (ChainAt.cons partextraL590k17h17_99 (chainextraL590k17h17_100)))))) (ChainAt.cons partextraL590k17h17_101 (ChainAt.cons partextraL590k17h17_102 (ChainAt.cons partextraL590k17h17_103 (ChainAt.cons partextraL590k17h17_104 (ChainAt.cons partextraL590k17h17_105 (chainextraL590k17h17_106))))))

private theorem chainextraL590k17h17_60 : ChainAt false policyextraL590k17h17 17 17 73414 52470 104941 :=
  ChainAt.split (mid:=78705) (ChainAt.cons partextraL590k17h17_61 (ChainAt.cons partextraL590k17h17_62 (ChainAt.cons partextraL590k17h17_63 (ChainAt.cons partextraL590k17h17_64 (ChainAt.cons partextraL590k17h17_65 (ChainAt.cons partextraL590k17h17_66 (ChainAt.cons partextraL590k17h17_67 (chainextraL590k17h17_68)))))))) (ChainAt.cons partextraL590k17h17_84 (ChainAt.cons partextraL590k17h17_85 (ChainAt.cons partextraL590k17h17_86 (ChainAt.cons partextraL590k17h17_87 (ChainAt.cons partextraL590k17h17_88 (ChainAt.cons partextraL590k17h17_89 (ChainAt.cons partextraL590k17h17_90 (ChainAt.cons partextraL590k17h17_91 (ChainAt.cons partextraL590k17h17_92 (ChainAt.cons partextraL590k17h17_93 (chainextraL590k17h17_94)))))))))))

private theorem chainextraL590k17h17_57 : ChainAt false policyextraL590k17h17 17 17 74694 52470 104941 :=
  ChainAt.cons partextraL590k17h17_57 (ChainAt.cons partextraL590k17h17_58 (ChainAt.cons partextraL590k17h17_59 (chainextraL590k17h17_60)))

private theorem chainextraL590k17h17_22 : ChainAt false policyextraL590k17h17 17 17 81630 0 104941 :=
  ChainAt.split (mid:=52470) (ChainAt.cons partextraL590k17h17_23 (ChainAt.cons partextraL590k17h17_24 (ChainAt.cons partextraL590k17h17_25 (ChainAt.cons partextraL590k17h17_26 (chainextraL590k17h17_27))))) (ChainAt.cons partextraL590k17h17_53 (ChainAt.cons partextraL590k17h17_54 (ChainAt.cons partextraL590k17h17_55 (ChainAt.cons partextraL590k17h17_56 (chainextraL590k17h17_57)))))

private theorem partextraL590k17h17_107 : entry false policyextraL590k17h17 17 17 93928 89835 4 1054937 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_108 : entry false policyextraL590k17h17 17 17 89835 87098 4 1015059 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_109 : entry false policyextraL590k17h17 17 17 87098 84626 5 987247 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_110 : entry false policyextraL590k17h17 17 17 84626 82382 5 961239 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_111 : entry false policyextraL590k17h17 17 17 82382 80120 5 936819 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_112 : entry false policyextraL590k17h17 17 17 80120 78020 5 911339 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_113 : entry false policyextraL590k17h17 17 17 78020 76102 5 886819 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_114 : entry false policyextraL590k17h17 17 17 76102 74230 5 863619 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_115 : entry false policyextraL590k17h17 17 17 74230 72531 5 840145 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_116 : entry false policyextraL590k17h17 17 17 72531 70725 5 818051 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_117 : entry false policyextraL590k17h17 17 17 70725 69000 5 793645 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_118 : entry false policyextraL590k17h17 17 17 69000 67205 5 769331 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_119 : entry false policyextraL590k17h17 17 17 67205 65390 5 742847 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_120 : entry false policyextraL590k17h17 17 17 65390 63495 5 714645 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_121 : entry false policyextraL590k17h17 17 17 63495 61408 5 683397 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_122 : entry false policyextraL590k17h17 17 17 61408 59028 5 646377 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_123 : entry false policyextraL590k17h17 17 17 59028 56235 5 599851 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_124 : entry false policyextraL590k17h17 17 17 56235 50632 4 447166983976 104941 1000000 = true := by
  decide +kernel

private theorem partextraL590k17h17_125 : entry false policyextraL590k17h17 17 17 50632 36062 4 470414805270 104941 1000000 = true := by
  decide +kernel

private theorem chainextraL590k17h17_126 : ChainAt false policyextraL590k17h17 17 17 36062 104941 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 36062) < 104941)

private theorem chainextraL590k17h17_118 : ChainAt false policyextraL590k17h17 17 17 69000 104941 1000000 :=
  ChainAt.cons partextraL590k17h17_118 (ChainAt.cons partextraL590k17h17_119 (ChainAt.cons partextraL590k17h17_120 (ChainAt.cons partextraL590k17h17_121 (ChainAt.cons partextraL590k17h17_122 (ChainAt.cons partextraL590k17h17_123 (ChainAt.cons partextraL590k17h17_124 (ChainAt.cons partextraL590k17h17_125 (chainextraL590k17h17_126))))))))

private theorem chainextraL590k17h17_15 : ChainAt false policyextraL590k17h17 17 17 93928 0 1000000 :=
  ChainAt.split (mid:=104941) (ChainAt.cons partextraL590k17h17_16 (ChainAt.cons partextraL590k17h17_17 (ChainAt.cons partextraL590k17h17_18 (ChainAt.cons partextraL590k17h17_19 (ChainAt.cons partextraL590k17h17_20 (ChainAt.cons partextraL590k17h17_21 (chainextraL590k17h17_22))))))) (ChainAt.cons partextraL590k17h17_107 (ChainAt.cons partextraL590k17h17_108 (ChainAt.cons partextraL590k17h17_109 (ChainAt.cons partextraL590k17h17_110 (ChainAt.cons partextraL590k17h17_111 (ChainAt.cons partextraL590k17h17_112 (ChainAt.cons partextraL590k17h17_113 (ChainAt.cons partextraL590k17h17_114 (ChainAt.cons partextraL590k17h17_115 (ChainAt.cons partextraL590k17h17_116 (ChainAt.cons partextraL590k17h17_117 (chainextraL590k17h17_118))))))))))))

private theorem chainextraL590k17h17_13 : ChainAt false policyextraL590k17h17 17 17 94762 0 1000000 :=
  ChainAt.cons partextraL590k17h17_13 (ChainAt.cons partextraL590k17h17_14 (chainextraL590k17h17_15))

private theorem coverextraL590k17h17 : Covers false policyextraL590k17h17 17 17 :=
  ChainAt.cons partextraL590k17h17_0 (ChainAt.cons partextraL590k17h17_1 (ChainAt.cons partextraL590k17h17_2 (ChainAt.cons partextraL590k17h17_3 (ChainAt.cons partextraL590k17h17_4 (ChainAt.cons partextraL590k17h17_5 (ChainAt.cons partextraL590k17h17_6 (ChainAt.cons partextraL590k17h17_7 (ChainAt.cons partextraL590k17h17_8 (ChainAt.cons partextraL590k17h17_9 (ChainAt.cons partextraL590k17h17_10 (ChainAt.cons partextraL590k17h17_11 (ChainAt.cons partextraL590k17h17_12 (chainextraL590k17h17_13)))))))))))))

theorem rangeextraL590k17h17 : Section 590 603 17 17 :=
  section_of (k:=17) (H:=17) (N:=590) (M:=603) (p:=10044) (u:=101763) (P:=39472) coverextraL590k17h17 tollextraL590k17h17 gainextraL590k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
