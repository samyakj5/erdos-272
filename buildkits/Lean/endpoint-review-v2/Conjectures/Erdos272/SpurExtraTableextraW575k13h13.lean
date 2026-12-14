module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 631, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraW575k13h13 : Mid.Policy := ⟨575, 631, 26, 13, 9192, 94134, false⟩

private theorem gainextraW575k13h13 : WorstPoint.Gram.checkGain false 13 25732 575 57 = true := by
  decide +kernel

private theorem tollextraW575k13h13 : WorstPoint.crestToll policyextraW575k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraW575k13h13_0 : entry false policyextraW575k13h13 13 13 254000 151290 2 999 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_1 : entry false policyextraW575k13h13 13 13 151290 129999 2 1559843 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_2 : entry false policyextraW575k13h13 13 13 129999 120224 3 1446217 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_3 : entry false policyextraW575k13h13 13 13 120224 106183 3 1390935 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_4 : entry false policyextraW575k13h13 13 13 106183 92999 3 1307431 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_5 : entry false policyextraW575k13h13 13 13 92999 82975 3 1223831 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_6 : entry false policyextraW575k13h13 13 13 82975 75387 3 1156217 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_7 : entry false policyextraW575k13h13 13 13 75387 69598 3 1102269 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_8 : entry false policyextraW575k13h13 13 13 69598 65370 3 1059259 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_9 : entry false policyextraW575k13h13 13 13 65370 62307 3 1026705 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_10 : entry false policyextraW575k13h13 13 13 62307 60048 3 1002457 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_11 : entry false policyextraW575k13h13 13 13 60048 58406 3 984189 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_12 : entry false policyextraW575k13h13 13 13 58406 57174 3 970695 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_13 : entry false policyextraW575k13h13 13 13 57174 56254 3 960445 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_14 : entry false policyextraW575k13h13 13 13 56254 55551 3 952719 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_15 : entry false policyextraW575k13h13 13 13 55551 55106 3 946773 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_16 : entry false policyextraW575k13h13 13 13 55106 54780 3 942989 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_17 : entry false policyextraW575k13h13 13 13 54780 54545 3 940207 0 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_19 : entry false policyextraW575k13h13 13 13 54545 50339 3 938197 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_20 : entry false policyextraW575k13h13 13 13 50339 47906 3 901457 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_21 : entry false policyextraW575k13h13 13 13 47906 46365 3 879499 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_22 : entry false policyextraW575k13h13 13 13 46365 45483 3 865303 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_23 : entry false policyextraW575k13h13 13 13 45483 44776 4 857071 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_24 : entry false policyextraW575k13h13 13 13 44776 44089 4 850415 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_25 : entry false policyextraW575k13h13 13 13 44089 43511 4 843897 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_26 : entry false policyextraW575k13h13 13 13 43511 42994 4 838373 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_27 : entry false policyextraW575k13h13 13 13 42994 42577 4 833401 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_28 : entry false policyextraW575k13h13 13 13 42577 42261 4 829369 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_29 : entry false policyextraW575k13h13 13 13 42261 41902 4 826301 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_30 : entry false policyextraW575k13h13 13 13 41902 41528 4 822801 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_31 : entry false policyextraW575k13h13 13 13 41528 41231 4 819139 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_32 : entry false policyextraW575k13h13 13 13 41231 40999 4 816219 0 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_34 : entry false policyextraW575k13h13 13 13 40999 38352 4 813931 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_35 : entry false policyextraW575k13h13 13 13 38352 35942 4 787349 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_36 : entry false policyextraW575k13h13 13 13 35942 33739 4 762337 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_37 : entry false policyextraW575k13h13 13 13 33739 31752 4 738729 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_38 : entry false policyextraW575k13h13 13 13 31752 29909 4 716765 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_39 : entry false policyextraW575k13h13 13 13 29909 28156 4 695771 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_40 : entry false policyextraW575k13h13 13 13 28156 26496 4 675191 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_41 : entry false policyextraW575k13h13 13 13 26496 24903 4 655105 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_42 : entry false policyextraW575k13h13 13 13 24903 23346 4 635229 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_43 : entry false policyextraW575k13h13 13 13 23346 21752 4 615177 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_44 : entry false policyextraW575k13h13 13 13 21752 20339 4 593945 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_45 : entry false policyextraW575k13h13 13 13 20339 18886 4 574461 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_46 : entry false policyextraW575k13h13 13 13 18886 17593 4 553707 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_47 : entry false policyextraW575k13h13 13 13 17593 16434 4 534557 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_48 : entry false policyextraW575k13h13 13 13 16434 15493 4 516783 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_49 : entry false policyextraW575k13h13 13 13 15493 14640 4 501885 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_50 : entry false policyextraW575k13h13 13 13 14640 13908 4 487985 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_51 : entry false policyextraW575k13h13 13 13 13908 13266 4 475731 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_52 : entry false policyextraW575k13h13 13 13 13266 12574 4 464715 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_53 : entry false policyextraW575k13h13 13 13 12574 11889 4 452537 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_54 : entry false policyextraW575k13h13 13 13 11889 9396 3 440148 0 28948 = true := by
  decide +kernel

private theorem partextraW575k13h13_55 : entry false policyextraW575k13h13 13 13 9396 0 3 391732 0 28948 = true := by
  decide +kernel

private theorem chainextraW575k13h13_41 : ChainAt false policyextraW575k13h13 13 13 26496 0 28948 :=
  ChainAt.cons partextraW575k13h13_41 (ChainAt.cons partextraW575k13h13_42 (ChainAt.cons partextraW575k13h13_43 (ChainAt.cons partextraW575k13h13_44 (ChainAt.cons partextraW575k13h13_45 (ChainAt.cons partextraW575k13h13_46 (ChainAt.cons partextraW575k13h13_47 (ChainAt.cons partextraW575k13h13_48 (ChainAt.cons partextraW575k13h13_49 (ChainAt.cons partextraW575k13h13_50 (ChainAt.cons partextraW575k13h13_51 (ChainAt.cons partextraW575k13h13_52 (ChainAt.cons partextraW575k13h13_53 (ChainAt.cons partextraW575k13h13_54 (ChainAt.endAt partextraW575k13h13_55))))))))))))))

private theorem partextraW575k13h13_56 : entry false policyextraW575k13h13 13 13 40999 38039 4 715925 28948 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_57 : entry false policyextraW575k13h13 13 13 38039 35112 4 678657 28948 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_58 : entry false policyextraW575k13h13 13 13 35112 32250 4 639445 28948 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_59 : entry false policyextraW575k13h13 13 13 32250 29299 4 598339 28948 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_60 : entry false policyextraW575k13h13 13 13 29299 26215 4 552359 28948 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_61 : entry false policyextraW575k13h13 13 13 26215 22466 4 499171 28948 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_62 : entry false policyextraW575k13h13 13 13 22466 17863 4 424147 28948 57897 = true := by
  decide +kernel

private theorem partextraW575k13h13_63 : entry false policyextraW575k13h13 13 13 17863 11992 4 301847 28948 57897 = true := by
  decide +kernel

private theorem chainextraW575k13h13_64 : ChainAt false policyextraW575k13h13 13 13 11992 28948 57897 :=
  ChainAt.close (by decide +kernel : min 57897 (Maple.exteriorCost 11992) < 28948)

private theorem chainextraW575k13h13_63 : ChainAt false policyextraW575k13h13 13 13 17863 28948 57897 :=
  ChainAt.cons partextraW575k13h13_63 (chainextraW575k13h13_64)

private theorem chainextraW575k13h13_33 : ChainAt false policyextraW575k13h13 13 13 40999 0 57897 :=
  ChainAt.split (mid:=28948) (ChainAt.cons partextraW575k13h13_34 (ChainAt.cons partextraW575k13h13_35 (ChainAt.cons partextraW575k13h13_36 (ChainAt.cons partextraW575k13h13_37 (ChainAt.cons partextraW575k13h13_38 (ChainAt.cons partextraW575k13h13_39 (ChainAt.cons partextraW575k13h13_40 (chainextraW575k13h13_41)))))))) (ChainAt.cons partextraW575k13h13_56 (ChainAt.cons partextraW575k13h13_57 (ChainAt.cons partextraW575k13h13_58 (ChainAt.cons partextraW575k13h13_59 (ChainAt.cons partextraW575k13h13_60 (ChainAt.cons partextraW575k13h13_61 (ChainAt.cons partextraW575k13h13_62 (chainextraW575k13h13_63))))))))

private theorem chainextraW575k13h13_27 : ChainAt false policyextraW575k13h13 13 13 42994 0 57897 :=
  ChainAt.cons partextraW575k13h13_27 (ChainAt.cons partextraW575k13h13_28 (ChainAt.cons partextraW575k13h13_29 (ChainAt.cons partextraW575k13h13_30 (ChainAt.cons partextraW575k13h13_31 (ChainAt.cons partextraW575k13h13_32 (chainextraW575k13h13_33))))))

private theorem partextraW575k13h13_65 : entry false policyextraW575k13h13 13 13 54545 51081 3 770143 57897 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_66 : entry false policyextraW575k13h13 13 13 51081 48181 4 726037 57897 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_67 : entry false policyextraW575k13h13 13 13 48181 44681 4 686477 57897 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_68 : entry false policyextraW575k13h13 13 13 44681 40313 4 634703 57897 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_69 : entry false policyextraW575k13h13 13 13 40313 34634 4 561655 57897 1000000 = true := by
  decide +kernel

private theorem partextraW575k13h13_70 : entry false policyextraW575k13h13 13 13 34634 26506 4 442869 57897 1000000 = true := by
  decide +kernel

private theorem chainextraW575k13h13_71 : ChainAt false policyextraW575k13h13 13 13 26506 57897 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 26506) < 57897)

private theorem chainextraW575k13h13_18 : ChainAt false policyextraW575k13h13 13 13 54545 0 1000000 :=
  ChainAt.split (mid:=57897) (ChainAt.cons partextraW575k13h13_19 (ChainAt.cons partextraW575k13h13_20 (ChainAt.cons partextraW575k13h13_21 (ChainAt.cons partextraW575k13h13_22 (ChainAt.cons partextraW575k13h13_23 (ChainAt.cons partextraW575k13h13_24 (ChainAt.cons partextraW575k13h13_25 (ChainAt.cons partextraW575k13h13_26 (chainextraW575k13h13_27))))))))) (ChainAt.cons partextraW575k13h13_65 (ChainAt.cons partextraW575k13h13_66 (ChainAt.cons partextraW575k13h13_67 (ChainAt.cons partextraW575k13h13_68 (ChainAt.cons partextraW575k13h13_69 (ChainAt.cons partextraW575k13h13_70 (chainextraW575k13h13_71)))))))

private theorem chainextraW575k13h13_13 : ChainAt false policyextraW575k13h13 13 13 57174 0 1000000 :=
  ChainAt.cons partextraW575k13h13_13 (ChainAt.cons partextraW575k13h13_14 (ChainAt.cons partextraW575k13h13_15 (ChainAt.cons partextraW575k13h13_16 (ChainAt.cons partextraW575k13h13_17 (chainextraW575k13h13_18)))))

private theorem coverextraW575k13h13 : Covers false policyextraW575k13h13 13 13 :=
  ChainAt.cons partextraW575k13h13_0 (ChainAt.cons partextraW575k13h13_1 (ChainAt.cons partextraW575k13h13_2 (ChainAt.cons partextraW575k13h13_3 (ChainAt.cons partextraW575k13h13_4 (ChainAt.cons partextraW575k13h13_5 (ChainAt.cons partextraW575k13h13_6 (ChainAt.cons partextraW575k13h13_7 (ChainAt.cons partextraW575k13h13_8 (ChainAt.cons partextraW575k13h13_9 (ChainAt.cons partextraW575k13h13_10 (ChainAt.cons partextraW575k13h13_11 (ChainAt.cons partextraW575k13h13_12 (chainextraW575k13h13_13)))))))))))))

theorem rangeextraW575k13h13 : Section false 575 631 13 13 :=
  section_of (k:=13) (H:=13) (N:=575) (M:=631) (p:=9192) (u:=94134) (P:=25732) coverextraW575k13h13 tollextraW575k13h13 gainextraW575k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
