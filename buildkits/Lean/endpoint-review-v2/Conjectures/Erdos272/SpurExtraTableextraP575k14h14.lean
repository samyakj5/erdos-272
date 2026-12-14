module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 575 to 631, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP575k14h14 : Mid.Policy := ⟨575, 631, 28, 14, 9497, 95071, false⟩

private theorem gainextraP575k14h14 : WorstPoint.Gram.checkGain false 14 28097 575 57 = true := by
  decide +kernel

private theorem tollextraP575k14h14 : WorstPoint.crestToll policyextraP575k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP575k14h14_0 : entry false policyextraP575k14h14 14 14 254000 164965 2 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_1 : entry false policyextraP575k14h14 14 14 164965 136339 3 1628637 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_2 : entry false policyextraP575k14h14 14 14 136339 119908 3 1480967 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_3 : entry false policyextraP575k14h14 14 14 119908 102782 3 1389111 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_4 : entry false policyextraP575k14h14 14 14 102782 89040 3 1286387 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_5 : entry false policyextraP575k14h14 14 14 89040 79371 3 1197585 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_6 : entry false policyextraP575k14h14 14 14 79371 72857 3 1130917 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_7 : entry false policyextraP575k14h14 14 14 72857 68390 4 1083683 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_8 : entry false policyextraP575k14h14 14 14 68390 64442 4 1050061 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_9 : entry false policyextraP575k14h14 14 14 64442 60979 4 1019419 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_10 : entry false policyextraP575k14h14 14 14 60979 57958 4 991759 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_11 : entry false policyextraP575k14h14 14 14 57958 55229 4 966981 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_12 : entry false policyextraP575k14h14 14 14 55229 52861 4 944037 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_13 : entry false policyextraP575k14h14 14 14 52861 50705 4 923663 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_14 : entry false policyextraP575k14h14 14 14 50705 48767 4 904713 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_15 : entry false policyextraP575k14h14 14 14 48767 46954 4 887333 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_16 : entry false policyextraP575k14h14 14 14 46954 45315 4 870757 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_17 : entry false policyextraP575k14h14 14 14 45315 43918 4 855495 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_18 : entry false policyextraP575k14h14 14 14 43918 42530 4 842267 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_19 : entry false policyextraP575k14h14 14 14 42530 41388 4 828915 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_20 : entry false policyextraP575k14h14 14 14 41388 40193 4 817763 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_21 : entry false policyextraP575k14h14 14 14 40193 39146 4 805929 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_22 : entry false policyextraP575k14h14 14 14 39146 38168 4 795415 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_23 : entry false policyextraP575k14h14 14 14 38168 37222 4 785467 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_24 : entry false policyextraP575k14h14 14 14 37222 36275 4 775723 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_25 : entry false policyextraP575k14h14 14 14 36275 35451 4 765841 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_26 : entry false policyextraP575k14h14 14 14 35451 34711 4 757139 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_27 : entry false policyextraP575k14h14 14 14 34711 34037 4 749237 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_28 : entry false policyextraP575k14h14 14 14 34037 33213 4 741967 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_29 : entry false policyextraP575k14h14 14 14 33213 32526 4 732979 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_30 : entry false policyextraP575k14h14 14 14 32526 31928 4 725401 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_31 : entry false policyextraP575k14h14 14 14 31928 31309 4 718739 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_32 : entry false policyextraP575k14h14 14 14 31309 30725 4 711775 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_33 : entry false policyextraP575k14h14 14 14 30725 30227 4 705143 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_34 : entry false policyextraP575k14h14 14 14 30227 29579 4 699439 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_35 : entry false policyextraP575k14h14 14 14 29579 29013 4 691943 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_36 : entry false policyextraP575k14h14 14 14 29013 28407 4 685331 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_37 : entry false policyextraP575k14h14 14 14 28407 27875 4 678177 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_38 : entry false policyextraP575k14h14 14 14 27875 27371 4 671835 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_39 : entry false policyextraP575k14h14 14 14 27371 26940 4 665769 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_40 : entry false policyextraP575k14h14 14 14 26940 26395 4 660539 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_41 : entry false policyextraP575k14h14 14 14 26395 25924 4 653863 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_42 : entry false policyextraP575k14h14 14 14 25924 25422 4 648039 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_43 : entry false policyextraP575k14h14 14 14 25422 24917 4 641773 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_44 : entry false policyextraP575k14h14 14 14 24917 24440 4 635407 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_45 : entry false policyextraP575k14h14 14 14 24440 24016 4 629333 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_46 : entry false policyextraP575k14h14 14 14 24016 23593 4 623885 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_47 : entry false policyextraP575k14h14 14 14 23593 23218 4 618403 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_48 : entry false policyextraP575k14h14 14 14 23218 22851 4 613501 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_49 : entry false policyextraP575k14h14 14 14 22851 22507 4 608663 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_50 : entry false policyextraP575k14h14 14 14 22507 22222 4 604095 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_51 : entry false policyextraP575k14h14 14 14 22222 21987 4 600283 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_52 : entry false policyextraP575k14h14 14 14 21987 21678 4 597123 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_53 : entry false policyextraP575k14h14 14 14 21678 21387 4 592941 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_54 : entry false policyextraP575k14h14 14 14 21387 21144 4 588973 0 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_56 : entry false policyextraP575k14h14 14 14 21144 19320 4 585641 0 21611 = true := by
  decide +kernel

private theorem partextraP575k14h14_57 : entry false policyextraP575k14h14 14 14 19320 17868 4 559987 0 21611 = true := by
  decide +kernel

private theorem partextraP575k14h14_58 : entry false policyextraP575k14h14 14 14 17868 16735 4 538687 0 21611 = true := by
  decide +kernel

private theorem partextraP575k14h14_59 : entry false policyextraP575k14h14 14 14 16735 13373 3 521456 0 21611 = true := by
  decide +kernel

private theorem partextraP575k14h14_60 : entry false policyextraP575k14h14 14 14 13373 2368 3 466568 0 21611 = true := by
  decide +kernel

private theorem partextraP575k14h14_61 : entry false policyextraP575k14h14 14 14 2368 0 2 198650 0 21611 = true := by
  decide +kernel

private theorem partextraP575k14h14_62 : entry false policyextraP575k14h14 14 14 21144 18371 4 456227 21611 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_63 : entry false policyextraP575k14h14 14 14 18371 11201 3 397816 21611 1000000 = true := by
  decide +kernel

private theorem partextraP575k14h14_64 : entry false policyextraP575k14h14 14 14 11201 0 2 1074143211898 21611 1000000 = true := by
  decide +kernel

private theorem chainextraP575k14h14_55 : ChainAt false policyextraP575k14h14 14 14 21144 0 1000000 :=
  ChainAt.split (mid:=21611) (ChainAt.cons partextraP575k14h14_56 (ChainAt.cons partextraP575k14h14_57 (ChainAt.cons partextraP575k14h14_58 (ChainAt.cons partextraP575k14h14_59 (ChainAt.cons partextraP575k14h14_60 (ChainAt.endAt partextraP575k14h14_61)))))) (ChainAt.cons partextraP575k14h14_62 (ChainAt.cons partextraP575k14h14_63 (ChainAt.endAt partextraP575k14h14_64)))

private theorem chainextraP575k14h14_41 : ChainAt false policyextraP575k14h14 14 14 26395 0 1000000 :=
  ChainAt.cons partextraP575k14h14_41 (ChainAt.cons partextraP575k14h14_42 (ChainAt.cons partextraP575k14h14_43 (ChainAt.cons partextraP575k14h14_44 (ChainAt.cons partextraP575k14h14_45 (ChainAt.cons partextraP575k14h14_46 (ChainAt.cons partextraP575k14h14_47 (ChainAt.cons partextraP575k14h14_48 (ChainAt.cons partextraP575k14h14_49 (ChainAt.cons partextraP575k14h14_50 (ChainAt.cons partextraP575k14h14_51 (ChainAt.cons partextraP575k14h14_52 (ChainAt.cons partextraP575k14h14_53 (ChainAt.cons partextraP575k14h14_54 (chainextraP575k14h14_55))))))))))))))

private theorem chainextraP575k14h14_27 : ChainAt false policyextraP575k14h14 14 14 34711 0 1000000 :=
  ChainAt.cons partextraP575k14h14_27 (ChainAt.cons partextraP575k14h14_28 (ChainAt.cons partextraP575k14h14_29 (ChainAt.cons partextraP575k14h14_30 (ChainAt.cons partextraP575k14h14_31 (ChainAt.cons partextraP575k14h14_32 (ChainAt.cons partextraP575k14h14_33 (ChainAt.cons partextraP575k14h14_34 (ChainAt.cons partextraP575k14h14_35 (ChainAt.cons partextraP575k14h14_36 (ChainAt.cons partextraP575k14h14_37 (ChainAt.cons partextraP575k14h14_38 (ChainAt.cons partextraP575k14h14_39 (ChainAt.cons partextraP575k14h14_40 (chainextraP575k14h14_41))))))))))))))

private theorem chainextraP575k14h14_13 : ChainAt false policyextraP575k14h14 14 14 52861 0 1000000 :=
  ChainAt.cons partextraP575k14h14_13 (ChainAt.cons partextraP575k14h14_14 (ChainAt.cons partextraP575k14h14_15 (ChainAt.cons partextraP575k14h14_16 (ChainAt.cons partextraP575k14h14_17 (ChainAt.cons partextraP575k14h14_18 (ChainAt.cons partextraP575k14h14_19 (ChainAt.cons partextraP575k14h14_20 (ChainAt.cons partextraP575k14h14_21 (ChainAt.cons partextraP575k14h14_22 (ChainAt.cons partextraP575k14h14_23 (ChainAt.cons partextraP575k14h14_24 (ChainAt.cons partextraP575k14h14_25 (ChainAt.cons partextraP575k14h14_26 (chainextraP575k14h14_27))))))))))))))

private theorem coverextraP575k14h14 : Covers false policyextraP575k14h14 14 14 :=
  ChainAt.cons partextraP575k14h14_0 (ChainAt.cons partextraP575k14h14_1 (ChainAt.cons partextraP575k14h14_2 (ChainAt.cons partextraP575k14h14_3 (ChainAt.cons partextraP575k14h14_4 (ChainAt.cons partextraP575k14h14_5 (ChainAt.cons partextraP575k14h14_6 (ChainAt.cons partextraP575k14h14_7 (ChainAt.cons partextraP575k14h14_8 (ChainAt.cons partextraP575k14h14_9 (ChainAt.cons partextraP575k14h14_10 (ChainAt.cons partextraP575k14h14_11 (ChainAt.cons partextraP575k14h14_12 (chainextraP575k14h14_13)))))))))))))

theorem rangeextraP575k14h14 : Section false 575 631 14 14 :=
  section_of (k:=14) (H:=14) (N:=575) (M:=631) (p:=9497) (u:=95071) (P:=28097) coverextraP575k14h14 tollextraP575k14h14 gainextraP575k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
