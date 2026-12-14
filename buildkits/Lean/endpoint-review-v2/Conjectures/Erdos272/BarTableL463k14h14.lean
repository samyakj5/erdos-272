module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 463 to 474, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL463k14h14 : Mid.Policy := ⟨463, 474, 36, 14, 11059, 101281, false⟩

private theorem gainL463k14h14 : WorstPoint.Gram.checkGain true 13 30423 463 12 = true := by
  decide +kernel

private theorem tollL463k14h14 : WorstPoint.crestToll policyL463k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL463k14h14_1 : entry false policyL463k14h14 14 14 254000 241412 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL463k14h14_2 : entry false policyL463k14h14 14 14 241412 238082 3 1970349 0 500000 = true := by
  decide +kernel

private theorem partL463k14h14_3 : entry false policyL463k14h14 14 14 238082 236843 3 1956747 0 500000 = true := by
  decide +kernel

private theorem partL463k14h14_5 : entry false policyL463k14h14 14 14 236843 221903 3 1951663 0 250000 = true := by
  decide +kernel

private theorem partL463k14h14_6 : entry false policyL463k14h14 14 14 221903 204975 3 5251894515 0 250000 = true := by
  decide +kernel

private theorem partL463k14h14_7 : entry false policyL463k14h14 14 14 204975 196344 3 5049821017 0 250000 = true := by
  decide +kernel

private theorem partL463k14h14_8 : entry false policyL463k14h14 14 14 196344 192085 3 5049782479 0 250000 = true := by
  decide +kernel

private theorem partL463k14h14_9 : entry false policyL463k14h14 14 14 192085 189799 3 5049763151 0 250000 = true := by
  decide +kernel

private theorem partL463k14h14_10 : entry false policyL463k14h14 14 14 189799 188562 3 4849752487 0 250000 = true := by
  decide +kernel

private theorem partL463k14h14_12 : entry false policyL463k14h14 14 14 188562 174564 3 4649746599 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_13 : entry false policyL463k14h14 14 14 174564 161261 3 4449680685 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_14 : entry false policyL463k14h14 14 14 161261 151285 3 4449615743 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_15 : entry false policyL463k14h14 14 14 151285 143094 3 4249565065 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_16 : entry false policyL463k14h14 14 14 143094 136546 3 4251522363 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_17 : entry false policyL463k14h14 14 14 136546 131582 3 4251487337 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_18 : entry false policyL463k14h14 14 14 131582 127339 3 4251460221 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_19 : entry false policyL463k14h14 14 14 127339 124391 3 4251436635 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_20 : entry false policyL463k14h14 14 14 124391 118244 3 4251420017 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_21 : entry false policyL463k14h14 14 14 118244 110320 4 4251384717 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_22 : entry false policyL463k14h14 14 14 110320 100929 4 4251337831 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_23 : entry false policyL463k14h14 14 14 100929 92341 4 4251280025 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_24 : entry false policyL463k14h14 14 14 92341 85899 4 4471224979 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_25 : entry false policyL463k14h14 14 14 85899 81022 4 4471181813 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_26 : entry false policyL463k14h14 14 14 81022 77562 4 4473148049 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_27 : entry false policyL463k14h14 14 14 77562 74830 4 4473123473 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_28 : entry false policyL463k14h14 14 14 74830 72633 4 4473103677 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_29 : entry false policyL463k14h14 14 14 72633 71346 4 4473087495 0 125000 = true := by
  decide +kernel

private theorem partL463k14h14_31 : entry false policyL463k14h14 14 14 71346 63840 4 4273077701 0 62500 = true := by
  decide +kernel

private theorem partL463k14h14_32 : entry false policyL463k14h14 14 14 63840 58468 4 4273019937 0 62500 = true := by
  decide +kernel

private theorem partL463k14h14_33 : entry false policyL463k14h14 14 14 58468 54795 4 4272976481 0 62500 = true := by
  decide +kernel

private theorem partL463k14h14_34 : entry false policyL463k14h14 14 14 54795 52058 4 4092945427 0 62500 = true := by
  decide +kernel

private theorem partL463k14h14_35 : entry false policyL463k14h14 14 14 52058 49802 4 4092921743 0 62500 = true := by
  decide +kernel

private theorem partL463k14h14_36 : entry false policyL463k14h14 14 14 49802 48434 4 4092901749 0 62500 = true := by
  decide +kernel

private theorem partL463k14h14_38 : entry false policyL463k14h14 14 14 48434 44590 4 3892889203 0 31250 = true := by
  decide +kernel

private theorem partL463k14h14_39 : entry false policyL463k14h14 14 14 44590 42221 4 3892853547 0 31250 = true := by
  decide +kernel

private theorem partL463k14h14_40 : entry false policyL463k14h14 14 14 42221 40826 4 3892830803 0 31250 = true := by
  decide +kernel

private theorem partL463k14h14_42 : entry false policyL463k14h14 14 14 40826 38478 4 895011708228 0 15625 = true := by
  decide +kernel

private theorem partL463k14h14_43 : entry false policyL463k14h14 14 14 38478 34171 4 905645695278 0 15625 = true := by
  decide +kernel

private theorem partL463k14h14_44 : entry false policyL463k14h14 14 14 34171 26157 4 925321669736 0 15625 = true := by
  decide +kernel

private theorem partL463k14h14_45 : entry false policyL463k14h14 14 14 26157 11054 4 962537614462 0 15625 = true := by
  decide +kernel

private theorem partL463k14h14_46 : entry false policyL463k14h14 14 14 11054 0 2 425554 0 15625 = true := by
  decide +kernel

private theorem partL463k14h14_47 : entry false policyL463k14h14 14 14 40826 38641 4 834007597714 15625 31250 = true := by
  decide +kernel

private theorem partL463k14h14_48 : entry false policyL463k14h14 14 14 38641 34611 4 843793583060 15625 31250 = true := by
  decide +kernel

private theorem partL463k14h14_49 : entry false policyL463k14h14 14 14 34611 27242 4 861987553792 15625 31250 = true := by
  decide +kernel

private theorem partL463k14h14_50 : entry false policyL463k14h14 14 14 27242 13324 4 895747490432 15625 31250 = true := by
  decide +kernel

private theorem partL463k14h14_51 : entry false policyL463k14h14 14 14 13324 0 2 334848 15625 31250 = true := by
  decide +kernel

private theorem chainL463k14h14_41 : ChainAt false policyL463k14h14 14 14 40826 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL463k14h14_42 (ChainAt.cons partL463k14h14_43 (ChainAt.cons partL463k14h14_44 (ChainAt.cons partL463k14h14_45 (ChainAt.endAt partL463k14h14_46))))) (ChainAt.cons partL463k14h14_47 (ChainAt.cons partL463k14h14_48 (ChainAt.cons partL463k14h14_49 (ChainAt.cons partL463k14h14_50 (ChainAt.endAt partL463k14h14_51)))))

private theorem partL463k14h14_52 : entry false policyL463k14h14 14 14 48434 43422 4 4092798815 31250 62500 = true := by
  decide +kernel

private theorem partL463k14h14_53 : entry false policyL463k14h14 14 14 43422 40000 4 4092741413 31250 62500 = true := by
  decide +kernel

private theorem partL463k14h14_54 : entry false policyL463k14h14 14 14 40000 37898 4 4094699215 31250 62500 = true := by
  decide +kernel

private theorem partL463k14h14_55 : entry false policyL463k14h14 14 14 37898 36682 4 667730 31250 62500 = true := by
  decide +kernel

private theorem partL463k14h14_56 : entry false policyL463k14h14 14 14 36682 33906 4 651298 31250 62500 = true := by
  decide +kernel

private theorem partL463k14h14_57 : entry false policyL463k14h14 14 14 33906 27724 4 611930 31250 62500 = true := by
  decide +kernel

private theorem partL463k14h14_58 : entry false policyL463k14h14 14 14 27724 13221 4 511900 31250 62500 = true := by
  decide +kernel

private theorem chainL463k14h14_59 : ChainAt false policyL463k14h14 14 14 13221 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 13221) < 31250)

private theorem chainL463k14h14_55 : ChainAt false policyL463k14h14 14 14 37898 31250 62500 :=
  ChainAt.cons partL463k14h14_55 (ChainAt.cons partL463k14h14_56 (ChainAt.cons partL463k14h14_57 (ChainAt.cons partL463k14h14_58 (chainL463k14h14_59))))

private theorem chainL463k14h14_37 : ChainAt false policyL463k14h14 14 14 48434 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL463k14h14_38 (ChainAt.cons partL463k14h14_39 (ChainAt.cons partL463k14h14_40 (chainL463k14h14_41)))) (ChainAt.cons partL463k14h14_52 (ChainAt.cons partL463k14h14_53 (ChainAt.cons partL463k14h14_54 (chainL463k14h14_55))))

private theorem partL463k14h14_60 : entry false policyL463k14h14 14 14 71346 61696 4 4672945329 62500 125000 = true := by
  decide +kernel

private theorem partL463k14h14_61 : entry false policyL463k14h14 14 14 61696 55222 4 4674843733 62500 125000 = true := by
  decide +kernel

private theorem partL463k14h14_62 : entry false policyL463k14h14 14 14 55222 49878 4 4474766281 62500 125000 = true := by
  decide +kernel

private theorem partL463k14h14_63 : entry false policyL463k14h14 14 14 49878 44533 4 4294694361 62500 125000 = true := by
  decide +kernel

private theorem partL463k14h14_64 : entry false policyL463k14h14 14 14 44533 39557 4 4094611749 62500 125000 = true := by
  decide +kernel

private theorem partL463k14h14_65 : entry false policyL463k14h14 14 14 39557 34478 4 515406 62500 125000 = true := by
  decide +kernel

private theorem partL463k14h14_66 : entry false policyL463k14h14 14 14 34478 21122 4 681681071052 62500 125000 = true := by
  decide +kernel

private theorem chainL463k14h14_67 : ChainAt false policyL463k14h14 14 14 21122 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 21122) < 62500)

private theorem chainL463k14h14_30 : ChainAt false policyL463k14h14 14 14 71346 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL463k14h14_31 (ChainAt.cons partL463k14h14_32 (ChainAt.cons partL463k14h14_33 (ChainAt.cons partL463k14h14_34 (ChainAt.cons partL463k14h14_35 (ChainAt.cons partL463k14h14_36 (chainL463k14h14_37))))))) (ChainAt.cons partL463k14h14_60 (ChainAt.cons partL463k14h14_61 (ChainAt.cons partL463k14h14_62 (ChainAt.cons partL463k14h14_63 (ChainAt.cons partL463k14h14_64 (ChainAt.cons partL463k14h14_65 (ChainAt.cons partL463k14h14_66 (chainL463k14h14_67))))))))

private theorem chainL463k14h14_27 : ChainAt false policyL463k14h14 14 14 77562 0 125000 :=
  ChainAt.cons partL463k14h14_27 (ChainAt.cons partL463k14h14_28 (ChainAt.cons partL463k14h14_29 (chainL463k14h14_30)))

private theorem chainL463k14h14_13 : ChainAt false policyL463k14h14 14 14 174564 0 125000 :=
  ChainAt.cons partL463k14h14_13 (ChainAt.cons partL463k14h14_14 (ChainAt.cons partL463k14h14_15 (ChainAt.cons partL463k14h14_16 (ChainAt.cons partL463k14h14_17 (ChainAt.cons partL463k14h14_18 (ChainAt.cons partL463k14h14_19 (ChainAt.cons partL463k14h14_20 (ChainAt.cons partL463k14h14_21 (ChainAt.cons partL463k14h14_22 (ChainAt.cons partL463k14h14_23 (ChainAt.cons partL463k14h14_24 (ChainAt.cons partL463k14h14_25 (ChainAt.cons partL463k14h14_26 (chainL463k14h14_27))))))))))))))

private theorem partL463k14h14_68 : entry false policyL463k14h14 14 14 188562 169770 3 4651701697 125000 250000 = true := by
  decide +kernel

private theorem partL463k14h14_69 : entry false policyL463k14h14 14 14 169770 153305 3 4449593175 125000 250000 = true := by
  decide +kernel

private theorem partL463k14h14_70 : entry false policyL463k14h14 14 14 153305 137291 3 4451490459 125000 250000 = true := by
  decide +kernel

private theorem partL463k14h14_71 : entry false policyL463k14h14 14 14 137291 119451 3 4451381573 125000 250000 = true := by
  decide +kernel

private theorem partL463k14h14_72 : entry false policyL463k14h14 14 14 119451 104888 4 4451246223 125000 250000 = true := by
  decide +kernel

private theorem partL463k14h14_73 : entry false policyL463k14h14 14 14 104888 90859 4 4653120297 125000 250000 = true := by
  decide +kernel

private theorem partL463k14h14_74 : entry false policyL463k14h14 14 14 90859 75730 4 4872978375 125000 250000 = true := by
  decide +kernel

private theorem partL463k14h14_75 : entry false policyL463k14h14 14 14 75730 59685 4 4674783299 125000 250000 = true := by
  decide +kernel

private theorem partL463k14h14_76 : entry false policyL463k14h14 14 14 59685 39521 5 4294391433 125000 250000 = true := by
  decide +kernel

private theorem chainL463k14h14_77 : ChainAt false policyL463k14h14 14 14 39521 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 39521) < 125000)

private theorem chainL463k14h14_69 : ChainAt false policyL463k14h14 14 14 169770 125000 250000 :=
  ChainAt.cons partL463k14h14_69 (ChainAt.cons partL463k14h14_70 (ChainAt.cons partL463k14h14_71 (ChainAt.cons partL463k14h14_72 (ChainAt.cons partL463k14h14_73 (ChainAt.cons partL463k14h14_74 (ChainAt.cons partL463k14h14_75 (ChainAt.cons partL463k14h14_76 (chainL463k14h14_77))))))))

private theorem chainL463k14h14_11 : ChainAt false policyL463k14h14 14 14 188562 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL463k14h14_12 (chainL463k14h14_13)) (ChainAt.cons partL463k14h14_68 (chainL463k14h14_69))

private theorem partL463k14h14_78 : entry false policyL463k14h14 14 14 236843 206482 3 1933109 250000 500000 = true := by
  decide +kernel

private theorem partL463k14h14_79 : entry false policyL463k14h14 14 14 206482 187586 3 5451756931 250000 500000 = true := by
  decide +kernel

private theorem partL463k14h14_80 : entry false policyL463k14h14 14 14 187586 176672 3 5051628701 250000 500000 = true := by
  decide +kernel

private theorem partL463k14h14_81 : entry false policyL463k14h14 14 14 176672 156422 3 4851547519 250000 500000 = true := by
  decide +kernel

private theorem partL463k14h14_82 : entry false policyL463k14h14 14 14 156422 140849 3 1372615 250000 500000 = true := by
  decide +kernel

private theorem partL463k14h14_83 : entry false policyL463k14h14 14 14 140849 122594 4 1214639 250000 500000 = true := by
  decide +kernel

private theorem partL463k14h14_84 : entry false policyL463k14h14 14 14 122594 97071 4 964897 250000 500000 = true := by
  decide +kernel

private theorem chainL463k14h14_85 : ChainAt false policyL463k14h14 14 14 97071 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 97071) < 250000)

private theorem chainL463k14h14_4 : ChainAt false policyL463k14h14 14 14 236843 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL463k14h14_5 (ChainAt.cons partL463k14h14_6 (ChainAt.cons partL463k14h14_7 (ChainAt.cons partL463k14h14_8 (ChainAt.cons partL463k14h14_9 (ChainAt.cons partL463k14h14_10 (chainL463k14h14_11))))))) (ChainAt.cons partL463k14h14_78 (ChainAt.cons partL463k14h14_79 (ChainAt.cons partL463k14h14_80 (ChainAt.cons partL463k14h14_81 (ChainAt.cons partL463k14h14_82 (ChainAt.cons partL463k14h14_83 (ChainAt.cons partL463k14h14_84 (chainL463k14h14_85))))))))

private theorem partL463k14h14_86 : entry false policyL463k14h14 14 14 254000 217619 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL463k14h14_87 : entry false policyL463k14h14 14 14 217619 178142 3 1699195 500000 1000000 = true := by
  decide +kernel

private theorem chainL463k14h14_88 : ChainAt false policyL463k14h14 14 14 178142 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 178142) < 500000)

private theorem chainL463k14h14_0 : ChainAt false policyL463k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL463k14h14_1 (ChainAt.cons partL463k14h14_2 (ChainAt.cons partL463k14h14_3 (chainL463k14h14_4)))) (ChainAt.cons partL463k14h14_86 (ChainAt.cons partL463k14h14_87 (chainL463k14h14_88)))

private theorem coverL463k14h14 : Covers false policyL463k14h14 14 14 :=
  chainL463k14h14_0

theorem rangeL463k14h14 : Section 463 474 14 14 :=
  section_of (N:=463) (M:=474) (k:=14) (H:=14) (p:=11059) (u:=101281) (P:=30423) coverL463k14h14 tollL463k14h14 gainL463k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
