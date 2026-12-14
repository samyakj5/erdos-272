module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 703 to 714, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL703k17h17 : Mid.Policy := ⟨703, 714, 8, 5, 8787, 99808, false⟩

private theorem gainL703k17h17 : WorstPoint.Gram.checkGain true 16 40888 703 12 = true := by
  decide +kernel

private theorem tollL703k17h17 : WorstPoint.hitToll policyL703k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL703k17h17_0 : entry false policyL703k17h17 17 17 254000 136444 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_1 : entry false policyL703k17h17 17 17 136444 112701 4 1480735 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_2 : entry false policyL703k17h17 17 17 112701 92931 4 1346041 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_3 : entry false policyL703k17h17 17 17 92931 80224 4 1222585 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_4 : entry false policyL703k17h17 17 17 80224 72052 4 1136155 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_5 : entry false policyL703k17h17 17 17 72052 66290 4 1076903 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_6 : entry false policyL703k17h17 17 17 66290 62404 4 1033075 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_7 : entry false policyL703k17h17 17 17 62404 59488 4 1002433 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_8 : entry false policyL703k17h17 17 17 59488 57540 4 978809 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_9 : entry false policyL703k17h17 17 17 57540 56117 4 962701 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_10 : entry false policyL703k17h17 17 17 56117 55147 4 950763 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_11 : entry false policyL703k17h17 17 17 55147 54475 4 942537 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_12 : entry false policyL703k17h17 17 17 54475 54054 4 936797 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_13 : entry false policyL703k17h17 17 17 54054 53756 4 933183 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_14 : entry false policyL703k17h17 17 17 53756 53512 4 930615 0 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_16 : entry false policyL703k17h17 17 17 53512 50277 4 928509 0 56731 = true := by
  decide +kernel

private theorem partL703k17h17_17 : entry false policyL703k17h17 17 17 50277 48375 4 900103 0 56731 = true := by
  decide +kernel

private theorem partL703k17h17_18 : entry false policyL703k17h17 17 17 48375 47248 4 882975 0 56731 = true := by
  decide +kernel

private theorem partL703k17h17_19 : entry false policyL703k17h17 17 17 47248 46514 4 872667 0 56731 = true := by
  decide +kernel

private theorem partL703k17h17_20 : entry false policyL703k17h17 17 17 46514 46027 4 865887 0 56731 = true := by
  decide +kernel

private theorem partL703k17h17_21 : entry false policyL703k17h17 17 17 46027 45740 4 861359 0 56731 = true := by
  decide +kernel

private theorem partL703k17h17_23 : entry false policyL703k17h17 17 17 45740 43974 4 858679 0 28365 = true := by
  decide +kernel

private theorem partL703k17h17_24 : entry false policyL703k17h17 17 17 43974 42909 4 842001 0 28365 = true := by
  decide +kernel

private theorem partL703k17h17_25 : entry false policyL703k17h17 17 17 42909 41191 4 831780 0 28365 = true := by
  decide +kernel

private theorem partL703k17h17_26 : entry false policyL703k17h17 17 17 41191 37651 4 815024 0 28365 = true := by
  decide +kernel

private theorem partL703k17h17_27 : entry false policyL703k17h17 17 17 37651 30303 4 779356 0 28365 = true := by
  decide +kernel

private theorem partL703k17h17_28 : entry false policyL703k17h17 17 17 30303 14525 4 699512 0 28365 = true := by
  decide +kernel

private theorem partL703k17h17_29 : entry false policyL703k17h17 17 17 14525 0 2 485280 0 28365 = true := by
  decide +kernel

private theorem chainL703k17h17_27 : ChainAt false policyL703k17h17 17 17 37651 0 28365 :=
  ChainAt.cons partL703k17h17_27 (ChainAt.cons partL703k17h17_28 (ChainAt.endAt partL703k17h17_29))

private theorem partL703k17h17_30 : entry false policyL703k17h17 17 17 45740 45031 4 858679 28365 56731 = true := by
  decide +kernel

private theorem partL703k17h17_31 : entry false policyL703k17h17 17 17 45031 44088 4 852022 28365 56731 = true := by
  decide +kernel

private theorem partL703k17h17_32 : entry false policyL703k17h17 17 17 44088 42147 4 843086 28365 56731 = true := by
  decide +kernel

private theorem partL703k17h17_33 : entry false policyL703k17h17 17 17 42147 38142 4 824390 28365 56731 = true := by
  decide +kernel

private theorem partL703k17h17_34 : entry false policyL703k17h17 17 17 38142 29753 4 784400 28365 56731 = true := by
  decide +kernel

private theorem partL703k17h17_35 : entry false policyL703k17h17 17 17 29753 11497 4 693164 28365 56731 = true := by
  decide +kernel

private theorem chainL703k17h17_36 : ChainAt false policyL703k17h17 17 17 11497 28365 56731 :=
  ChainAt.close (by decide +kernel : min 56731 (Maple.exteriorCost 11497) < 28365)

private theorem chainL703k17h17_34 : ChainAt false policyL703k17h17 17 17 38142 28365 56731 :=
  ChainAt.cons partL703k17h17_34 (ChainAt.cons partL703k17h17_35 (chainL703k17h17_36))

private theorem chainL703k17h17_22 : ChainAt false policyL703k17h17 17 17 45740 0 56731 :=
  ChainAt.split (mid:=28365) (ChainAt.cons partL703k17h17_23 (ChainAt.cons partL703k17h17_24 (ChainAt.cons partL703k17h17_25 (ChainAt.cons partL703k17h17_26 (chainL703k17h17_27))))) (ChainAt.cons partL703k17h17_30 (ChainAt.cons partL703k17h17_31 (ChainAt.cons partL703k17h17_32 (ChainAt.cons partL703k17h17_33 (chainL703k17h17_34)))))

private theorem partL703k17h17_37 : entry false policyL703k17h17 17 17 53512 52164 4 928509 56731 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_38 : entry false policyL703k17h17 17 17 52164 51041 4 916779 56731 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_39 : entry false policyL703k17h17 17 17 51041 50257 4 906893 56731 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_40 : entry false policyL703k17h17 17 17 50257 49655 4 899925 56731 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_41 : entry false policyL703k17h17 17 17 49655 49210 4 894539 56731 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_42 : entry false policyL703k17h17 17 17 49210 48894 4 890535 56731 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_43 : entry false policyL703k17h17 17 17 48894 48650 4 887681 56731 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_45 : entry false policyL703k17h17 17 17 48650 47146 4 885471 56731 79645 = true := by
  decide +kernel

private theorem partL703k17h17_46 : entry false policyL703k17h17 17 17 47146 46048 4 871727 56731 79645 = true := by
  decide +kernel

private theorem partL703k17h17_47 : entry false policyL703k17h17 17 17 46048 43734 4 861552 56731 79645 = true := by
  decide +kernel

private theorem partL703k17h17_48 : entry false policyL703k17h17 17 17 43734 38926 4 839708 56731 79645 = true := by
  decide +kernel

private theorem partL703k17h17_49 : entry false policyL703k17h17 17 17 38926 28549 4 792388 56731 79645 = true := by
  decide +kernel

private theorem partL703k17h17_50 : entry false policyL703k17h17 17 17 28549 3404 4 679058 56731 79645 = true := by
  decide +kernel

private theorem chainL703k17h17_51 : ChainAt false policyL703k17h17 17 17 3404 56731 79645 :=
  ChainAt.close (by decide +kernel : min 79645 (Maple.exteriorCost 3404) < 56731)

private theorem chainL703k17h17_48 : ChainAt false policyL703k17h17 17 17 43734 56731 79645 :=
  ChainAt.cons partL703k17h17_48 (ChainAt.cons partL703k17h17_49 (ChainAt.cons partL703k17h17_50 (chainL703k17h17_51)))

private theorem partL703k17h17_52 : entry false policyL703k17h17 17 17 48650 46656 4 885471 79645 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_53 : entry false policyL703k17h17 17 17 46656 42191 4 867202 79645 1000000 = true := by
  decide +kernel

private theorem partL703k17h17_54 : entry false policyL703k17h17 17 17 42191 31514 4 824818 79645 1000000 = true := by
  decide +kernel

private theorem chainL703k17h17_55 : ChainAt false policyL703k17h17 17 17 31514 79645 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 31514) < 79645)

private theorem chainL703k17h17_44 : ChainAt false policyL703k17h17 17 17 48650 56731 1000000 :=
  ChainAt.split (mid:=79645) (ChainAt.cons partL703k17h17_45 (ChainAt.cons partL703k17h17_46 (ChainAt.cons partL703k17h17_47 (chainL703k17h17_48)))) (ChainAt.cons partL703k17h17_52 (ChainAt.cons partL703k17h17_53 (ChainAt.cons partL703k17h17_54 (chainL703k17h17_55))))

private theorem chainL703k17h17_15 : ChainAt false policyL703k17h17 17 17 53512 0 1000000 :=
  ChainAt.split (mid:=56731) (ChainAt.cons partL703k17h17_16 (ChainAt.cons partL703k17h17_17 (ChainAt.cons partL703k17h17_18 (ChainAt.cons partL703k17h17_19 (ChainAt.cons partL703k17h17_20 (ChainAt.cons partL703k17h17_21 (chainL703k17h17_22))))))) (ChainAt.cons partL703k17h17_37 (ChainAt.cons partL703k17h17_38 (ChainAt.cons partL703k17h17_39 (ChainAt.cons partL703k17h17_40 (ChainAt.cons partL703k17h17_41 (ChainAt.cons partL703k17h17_42 (ChainAt.cons partL703k17h17_43 (chainL703k17h17_44))))))))

private theorem chainL703k17h17_13 : ChainAt false policyL703k17h17 17 17 54054 0 1000000 :=
  ChainAt.cons partL703k17h17_13 (ChainAt.cons partL703k17h17_14 (chainL703k17h17_15))

private theorem coverL703k17h17 : Covers false policyL703k17h17 17 17 :=
  ChainAt.cons partL703k17h17_0 (ChainAt.cons partL703k17h17_1 (ChainAt.cons partL703k17h17_2 (ChainAt.cons partL703k17h17_3 (ChainAt.cons partL703k17h17_4 (ChainAt.cons partL703k17h17_5 (ChainAt.cons partL703k17h17_6 (ChainAt.cons partL703k17h17_7 (ChainAt.cons partL703k17h17_8 (ChainAt.cons partL703k17h17_9 (ChainAt.cons partL703k17h17_10 (ChainAt.cons partL703k17h17_11 (ChainAt.cons partL703k17h17_12 (chainL703k17h17_13)))))))))))))

theorem rangeL703k17h17 : Section 703 714 17 17 :=
  section_of (p:=8787) (u:=99808) (P:=40888) coverL703k17h17 tollL703k17h17 gainL703k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
