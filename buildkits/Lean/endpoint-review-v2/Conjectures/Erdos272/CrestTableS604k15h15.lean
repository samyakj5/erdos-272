module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 604 to 631, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS604k15h15 : Mid.Policy := ⟨604, 631, 8, 5, 9569, 98546, false⟩

private theorem gainS604k15h15 : WorstPoint.Gram.checkGain true 15 36867 604 28 = true := by
  decide +kernel

private theorem tollS604k15h15 : WorstPoint.crestToll policyS604k15h15 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS604k15h15_0 : entry true policyS604k15h15 15 15 254000 147783 3 999 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_1 : entry true policyS604k15h15 15 15 147783 122275 3 1541215 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_2 : entry true policyS604k15h15 15 15 122275 103854 4 1402225 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_3 : entry true policyS604k15h15 15 15 103854 88884 4 1292567 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_4 : entry true policyS604k15h15 15 15 88884 77997 4 1196049 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_5 : entry true policyS604k15h15 15 15 77997 69878 4 1120629 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_6 : entry true policyS604k15h15 15 15 69878 63956 4 1060889 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_7 : entry true policyS604k15h15 15 15 63956 59702 4 1015093 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_8 : entry true policyS604k15h15 15 15 59702 56588 4 980871 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_9 : entry true policyS604k15h15 15 15 56588 54321 4 955041 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_10 : entry true policyS604k15h15 15 15 54321 52731 4 935787 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_11 : entry true policyS604k15h15 15 15 52731 51520 4 922041 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_12 : entry true policyS604k15h15 15 15 51520 50561 4 911433 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_13 : entry true policyS604k15h15 15 15 50561 49868 4 902943 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_14 : entry true policyS604k15h15 15 15 49868 49385 4 896757 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_15 : entry true policyS604k15h15 15 15 49385 49008 4 892421 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_16 : entry true policyS604k15h15 15 15 49008 48728 4 889023 0 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_18 : entry true policyS604k15h15 15 15 48728 45442 4 886489 0 51367 = true := by
  decide +kernel

private theorem partS604k15h15_19 : entry true policyS604k15h15 15 15 45442 43354 4 856197 0 51367 = true := by
  decide +kernel

private theorem partS604k15h15_20 : entry true policyS604k15h15 15 15 43354 42090 4 836377 0 51367 = true := by
  decide +kernel

private theorem partS604k15h15_21 : entry true policyS604k15h15 15 15 42090 41250 4 824145 0 51367 = true := by
  decide +kernel

private theorem partS604k15h15_22 : entry true policyS604k15h15 15 15 41250 40721 4 815915 0 51367 = true := by
  decide +kernel

private theorem partS604k15h15_23 : entry true policyS604k15h15 15 15 40721 40366 4 810689 0 51367 = true := by
  decide +kernel

private theorem partS604k15h15_24 : entry true policyS604k15h15 15 15 40366 40116 4 807163 0 51367 = true := by
  decide +kernel

private theorem partS604k15h15_26 : entry true policyS604k15h15 15 15 40116 37934 4 925391730060 0 25683 = true := by
  decide +kernel

private theorem partS604k15h15_27 : entry true policyS604k15h15 15 15 37934 34068 4 935445718022 0 25683 = true := by
  decide +kernel

private theorem partS604k15h15_28 : entry true policyS604k15h15 15 15 34068 27064 4 953403695214 0 25683 = true := by
  decide +kernel

private theorem partS604k15h15_29 : entry true policyS604k15h15 15 15 27064 14296 4 986425647980 0 25683 = true := by
  decide +kernel

private theorem partS604k15h15_30 : entry true policyS604k15h15 15 15 14296 0 2 481774 0 25683 = true := by
  decide +kernel

private theorem chainS604k15h15_27 : ChainAt true policyS604k15h15 15 15 37934 0 25683 :=
  ChainAt.cons partS604k15h15_27 (ChainAt.cons partS604k15h15_28 (ChainAt.cons partS604k15h15_29 (ChainAt.endAt partS604k15h15_30)))

private theorem partS604k15h15_31 : entry true policyS604k15h15 15 15 40116 37876 4 824843542312 25683 51367 = true := by
  decide +kernel

private theorem partS604k15h15_32 : entry true policyS604k15h15 15 15 37876 33872 4 834977524826 25683 51367 = true := by
  decide +kernel

private theorem partS604k15h15_33 : entry true policyS604k15h15 15 15 33872 26487 4 853237490458 25683 51367 = true := by
  decide +kernel

private theorem partS604k15h15_34 : entry true policyS604k15h15 15 15 26487 9909 4 524948 25683 51367 = true := by
  decide +kernel

private theorem chainS604k15h15_35 : ChainAt true policyS604k15h15 15 15 9909 25683 51367 :=
  ChainAt.close (by decide +kernel : min 51367 (Maple.exteriorCost 9909) < 25683)

private theorem chainS604k15h15_32 : ChainAt true policyS604k15h15 15 15 37876 25683 51367 :=
  ChainAt.cons partS604k15h15_32 (ChainAt.cons partS604k15h15_33 (ChainAt.cons partS604k15h15_34 (chainS604k15h15_35)))

private theorem chainS604k15h15_25 : ChainAt true policyS604k15h15 15 15 40116 0 51367 :=
  ChainAt.split (mid:=25683) (ChainAt.cons partS604k15h15_26 (chainS604k15h15_27)) (ChainAt.cons partS604k15h15_31 (chainS604k15h15_32))

private theorem partS604k15h15_36 : entry true policyS604k15h15 15 15 48728 44599 4 722091 51367 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_37 : entry true policyS604k15h15 15 15 44599 41026 4 665891 51367 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_38 : entry true policyS604k15h15 15 15 41026 37190 5 612245 51367 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_39 : entry true policyS604k15h15 15 15 37190 30129 4 547446 51367 1000000 = true := by
  decide +kernel

private theorem partS604k15h15_40 : entry true policyS604k15h15 15 15 30129 12184 4 392046 51367 1000000 = true := by
  decide +kernel

private theorem chainS604k15h15_41 : ChainAt true policyS604k15h15 15 15 12184 51367 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 12184) < 51367)

private theorem chainS604k15h15_17 : ChainAt true policyS604k15h15 15 15 48728 0 1000000 :=
  ChainAt.split (mid:=51367) (ChainAt.cons partS604k15h15_18 (ChainAt.cons partS604k15h15_19 (ChainAt.cons partS604k15h15_20 (ChainAt.cons partS604k15h15_21 (ChainAt.cons partS604k15h15_22 (ChainAt.cons partS604k15h15_23 (ChainAt.cons partS604k15h15_24 (chainS604k15h15_25)))))))) (ChainAt.cons partS604k15h15_36 (ChainAt.cons partS604k15h15_37 (ChainAt.cons partS604k15h15_38 (ChainAt.cons partS604k15h15_39 (ChainAt.cons partS604k15h15_40 (chainS604k15h15_41))))))

private theorem chainS604k15h15_13 : ChainAt true policyS604k15h15 15 15 50561 0 1000000 :=
  ChainAt.cons partS604k15h15_13 (ChainAt.cons partS604k15h15_14 (ChainAt.cons partS604k15h15_15 (ChainAt.cons partS604k15h15_16 (chainS604k15h15_17))))

private theorem coverS604k15h15 : Covers true policyS604k15h15 15 15 :=
  ChainAt.cons partS604k15h15_0 (ChainAt.cons partS604k15h15_1 (ChainAt.cons partS604k15h15_2 (ChainAt.cons partS604k15h15_3 (ChainAt.cons partS604k15h15_4 (ChainAt.cons partS604k15h15_5 (ChainAt.cons partS604k15h15_6 (ChainAt.cons partS604k15h15_7 (ChainAt.cons partS604k15h15_8 (ChainAt.cons partS604k15h15_9 (ChainAt.cons partS604k15h15_10 (ChainAt.cons partS604k15h15_11 (ChainAt.cons partS604k15h15_12 (chainS604k15h15_13)))))))))))))

theorem rangeS604k15h15 : Section true 604 631 15 15 :=
  section_of (p:=9569) (u:=98546) (P:=36867) coverS604k15h15 tollS604k15h15 gainS604k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
