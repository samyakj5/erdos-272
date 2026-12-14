module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 770 to 799, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW770k18h18 : Mid.Policy := ⟨770, 799, 8, 5, 8299, 96851, false⟩

private theorem gainW770k18h18 : WorstPoint.Gram.checkGain false 18 39881 770 30 = true := by
  decide +kernel

private theorem tollW770k18h18 : WorstPoint.hitToll policyW770k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW770k18h18_0 : entry false policyW770k18h18 18 18 254000 133347 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_1 : entry false policyW770k18h18 18 18 133347 110087 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_2 : entry false policyW770k18h18 18 18 110087 91428 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_3 : entry false policyW770k18h18 18 18 91428 81289 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_4 : entry false policyW770k18h18 18 18 81289 72831 4 1245815 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_5 : entry false policyW770k18h18 18 18 72831 67142 4 1101871 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_6 : entry false policyW770k18h18 18 18 67142 63088 4 1043083 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_7 : entry false policyW770k18h18 18 18 63088 60074 5 1007659 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_8 : entry false policyW770k18h18 18 18 60074 57878 5 983201 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_9 : entry false policyW770k18h18 18 18 57878 56026 5 965115 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_10 : entry false policyW770k18h18 18 18 56026 54662 5 949595 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_11 : entry false policyW770k18h18 18 18 54662 53639 5 937999 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_12 : entry false policyW770k18h18 18 18 53639 52778 5 929205 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_13 : entry false policyW770k18h18 18 18 52778 51992 5 921741 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_14 : entry false policyW770k18h18 18 18 51992 51316 5 914873 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_15 : entry false policyW770k18h18 18 18 51316 50760 5 908923 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_16 : entry false policyW770k18h18 18 18 50760 50315 5 904001 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_17 : entry false policyW770k18h18 18 18 50315 49945 5 900043 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_18 : entry false policyW770k18h18 18 18 49945 49638 5 896737 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_19 : entry false policyW770k18h18 18 18 49638 49309 5 893985 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_20 : entry false policyW770k18h18 18 18 49309 49022 5 891027 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_21 : entry false policyW770k18h18 18 18 49022 48787 5 888439 0 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_23 : entry false policyW770k18h18 18 18 48787 45649 5 886313 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_24 : entry false policyW770k18h18 18 18 45649 43191 5 857427 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_25 : entry false policyW770k18h18 18 18 43191 41446 5 834099 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_26 : entry false policyW770k18h18 18 18 41446 40008 5 817133 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_27 : entry false policyW770k18h18 18 18 40008 38932 5 802881 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_28 : entry false policyW770k18h18 18 18 38932 38062 5 792049 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_29 : entry false policyW770k18h18 18 18 38062 37413 5 783181 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_30 : entry false policyW770k18h18 18 18 37413 36783 5 776499 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_31 : entry false policyW770k18h18 18 18 36783 35680 4 769956 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_32 : entry false policyW770k18h18 18 18 35680 33423 4 758368 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_33 : entry false policyW770k18h18 18 18 33423 28701 4 734080 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_34 : entry false policyW770k18h18 18 18 28701 18444 4 680456 0 51433 = true := by
  decide +kernel

private theorem partW770k18h18_35 : entry false policyW770k18h18 18 18 18444 0 3 546036 0 51433 = true := by
  decide +kernel

private theorem chainW770k18h18_27 : ChainAt false policyW770k18h18 18 18 40008 0 51433 :=
  ChainAt.cons partW770k18h18_27 (ChainAt.cons partW770k18h18_28 (ChainAt.cons partW770k18h18_29 (ChainAt.cons partW770k18h18_30 (ChainAt.cons partW770k18h18_31 (ChainAt.cons partW770k18h18_32 (ChainAt.cons partW770k18h18_33 (ChainAt.cons partW770k18h18_34 (ChainAt.endAt partW770k18h18_35))))))))

private theorem partW770k18h18_36 : entry false policyW770k18h18 18 18 48787 46960 5 886313 51433 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_37 : entry false policyW770k18h18 18 18 46960 45249 5 869613 51433 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_38 : entry false policyW770k18h18 18 18 45249 43534 5 853675 51433 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_39 : entry false policyW770k18h18 18 18 43534 41916 5 837395 51433 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_40 : entry false policyW770k18h18 18 18 41916 40308 5 821737 51433 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_41 : entry false policyW770k18h18 18 18 40308 38704 5 805877 51433 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_42 : entry false policyW770k18h18 18 18 38704 36989 5 789735 51433 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_43 : entry false policyW770k18h18 18 18 36989 35066 5 772103 51433 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_44 : entry false policyW770k18h18 18 18 35066 31250 4 751838 51433 1000000 = true := by
  decide +kernel

private theorem partW770k18h18_45 : entry false policyW770k18h18 18 18 31250 22155 4 709908 51433 1000000 = true := by
  decide +kernel

private theorem chainW770k18h18_46 : ChainAt false policyW770k18h18 18 18 22155 51433 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 22155) < 51433)

private theorem chainW770k18h18_40 : ChainAt false policyW770k18h18 18 18 41916 51433 1000000 :=
  ChainAt.cons partW770k18h18_40 (ChainAt.cons partW770k18h18_41 (ChainAt.cons partW770k18h18_42 (ChainAt.cons partW770k18h18_43 (ChainAt.cons partW770k18h18_44 (ChainAt.cons partW770k18h18_45 (chainW770k18h18_46))))))

private theorem chainW770k18h18_22 : ChainAt false policyW770k18h18 18 18 48787 0 1000000 :=
  ChainAt.split (mid:=51433) (ChainAt.cons partW770k18h18_23 (ChainAt.cons partW770k18h18_24 (ChainAt.cons partW770k18h18_25 (ChainAt.cons partW770k18h18_26 (chainW770k18h18_27))))) (ChainAt.cons partW770k18h18_36 (ChainAt.cons partW770k18h18_37 (ChainAt.cons partW770k18h18_38 (ChainAt.cons partW770k18h18_39 (chainW770k18h18_40)))))

private theorem chainW770k18h18_13 : ChainAt false policyW770k18h18 18 18 52778 0 1000000 :=
  ChainAt.cons partW770k18h18_13 (ChainAt.cons partW770k18h18_14 (ChainAt.cons partW770k18h18_15 (ChainAt.cons partW770k18h18_16 (ChainAt.cons partW770k18h18_17 (ChainAt.cons partW770k18h18_18 (ChainAt.cons partW770k18h18_19 (ChainAt.cons partW770k18h18_20 (ChainAt.cons partW770k18h18_21 (chainW770k18h18_22)))))))))

private theorem coverW770k18h18 : Covers false policyW770k18h18 18 18 :=
  ChainAt.cons partW770k18h18_0 (ChainAt.cons partW770k18h18_1 (ChainAt.cons partW770k18h18_2 (ChainAt.cons partW770k18h18_3 (ChainAt.cons partW770k18h18_4 (ChainAt.cons partW770k18h18_5 (ChainAt.cons partW770k18h18_6 (ChainAt.cons partW770k18h18_7 (ChainAt.cons partW770k18h18_8 (ChainAt.cons partW770k18h18_9 (ChainAt.cons partW770k18h18_10 (ChainAt.cons partW770k18h18_11 (ChainAt.cons partW770k18h18_12 (chainW770k18h18_13)))))))))))))

theorem rangeW770k18h18 : Section false 770 799 18 18 :=
  section_of (p:=8299) (u:=96851) (P:=39881) coverW770k18h18 tollW770k18h18 gainW770k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
