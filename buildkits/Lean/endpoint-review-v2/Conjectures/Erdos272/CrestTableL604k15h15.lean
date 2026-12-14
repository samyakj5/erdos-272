module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 604 to 631, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL604k15h15 : Mid.Policy := ⟨604, 631, 8, 5, 9331, 98896, false⟩

private theorem gainL604k15h15 : WorstPoint.Gram.checkGain true 14 34000 604 28 = true := by
  decide +kernel

private theorem tollL604k15h15 : WorstPoint.crestToll policyL604k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL604k15h15_0 : entry false policyL604k15h15 15 15 254000 149494 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_1 : entry false policyL604k15h15 15 15 149494 124004 3 1550091 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_2 : entry false policyL604k15h15 15 15 124004 106485 3 1412081 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_3 : entry false policyL604k15h15 15 15 106485 93651 3 1308793 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_4 : entry false policyL604k15h15 15 15 93651 84822 4 1227611 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_5 : entry false policyL604k15h15 15 15 84822 77686 4 1168481 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_6 : entry false policyL604k15h15 15 15 77686 72027 4 1118401 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_7 : entry false policyL604k15h15 15 15 72027 67350 4 1077025 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_8 : entry false policyL604k15h15 15 15 67350 63707 4 1041587 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_9 : entry false policyL604k15h15 15 15 63707 60574 4 1013121 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_10 : entry false policyL604k15h15 15 15 60574 58105 4 987983 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_11 : entry false policyL604k15h15 15 15 58105 56098 4 967711 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_12 : entry false policyL604k15h15 15 15 56098 54475 4 950913 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_13 : entry false policyL604k15h15 15 15 54475 53230 4 937107 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_14 : entry false policyL604k15h15 15 15 53230 52127 4 926377 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_15 : entry false policyL604k15h15 15 15 52127 51250 4 916765 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_16 : entry false policyL604k15h15 15 15 51250 50563 4 909051 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_17 : entry false policyL604k15h15 15 15 50563 50028 4 902961 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_18 : entry false policyL604k15h15 15 15 50028 49615 4 898189 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_19 : entry false policyL604k15h15 15 15 49615 49285 4 894489 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_20 : entry false policyL604k15h15 15 15 49285 48910 4 891521 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_21 : entry false policyL604k15h15 15 15 48910 48595 4 888137 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_22 : entry false policyL604k15h15 15 15 48595 48350 4 885283 0 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_24 : entry false policyL604k15h15 15 15 48350 44864 4 883057 0 50946 = true := by
  decide +kernel

private theorem partL604k15h15_25 : entry false policyL604k15h15 15 15 44864 42351 4 850757 0 50946 = true := by
  decide +kernel

private theorem partL604k15h15_26 : entry false policyL604k15h15 15 15 42351 40641 4 826687 0 50946 = true := by
  decide +kernel

private theorem partL604k15h15_27 : entry false policyL604k15h15 15 15 40641 39380 4 809897 0 50946 = true := by
  decide +kernel

private theorem partL604k15h15_28 : entry false policyL604k15h15 15 15 39380 38481 4 797287 0 50946 = true := by
  decide +kernel

private theorem partL604k15h15_29 : entry false policyL604k15h15 15 15 38481 37871 4 788175 0 50946 = true := by
  decide +kernel

private theorem partL604k15h15_30 : entry false policyL604k15h15 15 15 37871 37434 4 781931 0 50946 = true := by
  decide +kernel

private theorem partL604k15h15_31 : entry false policyL604k15h15 15 15 37434 37137 4 777427 0 50946 = true := by
  decide +kernel

private theorem partL604k15h15_33 : entry false policyL604k15h15 15 15 37137 35241 4 774351 0 25473 = true := by
  decide +kernel

private theorem partL604k15h15_34 : entry false policyL604k15h15 15 15 35241 33806 4 754415 0 25473 = true := by
  decide +kernel

private theorem partL604k15h15_35 : entry false policyL604k15h15 15 15 33806 32782 4 738969 0 25473 = true := by
  decide +kernel

private theorem partL604k15h15_36 : entry false policyL604k15h15 15 15 32782 32090 4 727745 0 25473 = true := by
  decide +kernel

private theorem partL604k15h15_37 : entry false policyL604k15h15 15 15 32090 31564 4 720059 0 25473 = true := by
  decide +kernel

private theorem partL604k15h15_38 : entry false policyL604k15h15 15 15 31564 31150 4 714163 0 25473 = true := by
  decide +kernel

private theorem partL604k15h15_39 : entry false policyL604k15h15 15 15 31150 30870 4 709487 0 25473 = true := by
  decide +kernel

private theorem partL604k15h15_41 : entry false policyL604k15h15 15 15 30870 28071 4 972891679196 0 12736 = true := by
  decide +kernel

private theorem partL604k15h15_42 : entry false policyL604k15h15 15 15 28071 22162 4 986163659850 0 12736 = true := by
  decide +kernel

private theorem partL604k15h15_43 : entry false policyL604k15h15 15 15 22162 9487 4 1014533613520 0 12736 = true := by
  decide +kernel

private theorem partL604k15h15_44 : entry false policyL604k15h15 15 15 9487 0 2 393116 0 12736 = true := by
  decide +kernel

private theorem chainL604k15h15_41 : ChainAt false policyL604k15h15 15 15 30870 0 12736 :=
  ChainAt.cons partL604k15h15_41 (ChainAt.cons partL604k15h15_42 (ChainAt.cons partL604k15h15_43 (ChainAt.endAt partL604k15h15_44)))

private theorem partL604k15h15_45 : entry false policyL604k15h15 15 15 30870 27310 4 922409578034 12736 25473 = true := by
  decide +kernel

private theorem partL604k15h15_46 : entry false policyL604k15h15 15 15 27310 19710 4 939143547540 12736 25473 = true := by
  decide +kernel

private theorem partL604k15h15_47 : entry false policyL604k15h15 15 15 19710 2918 4 975431467144 12736 25473 = true := by
  decide +kernel

private theorem chainL604k15h15_48 : ChainAt false policyL604k15h15 15 15 2918 12736 25473 :=
  ChainAt.close (by decide +kernel : min 25473 (Maple.exteriorCost 2918) < 12736)

private theorem chainL604k15h15_45 : ChainAt false policyL604k15h15 15 15 30870 12736 25473 :=
  ChainAt.cons partL604k15h15_45 (ChainAt.cons partL604k15h15_46 (ChainAt.cons partL604k15h15_47 (chainL604k15h15_48)))

private theorem chainL604k15h15_40 : ChainAt false policyL604k15h15 15 15 30870 0 25473 :=
  ChainAt.split (mid:=12736) (chainL604k15h15_41) (chainL604k15h15_45)

private theorem partL604k15h15_49 : entry false policyL604k15h15 15 15 37137 34730 4 681357 25473 50946 = true := by
  decide +kernel

private theorem partL604k15h15_50 : entry false policyL604k15h15 15 15 34730 32761 4 649849 25473 50946 = true := by
  decide +kernel

private theorem partL604k15h15_51 : entry false policyL604k15h15 15 15 32761 31239 4 622777 25473 50946 = true := by
  decide +kernel

private theorem partL604k15h15_52 : entry false policyL604k15h15 15 15 31239 30045 4 600933 25473 50946 = true := by
  decide +kernel

private theorem partL604k15h15_53 : entry false policyL604k15h15 15 15 30045 28350 4 583164 25473 50946 = true := by
  decide +kernel

private theorem partL604k15h15_54 : entry false policyL604k15h15 15 15 28350 24030 4 556862 25473 50946 = true := by
  decide +kernel

private theorem partL604k15h15_55 : entry false policyL604k15h15 15 15 24030 12559 4 482582 25473 50946 = true := by
  decide +kernel

private theorem chainL604k15h15_56 : ChainAt false policyL604k15h15 15 15 12559 25473 50946 :=
  ChainAt.close (by decide +kernel : min 50946 (Maple.exteriorCost 12559) < 25473)

private theorem chainL604k15h15_32 : ChainAt false policyL604k15h15 15 15 37137 0 50946 :=
  ChainAt.split (mid:=25473) (ChainAt.cons partL604k15h15_33 (ChainAt.cons partL604k15h15_34 (ChainAt.cons partL604k15h15_35 (ChainAt.cons partL604k15h15_36 (ChainAt.cons partL604k15h15_37 (ChainAt.cons partL604k15h15_38 (ChainAt.cons partL604k15h15_39 (chainL604k15h15_40)))))))) (ChainAt.cons partL604k15h15_49 (ChainAt.cons partL604k15h15_50 (ChainAt.cons partL604k15h15_51 (ChainAt.cons partL604k15h15_52 (ChainAt.cons partL604k15h15_53 (ChainAt.cons partL604k15h15_54 (ChainAt.cons partL604k15h15_55 (chainL604k15h15_56))))))))

private theorem chainL604k15h15_27 : ChainAt false policyL604k15h15 15 15 40641 0 50946 :=
  ChainAt.cons partL604k15h15_27 (ChainAt.cons partL604k15h15_28 (ChainAt.cons partL604k15h15_29 (ChainAt.cons partL604k15h15_30 (ChainAt.cons partL604k15h15_31 (chainL604k15h15_32)))))

private theorem partL604k15h15_57 : entry false policyL604k15h15 15 15 48350 43757 4 718929 50946 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_58 : entry false policyL604k15h15 15 15 43757 39354 4 655791 50946 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_59 : entry false policyL604k15h15 15 15 39354 34925 4 587563 50946 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_60 : entry false policyL604k15h15 15 15 34925 30185 4 507417 50946 1000000 = true := by
  decide +kernel

private theorem partL604k15h15_61 : entry false policyL604k15h15 15 15 30185 20729 4 776225174498 50946 1000000 = true := by
  decide +kernel

private theorem chainL604k15h15_62 : ChainAt false policyL604k15h15 15 15 20729 50946 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20729) < 50946)

private theorem chainL604k15h15_60 : ChainAt false policyL604k15h15 15 15 34925 50946 1000000 :=
  ChainAt.cons partL604k15h15_60 (ChainAt.cons partL604k15h15_61 (chainL604k15h15_62))

private theorem chainL604k15h15_23 : ChainAt false policyL604k15h15 15 15 48350 0 1000000 :=
  ChainAt.split (mid:=50946) (ChainAt.cons partL604k15h15_24 (ChainAt.cons partL604k15h15_25 (ChainAt.cons partL604k15h15_26 (chainL604k15h15_27)))) (ChainAt.cons partL604k15h15_57 (ChainAt.cons partL604k15h15_58 (ChainAt.cons partL604k15h15_59 (chainL604k15h15_60))))

private theorem chainL604k15h15_13 : ChainAt false policyL604k15h15 15 15 54475 0 1000000 :=
  ChainAt.cons partL604k15h15_13 (ChainAt.cons partL604k15h15_14 (ChainAt.cons partL604k15h15_15 (ChainAt.cons partL604k15h15_16 (ChainAt.cons partL604k15h15_17 (ChainAt.cons partL604k15h15_18 (ChainAt.cons partL604k15h15_19 (ChainAt.cons partL604k15h15_20 (ChainAt.cons partL604k15h15_21 (ChainAt.cons partL604k15h15_22 (chainL604k15h15_23))))))))))

private theorem coverL604k15h15 : Covers false policyL604k15h15 15 15 :=
  ChainAt.cons partL604k15h15_0 (ChainAt.cons partL604k15h15_1 (ChainAt.cons partL604k15h15_2 (ChainAt.cons partL604k15h15_3 (ChainAt.cons partL604k15h15_4 (ChainAt.cons partL604k15h15_5 (ChainAt.cons partL604k15h15_6 (ChainAt.cons partL604k15h15_7 (ChainAt.cons partL604k15h15_8 (ChainAt.cons partL604k15h15_9 (ChainAt.cons partL604k15h15_10 (ChainAt.cons partL604k15h15_11 (ChainAt.cons partL604k15h15_12 (chainL604k15h15_13)))))))))))))

theorem rangeL604k15h15 : Section 604 631 15 15 :=
  section_of (p:=9331) (u:=98896) (P:=34000) coverL604k15h15 tollL604k15h15 gainL604k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
