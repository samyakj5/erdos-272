module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 475 to 499, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS475k15h15 : Mid.Policy := ⟨475, 499, 36, 15, 12091, 101301, false⟩

private theorem gainS475k15h15 : WorstPoint.Gram.checkGain true 15 35741 475 25 = true := by
  decide +kernel

private theorem tollS475k15h15 : WorstPoint.crestToll policyS475k15h15 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS475k15h15_1 : entry true policyS475k15h15 15 15 254000 239509 3 1999 0 500000 = true := by
  decide +kernel

private theorem partS475k15h15_2 : entry true policyS475k15h15 15 15 239509 235257 4 1962589 0 500000 = true := by
  decide +kernel

private theorem partS475k15h15_3 : entry true policyS475k15h15 15 15 235257 232354 3 1945133 0 500000 = true := by
  decide +kernel

private theorem partS475k15h15_5 : entry true policyS475k15h15 15 15 232354 217915 4 1933127 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_6 : entry true policyS475k15h15 15 15 217915 202276 4 5451877707 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_7 : entry true policyS475k15h15 15 15 202276 194550 4 5251809257 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_8 : entry true policyS475k15h15 15 15 194550 188804 4 5251774565 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_9 : entry true policyS475k15h15 15 15 188804 185301 4 5051748115 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_10 : entry true policyS475k15h15 15 15 185301 183067 4 5051731917 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_11 : entry true policyS475k15h15 15 15 183067 177665 4 5051721505 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_12 : entry true policyS475k15h15 15 15 177665 173314 4 5051696065 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_13 : entry true policyS475k15h15 15 15 173314 170571 4 4851675091 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_14 : entry true policyS475k15h15 15 15 170571 168155 4 4851661861 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_15 : entry true policyS475k15h15 15 15 168155 166100 4 4851650121 0 250000 = true := by
  decide +kernel

private theorem partS475k15h15_17 : entry true policyS475k15h15 15 15 166100 153716 4 4651639867 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_18 : entry true policyS475k15h15 15 15 153716 143773 4 4651577917 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_19 : entry true policyS475k15h15 15 15 143773 135384 4 4651526349 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_20 : entry true policyS475k15h15 15 15 135384 129096 4 4651481435 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_21 : entry true policyS475k15h15 15 15 129096 124088 4 4651446849 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_22 : entry true policyS475k15h15 15 15 124088 115607 4 4651418697 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_23 : entry true policyS475k15h15 15 15 115607 106702 4 4651369693 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_24 : entry true policyS475k15h15 15 15 106702 99658 4 4673316285 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_25 : entry true policyS475k15h15 15 15 99658 95104 4 4673272421 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_26 : entry true policyS475k15h15 15 15 95104 91674 4 4673243231 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_27 : entry true policyS475k15h15 15 15 91674 89383 4 4673220783 0 125000 = true := by
  decide +kernel

private theorem partS475k15h15_29 : entry true policyS475k15h15 15 15 89383 81253 5 4473205353 0 62500 = true := by
  decide +kernel

private theorem partS475k15h15_30 : entry true policyS475k15h15 15 15 81253 74641 5 4673149871 0 62500 = true := by
  decide +kernel

private theorem partS475k15h15_31 : entry true policyS475k15h15 15 15 74641 69715 5 4693102515 0 62500 = true := by
  decide +kernel

private theorem partS475k15h15_32 : entry true policyS475k15h15 15 15 69715 65985 5 4693065837 0 62500 = true := by
  decide +kernel

private theorem partS475k15h15_33 : entry true policyS475k15h15 15 15 65985 63116 5 4495036997 0 62500 = true := by
  decide +kernel

private theorem partS475k15h15_34 : entry true policyS475k15h15 15 15 63116 60755 5 4495014411 0 62500 = true := by
  decide +kernel

private theorem partS475k15h15_35 : entry true policyS475k15h15 15 15 60755 59361 5 4494995437 0 62500 = true := by
  decide +kernel

private theorem partS475k15h15_37 : entry true policyS475k15h15 15 15 59361 52706 4 795471775036 0 31250 = true := by
  decide +kernel

private theorem partS475k15h15_38 : entry true policyS475k15h15 15 15 52706 43013 4 824143747454 0 31250 = true := by
  decide +kernel

private theorem partS475k15h15_39 : entry true policyS475k15h15 15 15 43013 28706 4 866721701304 0 31250 = true := by
  decide +kernel

private theorem partS475k15h15_40 : entry true policyS475k15h15 15 15 28706 4658 4 682714 0 31250 = true := by
  decide +kernel

private theorem partS475k15h15_41 : entry true policyS475k15h15 15 15 4658 0 2 278000 0 31250 = true := by
  decide +kernel

private theorem partS475k15h15_42 : entry true policyS475k15h15 15 15 59361 54075 5 4694911053 31250 62500 = true := by
  decide +kernel

private theorem partS475k15h15_43 : entry true policyS475k15h15 15 15 54075 47265 4 698259552592 31250 62500 = true := by
  decide +kernel

private theorem partS475k15h15_44 : entry true policyS475k15h15 15 15 47265 37335 4 727385509130 31250 62500 = true := by
  decide +kernel

private theorem partS475k15h15_45 : entry true policyS475k15h15 15 15 37335 20305 4 660178 31250 62500 = true := by
  decide +kernel

private theorem partS475k15h15_46 : entry true policyS475k15h15 15 15 20305 0 3 348190 31250 62500 = true := by
  decide +kernel

private theorem chainS475k15h15_36 : ChainAt true policyS475k15h15 15 15 59361 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS475k15h15_37 (ChainAt.cons partS475k15h15_38 (ChainAt.cons partS475k15h15_39 (ChainAt.cons partS475k15h15_40 (ChainAt.endAt partS475k15h15_41))))) (ChainAt.cons partS475k15h15_42 (ChainAt.cons partS475k15h15_43 (ChainAt.cons partS475k15h15_44 (ChainAt.cons partS475k15h15_45 (ChainAt.endAt partS475k15h15_46)))))

private theorem partS475k15h15_47 : entry true policyS475k15h15 15 15 89383 79058 5 4875107375 62500 125000 = true := by
  decide +kernel

private theorem partS475k15h15_48 : entry true policyS475k15h15 15 15 79058 70808 5 4875018365 62500 125000 = true := by
  decide +kernel

private theorem partS475k15h15_49 : entry true policyS475k15h15 15 15 70808 64405 5 4894940223 62500 125000 = true := by
  decide +kernel

private theorem partS475k15h15_50 : entry true policyS475k15h15 15 15 64405 60032 5 4894873885 62500 125000 = true := by
  decide +kernel

private theorem partS475k15h15_51 : entry true policyS475k15h15 15 15 60032 56691 5 4894824923 62500 125000 = true := by
  decide +kernel

private theorem partS475k15h15_52 : entry true policyS475k15h15 15 15 56691 54208 5 4894785035 62500 125000 = true := by
  decide +kernel

private theorem partS475k15h15_53 : entry true policyS475k15h15 15 15 54208 51696 4 748832 62500 125000 = true := by
  decide +kernel

private theorem partS475k15h15_54 : entry true policyS475k15h15 15 15 51696 46732 4 715458 62500 125000 = true := by
  decide +kernel

private theorem partS475k15h15_55 : entry true policyS475k15h15 15 15 46732 37168 4 643164 62500 125000 = true := by
  decide +kernel

private theorem partS475k15h15_56 : entry true policyS475k15h15 15 15 37168 17065 4 462136 62500 125000 = true := by
  decide +kernel

private theorem chainS475k15h15_57 : ChainAt true policyS475k15h15 15 15 17065 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 17065) < 62500)

private theorem chainS475k15h15_28 : ChainAt true policyS475k15h15 15 15 89383 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS475k15h15_29 (ChainAt.cons partS475k15h15_30 (ChainAt.cons partS475k15h15_31 (ChainAt.cons partS475k15h15_32 (ChainAt.cons partS475k15h15_33 (ChainAt.cons partS475k15h15_34 (ChainAt.cons partS475k15h15_35 (chainS475k15h15_36)))))))) (ChainAt.cons partS475k15h15_47 (ChainAt.cons partS475k15h15_48 (ChainAt.cons partS475k15h15_49 (ChainAt.cons partS475k15h15_50 (ChainAt.cons partS475k15h15_51 (ChainAt.cons partS475k15h15_52 (ChainAt.cons partS475k15h15_53 (ChainAt.cons partS475k15h15_54 (ChainAt.cons partS475k15h15_55 (ChainAt.cons partS475k15h15_56 (chainS475k15h15_57)))))))))))

private theorem chainS475k15h15_27 : ChainAt true policyS475k15h15 15 15 91674 0 125000 :=
  ChainAt.cons partS475k15h15_27 (chainS475k15h15_28)

private theorem partS475k15h15_58 : entry true policyS475k15h15 15 15 166100 148304 4 4851571377 125000 250000 = true := by
  decide +kernel

private theorem partS475k15h15_59 : entry true policyS475k15h15 15 15 148304 129087 4 4851457919 125000 250000 = true := by
  decide +kernel

private theorem partS475k15h15_60 : entry true policyS475k15h15 15 15 129087 112372 4 5053322077 125000 250000 = true := by
  decide +kernel

private theorem partS475k15h15_61 : entry true policyS475k15h15 15 15 112372 100423 4 5053187659 125000 250000 = true := by
  decide +kernel

private theorem partS475k15h15_62 : entry true policyS475k15h15 15 15 100423 90505 4 5075078165 125000 250000 = true := by
  decide +kernel

private theorem partS475k15h15_63 : entry true policyS475k15h15 15 15 90505 79377 5 5074974625 125000 250000 = true := by
  decide +kernel

private theorem partS475k15h15_64 : entry true policyS475k15h15 15 15 79377 66804 5 5074836731 125000 250000 = true := by
  decide +kernel

private theorem partS475k15h15_65 : entry true policyS475k15h15 15 15 66804 51737 5 5096622539 125000 250000 = true := by
  decide +kernel

private theorem chainS475k15h15_66 : ChainAt true policyS475k15h15 15 15 51737 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 51737) < 125000)

private theorem chainS475k15h15_16 : ChainAt true policyS475k15h15 15 15 166100 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS475k15h15_17 (ChainAt.cons partS475k15h15_18 (ChainAt.cons partS475k15h15_19 (ChainAt.cons partS475k15h15_20 (ChainAt.cons partS475k15h15_21 (ChainAt.cons partS475k15h15_22 (ChainAt.cons partS475k15h15_23 (ChainAt.cons partS475k15h15_24 (ChainAt.cons partS475k15h15_25 (ChainAt.cons partS475k15h15_26 (chainS475k15h15_27))))))))))) (ChainAt.cons partS475k15h15_58 (ChainAt.cons partS475k15h15_59 (ChainAt.cons partS475k15h15_60 (ChainAt.cons partS475k15h15_61 (ChainAt.cons partS475k15h15_62 (ChainAt.cons partS475k15h15_63 (ChainAt.cons partS475k15h15_64 (ChainAt.cons partS475k15h15_65 (chainS475k15h15_66)))))))))

private theorem chainS475k15h15_13 : ChainAt true policyS475k15h15 15 15 173314 0 250000 :=
  ChainAt.cons partS475k15h15_13 (ChainAt.cons partS475k15h15_14 (ChainAt.cons partS475k15h15_15 (chainS475k15h15_16)))

private theorem partS475k15h15_67 : entry true policyS475k15h15 15 15 232354 201643 4 1907737 250000 500000 = true := by
  decide +kernel

private theorem partS475k15h15_68 : entry true policyS475k15h15 15 15 201643 186359 4 1720027 250000 500000 = true := by
  decide +kernel

private theorem partS475k15h15_69 : entry true policyS475k15h15 15 15 186359 173180 4 5451620291 250000 500000 = true := by
  decide +kernel

private theorem partS475k15h15_70 : entry true policyS475k15h15 15 15 173180 154813 4 1515389 250000 500000 = true := by
  decide +kernel

private theorem partS475k15h15_71 : entry true policyS475k15h15 15 15 154813 133746 4 1357649 250000 500000 = true := by
  decide +kernel

private theorem partS475k15h15_72 : entry true policyS475k15h15 15 15 133746 111037 4 1129451 250000 500000 = true := by
  decide +kernel

private theorem partS475k15h15_73 : entry true policyS475k15h15 15 15 111037 78361 5 668073 250000 500000 = true := by
  decide +kernel

private theorem chainS475k15h15_74 : ChainAt true policyS475k15h15 15 15 78361 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 78361) < 250000)

private theorem chainS475k15h15_4 : ChainAt true policyS475k15h15 15 15 232354 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS475k15h15_5 (ChainAt.cons partS475k15h15_6 (ChainAt.cons partS475k15h15_7 (ChainAt.cons partS475k15h15_8 (ChainAt.cons partS475k15h15_9 (ChainAt.cons partS475k15h15_10 (ChainAt.cons partS475k15h15_11 (ChainAt.cons partS475k15h15_12 (chainS475k15h15_13))))))))) (ChainAt.cons partS475k15h15_67 (ChainAt.cons partS475k15h15_68 (ChainAt.cons partS475k15h15_69 (ChainAt.cons partS475k15h15_70 (ChainAt.cons partS475k15h15_71 (ChainAt.cons partS475k15h15_72 (ChainAt.cons partS475k15h15_73 (chainS475k15h15_74))))))))

private theorem partS475k15h15_75 : entry true policyS475k15h15 15 15 254000 216329 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS475k15h15_76 : entry true policyS475k15h15 15 15 216329 171360 4 1684167 500000 1000000 = true := by
  decide +kernel

private theorem chainS475k15h15_77 : ChainAt true policyS475k15h15 15 15 171360 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 171360) < 500000)

private theorem chainS475k15h15_0 : ChainAt true policyS475k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS475k15h15_1 (ChainAt.cons partS475k15h15_2 (ChainAt.cons partS475k15h15_3 (chainS475k15h15_4)))) (ChainAt.cons partS475k15h15_75 (ChainAt.cons partS475k15h15_76 (chainS475k15h15_77)))

private theorem coverS475k15h15 : Covers true policyS475k15h15 15 15 :=
  chainS475k15h15_0

theorem rangeS475k15h15 : Section true 475 499 15 15 :=
  section_of (N:=475) (M:=499) (k:=15) (H:=15) (p:=12091) (u:=101301) (P:=35741) coverS475k15h15 tollS475k15h15 gainS475k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
