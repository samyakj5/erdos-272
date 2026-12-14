module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 475 to 499, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS475k14h14 : Mid.Policy := ⟨475, 499, 36, 14, 11793, 99893, false⟩

private theorem gainS475k14h14 : WorstPoint.Gram.checkGain true 14 32931 475 25 = true := by
  decide +kernel

private theorem tollS475k14h14 : WorstPoint.crestToll policyS475k14h14 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS475k14h14_1 : entry true policyS475k14h14 14 14 254000 234758 3 1999 0 500000 = true := by
  decide +kernel

private theorem partS475k14h14_2 : entry true policyS475k14h14 14 14 234758 227386 3 1943075 0 500000 = true := by
  decide +kernel

private theorem partS475k14h14_3 : entry true policyS475k14h14 14 14 227386 223808 3 1912403 0 500000 = true := by
  decide +kernel

private theorem partS475k14h14_4 : entry true policyS475k14h14 14 14 223808 221533 3 1897337 0 500000 = true := by
  decide +kernel

private theorem partS475k14h14_6 : entry true policyS475k14h14 14 14 221533 207303 3 1887693 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_7 : entry true policyS475k14h14 14 14 207303 193135 3 5251831473 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_8 : entry true policyS475k14h14 14 14 193135 185622 3 5049767935 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_9 : entry true policyS475k14h14 14 14 185622 181259 3 5051733407 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_10 : entry true policyS475k14h14 14 14 181259 173534 3 4851712833 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_11 : entry true policyS475k14h14 14 14 173534 168095 3 4851676149 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_12 : entry true policyS475k14h14 14 14 168095 163886 3 4851649827 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_13 : entry true policyS475k14h14 14 14 163886 161762 3 4649628963 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_14 : entry true policyS475k14h14 14 14 161762 160533 3 4649618435 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_15 : entry true policyS475k14h14 14 14 160533 159233 3 4649612313 0 250000 = true := by
  decide +kernel

private theorem partS475k14h14_17 : entry true policyS475k14h14 14 14 159233 146334 3 4451605613 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_18 : entry true policyS475k14h14 14 14 146334 136091 4 4451539597 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_19 : entry true policyS475k14h14 14 14 136091 127427 4 4451485073 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_20 : entry true policyS475k14h14 14 14 127427 120335 4 4451437329 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_21 : entry true policyS475k14h14 14 14 120335 107037 4 4451397025 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_22 : entry true policyS475k14h14 14 14 107037 93901 4 4651318313 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_23 : entry true policyS475k14h14 14 14 93901 84491 4 4673235405 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_24 : entry true policyS475k14h14 14 14 84491 77813 4 4673172367 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_25 : entry true policyS475k14h14 14 14 77813 73144 4 4673125473 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_26 : entry true policyS475k14h14 14 14 73144 70251 4 4673091479 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_27 : entry true policyS475k14h14 14 14 70251 68577 4 4673069871 0 125000 = true := by
  decide +kernel

private theorem partS475k14h14_29 : entry true policyS475k14h14 14 14 68577 60290 5 4473056963 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_30 : entry true policyS475k14h14 14 14 60290 53415 5 4492991655 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_31 : entry true policyS475k14h14 14 14 53415 48247 5 4494933963 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_32 : entry true policyS475k14h14 14 14 48247 44422 5 4494888103 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_33 : entry true policyS475k14h14 14 14 44422 41595 5 4494852557 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_34 : entry true policyS475k14h14 14 14 41595 39463 5 4494825291 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_35 : entry true policyS475k14h14 14 14 39463 38148 5 4494804107 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_36 : entry true policyS475k14h14 14 14 38148 35696 4 786262 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_37 : entry true policyS475k14h14 14 14 35696 30678 4 760736 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_38 : entry true policyS475k14h14 14 14 30678 20361 4 705606 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_39 : entry true policyS475k14h14 14 14 20361 0 3 575768 0 62500 = true := by
  decide +kernel

private theorem partS475k14h14_40 : entry true policyS475k14h14 14 14 68577 59036 5 4874917727 62500 125000 = true := by
  decide +kernel

private theorem partS475k14h14_41 : entry true policyS475k14h14 14 14 59036 50621 5 4894813277 62500 125000 = true := by
  decide +kernel

private theorem partS475k14h14_42 : entry true policyS475k14h14 14 14 50621 41445 5 4894705475 62500 125000 = true := by
  decide +kernel

private theorem partS475k14h14_43 : entry true policyS475k14h14 14 14 41445 30415 5 4694557479 62500 125000 = true := by
  decide +kernel

private theorem partS475k14h14_44 : entry true policyS475k14h14 14 14 30415 5620 4 686644864238 62500 125000 = true := by
  decide +kernel

private theorem chainS475k14h14_45 : ChainAt true policyS475k14h14 14 14 5620 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 5620) < 62500)

private theorem chainS475k14h14_28 : ChainAt true policyS475k14h14 14 14 68577 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS475k14h14_29 (ChainAt.cons partS475k14h14_30 (ChainAt.cons partS475k14h14_31 (ChainAt.cons partS475k14h14_32 (ChainAt.cons partS475k14h14_33 (ChainAt.cons partS475k14h14_34 (ChainAt.cons partS475k14h14_35 (ChainAt.cons partS475k14h14_36 (ChainAt.cons partS475k14h14_37 (ChainAt.cons partS475k14h14_38 (ChainAt.endAt partS475k14h14_39))))))))))) (ChainAt.cons partS475k14h14_40 (ChainAt.cons partS475k14h14_41 (ChainAt.cons partS475k14h14_42 (ChainAt.cons partS475k14h14_43 (ChainAt.cons partS475k14h14_44 (chainS475k14h14_45))))))

private theorem chainS475k14h14_27 : ChainAt true policyS475k14h14 14 14 70251 0 125000 :=
  ChainAt.cons partS475k14h14_27 (chainS475k14h14_28)

private theorem partS475k14h14_46 : entry true policyS475k14h14 14 14 159233 141458 3 4651528599 125000 250000 = true := by
  decide +kernel

private theorem partS475k14h14_47 : entry true policyS475k14h14 14 14 141458 126818 4 1406449 125000 250000 = true := by
  decide +kernel

private theorem partS475k14h14_48 : entry true policyS475k14h14 14 14 126818 106898 4 4851304643 125000 250000 = true := by
  decide +kernel

private theorem partS475k14h14_49 : entry true policyS475k14h14 14 14 106898 90427 4 5053139183 125000 250000 = true := by
  decide +kernel

private theorem partS475k14h14_50 : entry true policyS475k14h14 14 14 90427 74516 4 5074973751 125000 250000 = true := by
  decide +kernel

private theorem partS475k14h14_51 : entry true policyS475k14h14 14 14 74516 56412 5 4874764609 125000 250000 = true := by
  decide +kernel

private theorem chainS475k14h14_52 : ChainAt true policyS475k14h14 14 14 56412 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 56412) < 125000)

private theorem chainS475k14h14_16 : ChainAt true policyS475k14h14 14 14 159233 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS475k14h14_17 (ChainAt.cons partS475k14h14_18 (ChainAt.cons partS475k14h14_19 (ChainAt.cons partS475k14h14_20 (ChainAt.cons partS475k14h14_21 (ChainAt.cons partS475k14h14_22 (ChainAt.cons partS475k14h14_23 (ChainAt.cons partS475k14h14_24 (ChainAt.cons partS475k14h14_25 (ChainAt.cons partS475k14h14_26 (chainS475k14h14_27))))))))))) (ChainAt.cons partS475k14h14_46 (ChainAt.cons partS475k14h14_47 (ChainAt.cons partS475k14h14_48 (ChainAt.cons partS475k14h14_49 (ChainAt.cons partS475k14h14_50 (ChainAt.cons partS475k14h14_51 (chainS475k14h14_52)))))))

private theorem chainS475k14h14_13 : ChainAt true policyS475k14h14 14 14 163886 0 250000 :=
  ChainAt.cons partS475k14h14_13 (ChainAt.cons partS475k14h14_14 (ChainAt.cons partS475k14h14_15 (chainS475k14h14_16)))

private theorem partS475k14h14_53 : entry true policyS475k14h14 14 14 221533 196001 3 1844601 250000 500000 = true := by
  decide +kernel

private theorem partS475k14h14_54 : entry true policyS475k14h14 14 14 196001 178298 3 5251687543 250000 500000 = true := by
  decide +kernel

private theorem partS475k14h14_55 : entry true policyS475k14h14 14 14 178298 162880 4 1555129 250000 500000 = true := by
  decide +kernel

private theorem partS475k14h14_56 : entry true policyS475k14h14 14 14 162880 141664 4 1430247 250000 500000 = true := by
  decide +kernel

private theorem partS475k14h14_57 : entry true policyS475k14h14 14 14 141664 116991 4 1223767 250000 500000 = true := by
  decide +kernel

private theorem partS475k14h14_58 : entry true policyS475k14h14 14 14 116991 86122 4 854081 250000 500000 = true := by
  decide +kernel

private theorem chainS475k14h14_59 : ChainAt true policyS475k14h14 14 14 86122 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 86122) < 250000)

private theorem chainS475k14h14_5 : ChainAt true policyS475k14h14 14 14 221533 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS475k14h14_6 (ChainAt.cons partS475k14h14_7 (ChainAt.cons partS475k14h14_8 (ChainAt.cons partS475k14h14_9 (ChainAt.cons partS475k14h14_10 (ChainAt.cons partS475k14h14_11 (ChainAt.cons partS475k14h14_12 (chainS475k14h14_13)))))))) (ChainAt.cons partS475k14h14_53 (ChainAt.cons partS475k14h14_54 (ChainAt.cons partS475k14h14_55 (ChainAt.cons partS475k14h14_56 (ChainAt.cons partS475k14h14_57 (ChainAt.cons partS475k14h14_58 (chainS475k14h14_59)))))))

private theorem partS475k14h14_60 : entry true policyS475k14h14 14 14 254000 213463 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS475k14h14_61 : entry true policyS475k14h14 14 14 213463 166890 4 1649523 500000 1000000 = true := by
  decide +kernel

private theorem chainS475k14h14_62 : ChainAt true policyS475k14h14 14 14 166890 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166890) < 500000)

private theorem chainS475k14h14_0 : ChainAt true policyS475k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS475k14h14_1 (ChainAt.cons partS475k14h14_2 (ChainAt.cons partS475k14h14_3 (ChainAt.cons partS475k14h14_4 (chainS475k14h14_5))))) (ChainAt.cons partS475k14h14_60 (ChainAt.cons partS475k14h14_61 (chainS475k14h14_62)))

private theorem coverS475k14h14 : Covers true policyS475k14h14 14 14 :=
  chainS475k14h14_0

theorem rangeS475k14h14 : Section true 475 499 14 14 :=
  section_of (N:=475) (M:=499) (k:=14) (H:=14) (p:=11793) (u:=99893) (P:=32931) coverS475k14h14 tollS475k14h14 gainS475k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
