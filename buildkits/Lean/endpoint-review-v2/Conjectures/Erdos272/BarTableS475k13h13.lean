module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 475 to 499, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS475k13h13 : Mid.Policy := ⟨475, 499, 36, 13, 11045, 98471, false⟩

private theorem gainS475k13h13 : WorstPoint.Gram.checkGain true 13 30093 475 25 = true := by
  decide +kernel

private theorem tollS475k13h13 : WorstPoint.crestToll policyS475k13h13 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS475k13h13_0 : entry true policyS475k13h13 13 13 254000 251296 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partS475k13h13_2 : entry true policyS475k13h13 13 13 251296 229471 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS475k13h13_3 : entry true policyS475k13h13 13 13 229471 222657 2 1921127 0 500000 = true := by
  decide +kernel

private theorem partS475k13h13_4 : entry true policyS475k13h13 13 13 222657 218725 3 1892463 0 500000 = true := by
  decide +kernel

private theorem partS475k13h13_5 : entry true policyS475k13h13 13 13 218725 217337 3 1875723 0 500000 = true := by
  decide +kernel

private theorem partS475k13h13_6 : entry true policyS475k13h13 13 13 217337 216024 3 1869779 0 500000 = true := by
  decide +kernel

private theorem partS475k13h13_8 : entry true policyS475k13h13 13 13 216024 199994 3 1864137 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_9 : entry true policyS475k13h13 13 13 199994 186311 3 5049798877 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_10 : entry true policyS475k13h13 13 13 186311 177685 3 5049736601 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_11 : entry true policyS475k13h13 13 13 177685 166142 3 4849695957 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_12 : entry true policyS475k13h13 13 13 166142 158355 3 4649640071 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_13 : entry true policyS475k13h13 13 13 158355 152680 3 4649601403 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_14 : entry true policyS475k13h13 13 13 152680 147824 3 4649572621 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_15 : entry true policyS475k13h13 13 13 147824 144067 3 4649547565 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_16 : entry true policyS475k13h13 13 13 144067 141809 3 4649527897 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_17 : entry true policyS475k13h13 13 13 141809 139811 3 4649515951 0 250000 = true := by
  decide +kernel

private theorem partS475k13h13_19 : entry true policyS475k13h13 13 13 139811 125072 3 4449505103 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_20 : entry true policyS475k13h13 13 13 125072 112918 3 4249423871 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_21 : entry true policyS475k13h13 13 13 112918 96451 3 4251353383 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_22 : entry true policyS475k13h13 13 13 96451 81719 4 4451251715 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_23 : entry true policyS475k13h13 13 13 81719 70476 4 4471152933 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_24 : entry true policyS475k13h13 13 13 70476 63043 4 4471071365 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_25 : entry true policyS475k13h13 13 13 63043 57885 4 4673014009 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_26 : entry true policyS475k13h13 13 13 57885 54531 4 4672972047 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_27 : entry true policyS475k13h13 13 13 54531 51299 4 4472943549 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_28 : entry true policyS475k13h13 13 13 51299 48197 4 4472915445 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_29 : entry true policyS475k13h13 13 13 48197 45386 4 4472887627 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_30 : entry true policyS475k13h13 13 13 45386 42753 4 4492861653 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_31 : entry true policyS475k13h13 13 13 42753 40265 4 4292836365 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_32 : entry true policyS475k13h13 13 13 40265 37881 4 4292811939 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_33 : entry true policyS475k13h13 13 13 37881 35937 4 4292787815 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_34 : entry true policyS475k13h13 13 13 35937 34436 4 4292767577 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_35 : entry true policyS475k13h13 13 13 34436 32711 4 4092751371 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_36 : entry true policyS475k13h13 13 13 32711 30972 4 4092732541 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_37 : entry true policyS475k13h13 13 13 30972 29568 4 4092713049 0 125000 = true := by
  decide +kernel

private theorem partS475k13h13_39 : entry true policyS475k13h13 13 13 29568 25155 4 3892696707 0 30498 = true := by
  decide +kernel

private theorem partS475k13h13_40 : entry true policyS475k13h13 13 13 25155 18250 4 639414 0 30498 = true := by
  decide +kernel

private theorem partS475k13h13_41 : entry true policyS475k13h13 13 13 18250 1735 4 545372 0 30498 = true := by
  decide +kernel

private theorem partS475k13h13_42 : entry true policyS475k13h13 13 13 1735 0 2 171614 0 30498 = true := by
  decide +kernel

private theorem chainS475k13h13_41 : ChainAt true policyS475k13h13 13 13 18250 0 30498 :=
  ChainAt.cons partS475k13h13_41 (ChainAt.endAt partS475k13h13_42)

private theorem partS475k13h13_43 : entry true policyS475k13h13 13 13 29568 22636 4 548516 30498 125000 = true := by
  decide +kernel

private theorem partS475k13h13_44 : entry true policyS475k13h13 13 13 22636 4189 4 415156 30498 125000 = true := by
  decide +kernel

private theorem chainS475k13h13_45 : ChainAt true policyS475k13h13 13 13 4189 30498 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 4189) < 30498)

private theorem chainS475k13h13_38 : ChainAt true policyS475k13h13 13 13 29568 0 125000 :=
  ChainAt.split (mid:=30498) (ChainAt.cons partS475k13h13_39 (ChainAt.cons partS475k13h13_40 (chainS475k13h13_41))) (ChainAt.cons partS475k13h13_43 (ChainAt.cons partS475k13h13_44 (chainS475k13h13_45)))

private theorem chainS475k13h13_27 : ChainAt true policyS475k13h13 13 13 54531 0 125000 :=
  ChainAt.cons partS475k13h13_27 (ChainAt.cons partS475k13h13_28 (ChainAt.cons partS475k13h13_29 (ChainAt.cons partS475k13h13_30 (ChainAt.cons partS475k13h13_31 (ChainAt.cons partS475k13h13_32 (ChainAt.cons partS475k13h13_33 (ChainAt.cons partS475k13h13_34 (ChainAt.cons partS475k13h13_35 (ChainAt.cons partS475k13h13_36 (ChainAt.cons partS475k13h13_37 (chainS475k13h13_38)))))))))))

private theorem partS475k13h13_46 : entry true policyS475k13h13 13 13 139811 122836 3 1394947 125000 250000 = true := by
  decide +kernel

private theorem partS475k13h13_47 : entry true policyS475k13h13 13 13 122836 100623 3 4651273495 125000 250000 = true := by
  decide +kernel

private theorem partS475k13h13_48 : entry true policyS475k13h13 13 13 100623 86468 4 1075043 125000 250000 = true := by
  decide +kernel

private theorem partS475k13h13_49 : entry true policyS475k13h13 13 13 86468 70544 4 922825 125000 250000 = true := by
  decide +kernel

private theorem partS475k13h13_50 : entry true policyS475k13h13 13 13 70544 53680 4 692271 125000 250000 = true := by
  decide +kernel

private theorem chainS475k13h13_51 : ChainAt true policyS475k13h13 13 13 53680 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 53680) < 125000)

private theorem chainS475k13h13_18 : ChainAt true policyS475k13h13 13 13 139811 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS475k13h13_19 (ChainAt.cons partS475k13h13_20 (ChainAt.cons partS475k13h13_21 (ChainAt.cons partS475k13h13_22 (ChainAt.cons partS475k13h13_23 (ChainAt.cons partS475k13h13_24 (ChainAt.cons partS475k13h13_25 (ChainAt.cons partS475k13h13_26 (chainS475k13h13_27))))))))) (ChainAt.cons partS475k13h13_46 (ChainAt.cons partS475k13h13_47 (ChainAt.cons partS475k13h13_48 (ChainAt.cons partS475k13h13_49 (ChainAt.cons partS475k13h13_50 (chainS475k13h13_51))))))

private theorem chainS475k13h13_13 : ChainAt true policyS475k13h13 13 13 158355 0 250000 :=
  ChainAt.cons partS475k13h13_13 (ChainAt.cons partS475k13h13_14 (ChainAt.cons partS475k13h13_15 (ChainAt.cons partS475k13h13_16 (ChainAt.cons partS475k13h13_17 (chainS475k13h13_18)))))

private theorem partS475k13h13_52 : entry true policyS475k13h13 13 13 216024 188888 3 1811289 250000 500000 = true := by
  decide +kernel

private theorem partS475k13h13_53 : entry true policyS475k13h13 13 13 188888 173334 3 5051637973 250000 500000 = true := by
  decide +kernel

private theorem partS475k13h13_54 : entry true policyS475k13h13 13 13 173334 150402 3 1516607 250000 500000 = true := by
  decide +kernel

private theorem partS475k13h13_55 : entry true policyS475k13h13 13 13 150402 124468 3 1315207 250000 500000 = true := by
  decide +kernel

private theorem partS475k13h13_56 : entry true policyS475k13h13 13 13 124468 92678 4 996417 250000 500000 = true := by
  decide +kernel

private theorem chainS475k13h13_57 : ChainAt true policyS475k13h13 13 13 92678 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 92678) < 250000)

private theorem chainS475k13h13_7 : ChainAt true policyS475k13h13 13 13 216024 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS475k13h13_8 (ChainAt.cons partS475k13h13_9 (ChainAt.cons partS475k13h13_10 (ChainAt.cons partS475k13h13_11 (ChainAt.cons partS475k13h13_12 (chainS475k13h13_13)))))) (ChainAt.cons partS475k13h13_52 (ChainAt.cons partS475k13h13_53 (ChainAt.cons partS475k13h13_54 (ChainAt.cons partS475k13h13_55 (ChainAt.cons partS475k13h13_56 (chainS475k13h13_57))))))

private theorem partS475k13h13_58 : entry true policyS475k13h13 13 13 251296 208862 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS475k13h13_59 : entry true policyS475k13h13 13 13 208862 159729 3 1589631 500000 1000000 = true := by
  decide +kernel

private theorem chainS475k13h13_60 : ChainAt true policyS475k13h13 13 13 159729 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 159729) < 500000)

private theorem chainS475k13h13_1 : ChainAt true policyS475k13h13 13 13 251296 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS475k13h13_2 (ChainAt.cons partS475k13h13_3 (ChainAt.cons partS475k13h13_4 (ChainAt.cons partS475k13h13_5 (ChainAt.cons partS475k13h13_6 (chainS475k13h13_7)))))) (ChainAt.cons partS475k13h13_58 (ChainAt.cons partS475k13h13_59 (chainS475k13h13_60)))

private theorem coverS475k13h13 : Covers true policyS475k13h13 13 13 :=
  ChainAt.cons partS475k13h13_0 (chainS475k13h13_1)

theorem rangeS475k13h13 : Section true 475 499 13 13 :=
  section_of (N:=475) (M:=499) (k:=13) (H:=13) (p:=11045) (u:=98471) (P:=30093) coverS475k13h13 tollS475k13h13 gainS475k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
