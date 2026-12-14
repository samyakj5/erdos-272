module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 463 to 474, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL463k18h18 : Mid.Policy := ⟨463, 474, 36, 18, 12996, 107170, false⟩

private theorem gainL463k18h18 : WorstPoint.Gram.checkGain true 17 41589 463 12 = true := by
  decide +kernel

private theorem tollL463k18h18 : WorstPoint.crestToll policyL463k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL463k18h18_1 : entry false policyL463k18h18 18 18 254000 245462 5 6254006255 0 500000 = true := by
  decide +kernel

private theorem partL463k18h18_3 : entry false policyL463k18h18 18 18 245462 229731 5 5855992621 0 250000 = true := by
  decide +kernel

private theorem partL463k18h18_4 : entry false policyL463k18h18 18 18 229731 221915 4 5855928067 0 250000 = true := by
  decide +kernel

private theorem partL463k18h18_5 : entry false policyL463k18h18 18 18 221915 215021 5 5853895169 0 250000 = true := by
  decide +kernel

private theorem partL463k18h18_6 : entry false policyL463k18h18 18 18 215021 211316 5 5655865471 0 250000 = true := by
  decide +kernel

private theorem partL463k18h18_7 : entry false policyL463k18h18 18 18 211316 209828 5 5655849421 0 250000 = true := by
  decide +kernel

private theorem partL463k18h18_9 : entry false policyL463k18h18 18 18 209828 199837 5 5455842735 0 125000 = true := by
  decide +kernel

private theorem partL463k18h18_10 : entry false policyL463k18h18 18 18 199837 195255 5 5455798581 0 125000 = true := by
  decide +kernel

private theorem partL463k18h18_11 : entry false policyL463k18h18 18 18 195255 191222 5 5255777763 0 125000 = true := by
  decide +kernel

private theorem partL463k18h18_12 : entry false policyL463k18h18 18 18 191222 188840 5 5255759413 0 125000 = true := by
  decide +kernel

private theorem partL463k18h18_14 : entry false policyL463k18h18 18 18 188840 178942 5 5255748485 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_15 : entry false policyL463k18h18 18 18 178942 168619 5 5053702115 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_16 : entry false policyL463k18h18 18 18 168619 160522 5 5053652583 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_17 : entry false policyL463k18h18 18 18 160522 154108 5 5055612663 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_18 : entry false policyL463k18h18 18 18 154108 149913 5 5055580319 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_19 : entry false policyL463k18h18 18 18 149913 146801 5 5055558801 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_20 : entry false policyL463k18h18 18 18 146801 143562 5 393725931310 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_21 : entry false policyL463k18h18 18 18 143562 138840 5 405153925736 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_22 : entry false policyL463k18h18 18 18 138840 132394 5 421919917368 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_23 : entry false policyL463k18h18 18 18 132394 123999 5 445011905450 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_24 : entry false policyL463k18h18 18 18 123999 111654 5 475449888988 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_25 : entry false policyL463k18h18 18 18 111654 92814 5 520993862580 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_26 : entry false policyL463k18h18 18 18 92814 68607 5 592427816042 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_27 : entry false policyL463k18h18 18 18 68607 39610 5 687989740706 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_28 : entry false policyL463k18h18 18 18 39610 3647 4 801092 0 62500 = true := by
  decide +kernel

private theorem partL463k18h18_29 : entry false policyL463k18h18 18 18 3647 0 2 246562 0 62500 = true := by
  decide +kernel

private theorem chainL463k18h18_27 : ChainAt false policyL463k18h18 18 18 68607 0 62500 :=
  ChainAt.cons partL463k18h18_27 (ChainAt.cons partL463k18h18_28 (ChainAt.endAt partL463k18h18_29))

private theorem partL463k18h18_30 : entry false policyL463k18h18 18 18 188840 173410 5 5255728073 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_31 : entry false policyL463k18h18 18 18 173410 161743 5 5053648389 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_32 : entry false policyL463k18h18 18 18 161743 152549 5 5053585403 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_33 : entry false policyL463k18h18 18 18 152549 145862 5 5055533773 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_34 : entry false policyL463k18h18 18 18 145862 141047 5 5055494989 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_35 : entry false policyL463k18h18 18 18 141047 135503 5 188445649752 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_36 : entry false policyL463k18h18 18 18 135503 125495 5 207711635276 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_37 : entry false policyL463k18h18 18 18 125495 112303 5 242909607228 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_38 : entry false policyL463k18h18 18 18 112303 95496 5 290161565794 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_39 : entry false policyL463k18h18 18 18 95496 74358 5 351867503416 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_40 : entry false policyL463k18h18 18 18 74358 49873 5 969854 62500 125000 = true := by
  decide +kernel

private theorem partL463k18h18_41 : entry false policyL463k18h18 18 18 49873 15235 5 689994 62500 125000 = true := by
  decide +kernel

private theorem chainL463k18h18_42 : ChainAt false policyL463k18h18 18 18 15235 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 15235) < 62500)

private theorem chainL463k18h18_13 : ChainAt false policyL463k18h18 18 18 188840 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL463k18h18_14 (ChainAt.cons partL463k18h18_15 (ChainAt.cons partL463k18h18_16 (ChainAt.cons partL463k18h18_17 (ChainAt.cons partL463k18h18_18 (ChainAt.cons partL463k18h18_19 (ChainAt.cons partL463k18h18_20 (ChainAt.cons partL463k18h18_21 (ChainAt.cons partL463k18h18_22 (ChainAt.cons partL463k18h18_23 (ChainAt.cons partL463k18h18_24 (ChainAt.cons partL463k18h18_25 (ChainAt.cons partL463k18h18_26 (chainL463k18h18_27)))))))))))))) (ChainAt.cons partL463k18h18_30 (ChainAt.cons partL463k18h18_31 (ChainAt.cons partL463k18h18_32 (ChainAt.cons partL463k18h18_33 (ChainAt.cons partL463k18h18_34 (ChainAt.cons partL463k18h18_35 (ChainAt.cons partL463k18h18_36 (ChainAt.cons partL463k18h18_37 (ChainAt.cons partL463k18h18_38 (ChainAt.cons partL463k18h18_39 (ChainAt.cons partL463k18h18_40 (ChainAt.cons partL463k18h18_41 (chainL463k18h18_42)))))))))))))

private theorem partL463k18h18_43 : entry false policyL463k18h18 18 18 209828 196596 5 5455816009 125000 250000 = true := by
  decide +kernel

private theorem partL463k18h18_44 : entry false policyL463k18h18 18 18 196596 189768 5 5455746403 125000 250000 = true := by
  decide +kernel

private theorem partL463k18h18_45 : entry false policyL463k18h18 18 18 189768 180720 5 5455709175 125000 250000 = true := by
  decide +kernel

private theorem partL463k18h18_46 : entry false policyL463k18h18 18 18 180720 172262 5 5253658117 125000 250000 = true := by
  decide +kernel

private theorem partL463k18h18_47 : entry false policyL463k18h18 18 18 172262 166398 5 5255608845 125000 250000 = true := by
  decide +kernel

private theorem partL463k18h18_48 : entry false policyL463k18h18 18 18 166398 162368 5 5255573599 125000 250000 = true := by
  decide +kernel

private theorem partL463k18h18_49 : entry false policyL463k18h18 18 18 162368 158907 5 5255548817 125000 250000 = true := by
  decide +kernel

private theorem partL463k18h18_50 : entry false policyL463k18h18 18 18 158907 156312 5 5255527147 125000 250000 = true := by
  decide +kernel

private theorem partL463k18h18_51 : entry false policyL463k18h18 18 18 156312 154384 5 5255510653 125000 250000 = true := by
  decide +kernel

private theorem partL463k18h18_53 : entry false policyL463k18h18 18 18 154384 145793 5 5055498057 125000 187500 = true := by
  decide +kernel

private theorem partL463k18h18_54 : entry false policyL463k18h18 18 18 145793 135694 5 5055441237 125000 187500 = true := by
  decide +kernel

private theorem partL463k18h18_55 : entry false policyL463k18h18 18 18 135694 126664 5 1365678 125000 187500 = true := by
  decide +kernel

private theorem partL463k18h18_56 : entry false policyL463k18h18 18 18 126664 114981 5 17107315718 125000 187500 = true := by
  decide +kernel

private theorem partL463k18h18_57 : entry false policyL463k18h18 18 18 114981 100167 5 57817262656 125000 187500 = true := by
  decide +kernel

private theorem partL463k18h18_58 : entry false policyL463k18h18 18 18 100167 82401 5 110509181090 125000 187500 = true := by
  decide +kernel

private theorem partL463k18h18_59 : entry false policyL463k18h18 18 18 82401 58872 5 872184 125000 187500 = true := by
  decide +kernel

private theorem partL463k18h18_60 : entry false policyL463k18h18 18 18 58872 15714 5 264460586184 125000 187500 = true := by
  decide +kernel

private theorem chainL463k18h18_61 : ChainAt false policyL463k18h18 18 18 15714 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 15714) < 125000)

private theorem partL463k18h18_62 : entry false policyL463k18h18 18 18 154384 140298 5 5255439187 187500 250000 = true := by
  decide +kernel

private theorem partL463k18h18_63 : entry false policyL463k18h18 18 18 140298 129454 5 5275326229 187500 250000 = true := by
  decide +kernel

private theorem partL463k18h18_64 : entry false policyL463k18h18 18 18 129454 118985 5 1223736 187500 250000 = true := by
  decide +kernel

private theorem partL463k18h18_65 : entry false policyL463k18h18 18 18 118985 105590 5 1117826 187500 250000 = true := by
  decide +kernel

private theorem partL463k18h18_66 : entry false policyL463k18h18 18 18 105590 86903 5 954514 187500 250000 = true := by
  decide +kernel

private theorem partL463k18h18_67 : entry false policyL463k18h18 18 18 86903 52402 5 556276 187500 250000 = true := by
  decide +kernel

private theorem chainL463k18h18_68 : ChainAt false policyL463k18h18 18 18 52402 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 52402) < 187500)

private theorem chainL463k18h18_52 : ChainAt false policyL463k18h18 18 18 154384 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL463k18h18_53 (ChainAt.cons partL463k18h18_54 (ChainAt.cons partL463k18h18_55 (ChainAt.cons partL463k18h18_56 (ChainAt.cons partL463k18h18_57 (ChainAt.cons partL463k18h18_58 (ChainAt.cons partL463k18h18_59 (ChainAt.cons partL463k18h18_60 (chainL463k18h18_61))))))))) (ChainAt.cons partL463k18h18_62 (ChainAt.cons partL463k18h18_63 (ChainAt.cons partL463k18h18_64 (ChainAt.cons partL463k18h18_65 (ChainAt.cons partL463k18h18_66 (ChainAt.cons partL463k18h18_67 (chainL463k18h18_68)))))))

private theorem chainL463k18h18_47 : ChainAt false policyL463k18h18 18 18 172262 125000 250000 :=
  ChainAt.cons partL463k18h18_47 (ChainAt.cons partL463k18h18_48 (ChainAt.cons partL463k18h18_49 (ChainAt.cons partL463k18h18_50 (ChainAt.cons partL463k18h18_51 (chainL463k18h18_52)))))

private theorem chainL463k18h18_8 : ChainAt false policyL463k18h18 18 18 209828 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL463k18h18_9 (ChainAt.cons partL463k18h18_10 (ChainAt.cons partL463k18h18_11 (ChainAt.cons partL463k18h18_12 (chainL463k18h18_13))))) (ChainAt.cons partL463k18h18_43 (ChainAt.cons partL463k18h18_44 (ChainAt.cons partL463k18h18_45 (ChainAt.cons partL463k18h18_46 (chainL463k18h18_47)))))

private theorem partL463k18h18_69 : entry false policyL463k18h18 18 18 245462 220652 5 1980601 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_70 : entry false policyL463k18h18 18 18 220652 204407 5 5855845185 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_71 : entry false policyL463k18h18 18 18 204407 192784 5 5855743947 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_72 : entry false policyL463k18h18 18 18 192784 187119 5 5653665879 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_73 : entry false policyL463k18h18 18 18 187119 184351 5 5655625961 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_74 : entry false policyL463k18h18 18 18 184351 178131 5 5655605925 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_75 : entry false policyL463k18h18 18 18 178131 169149 5 5455559311 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_76 : entry false policyL463k18h18 18 18 169149 157809 5 5455488405 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_77 : entry false policyL463k18h18 18 18 157809 145992 5 5455390765 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_78 : entry false policyL463k18h18 18 18 145992 133989 5 5455275879 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_79 : entry false policyL463k18h18 18 18 133989 120897 5 5475138029 250000 500000 = true := by
  decide +kernel

private theorem partL463k18h18_80 : entry false policyL463k18h18 18 18 120897 100583 5 934364 250000 500000 = true := by
  decide +kernel

private theorem chainL463k18h18_81 : ChainAt false policyL463k18h18 18 18 100583 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 100583) < 250000)

private theorem chainL463k18h18_79 : ChainAt false policyL463k18h18 18 18 133989 250000 500000 :=
  ChainAt.cons partL463k18h18_79 (ChainAt.cons partL463k18h18_80 (chainL463k18h18_81))

private theorem chainL463k18h18_2 : ChainAt false policyL463k18h18 18 18 245462 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL463k18h18_3 (ChainAt.cons partL463k18h18_4 (ChainAt.cons partL463k18h18_5 (ChainAt.cons partL463k18h18_6 (ChainAt.cons partL463k18h18_7 (chainL463k18h18_8)))))) (ChainAt.cons partL463k18h18_69 (ChainAt.cons partL463k18h18_70 (ChainAt.cons partL463k18h18_71 (ChainAt.cons partL463k18h18_72 (ChainAt.cons partL463k18h18_73 (ChainAt.cons partL463k18h18_74 (ChainAt.cons partL463k18h18_75 (ChainAt.cons partL463k18h18_76 (ChainAt.cons partL463k18h18_77 (ChainAt.cons partL463k18h18_78 (chainL463k18h18_79)))))))))))

private theorem partL463k18h18_82 : entry false policyL463k18h18 18 18 254000 225921 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL463k18h18_83 : entry false policyL463k18h18 18 18 225921 195288 5 1789053 500000 1000000 = true := by
  decide +kernel

private theorem partL463k18h18_84 : entry false policyL463k18h18 18 18 195288 156830 5 1358001 500000 1000000 = true := by
  decide +kernel

private theorem chainL463k18h18_85 : ChainAt false policyL463k18h18 18 18 156830 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 156830) < 500000)

private theorem chainL463k18h18_0 : ChainAt false policyL463k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL463k18h18_1 (chainL463k18h18_2)) (ChainAt.cons partL463k18h18_82 (ChainAt.cons partL463k18h18_83 (ChainAt.cons partL463k18h18_84 (chainL463k18h18_85))))

private theorem coverL463k18h18 : Covers false policyL463k18h18 18 18 :=
  chainL463k18h18_0

theorem rangeL463k18h18 : Section 463 474 18 18 :=
  section_of (N:=463) (M:=474) (k:=18) (H:=18) (p:=12996) (u:=107170) (P:=41589) coverL463k18h18 tollL463k18h18 gainL463k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
