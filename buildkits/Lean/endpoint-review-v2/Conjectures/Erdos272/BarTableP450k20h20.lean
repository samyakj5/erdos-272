module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 450 to 474, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP450k20h20 : Mid.Policy := ⟨450, 474, 36, 20, 14684, 102548, false⟩

private theorem gainP450k20h20 : WorstPoint.Gram.checkGain false 20 36576 450 25 = true := by
  decide +kernel

private theorem tollP450k20h20 : WorstPoint.crestToll policyP450k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP450k20h20_1 : entry false policyP450k20h20 20 20 254000 246458 5 1000 0 500000 = true := by
  decide +kernel

private theorem partP450k20h20_4 : entry false policyP450k20h20 20 20 246458 242532 5 1990783 0 125000 = true := by
  decide +kernel

private theorem partP450k20h20_6 : entry false policyP450k20h20 20 20 242532 235834 5 1974903 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_7 : entry false policyP450k20h20 20 20 235834 232585 5 1947511 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_8 : entry false policyP450k20h20 20 20 232585 230803 5 1934085 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_9 : entry false policyP450k20h20 20 20 230803 228303 5 88812015490 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_10 : entry false policyP450k20h20 20 20 228303 225380 5 96582012824 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_11 : entry false policyP450k20h20 20 20 225380 219182 5 105698009666 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_12 : entry false policyP450k20h20 20 20 219182 211982 5 125132002806 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_13 : entry false policyP450k20h20 20 20 211982 202826 5 147897994558 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_14 : entry false policyP450k20h20 20 20 202826 191239 5 177147983596 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_15 : entry false policyP450k20h20 20 20 191239 176792 5 214665968900 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_16 : entry false policyP450k20h20 20 20 176792 156705 5 262263949128 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_17 : entry false policyP450k20h20 20 20 156705 130737 5 330051918490 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_18 : entry false policyP450k20h20 20 20 130737 99707 5 420719872022 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_19 : entry false policyP450k20h20 20 20 99707 60758 5 534109802166 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_20 : entry false policyP450k20h20 20 20 60758 19765 5 685601676566 0 62500 = true := by
  decide +kernel

private theorem partP450k20h20_21 : entry false policyP450k20h20 20 20 19765 0 2 567354 0 62500 = true := by
  decide +kernel

private theorem chainP450k20h20_13 : ChainAt false policyP450k20h20 20 20 211982 0 62500 :=
  ChainAt.cons partP450k20h20_13 (ChainAt.cons partP450k20h20_14 (ChainAt.cons partP450k20h20_15 (ChainAt.cons partP450k20h20_16 (ChainAt.cons partP450k20h20_17 (ChainAt.cons partP450k20h20_18 (ChainAt.cons partP450k20h20_19 (ChainAt.cons partP450k20h20_20 (ChainAt.endAt partP450k20h20_21))))))))

private theorem partP450k20h20_22 : entry false policyP450k20h20 20 20 242532 234867 5 1972863 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_23 : entry false policyP450k20h20 20 20 234867 231924 5 1939283 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_24 : entry false policyP450k20h20 20 20 231924 228837 5 1926222 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_25 : entry false policyP450k20h20 20 20 228837 225498 5 1912420 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_26 : entry false policyP450k20h20 20 20 225498 217706 5 1897370 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_27 : entry false policyP450k20h20 20 20 217706 208120 5 1861740 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_28 : entry false policyP450k20h20 20 20 208120 196102 5 1816876 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_29 : entry false policyP450k20h20 20 20 196102 181357 5 1758884 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_30 : entry false policyP450k20h20 20 20 181357 161382 5 25471710250 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_31 : entry false policyP450k20h20 20 20 161382 136305 5 90915669272 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_32 : entry false policyP450k20h20 20 20 136305 104905 5 175681608180 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_33 : entry false policyP450k20h20 20 20 104905 68703 5 286393509144 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_34 : entry false policyP450k20h20 20 20 68703 30454 5 914140 62500 125000 = true := by
  decide +kernel

private theorem partP450k20h20_35 : entry false policyP450k20h20 20 20 30454 0 3 700288884038 62500 125000 = true := by
  decide +kernel

private theorem chainP450k20h20_29 : ChainAt false policyP450k20h20 20 20 196102 62500 125000 :=
  ChainAt.cons partP450k20h20_29 (ChainAt.cons partP450k20h20_30 (ChainAt.cons partP450k20h20_31 (ChainAt.cons partP450k20h20_32 (ChainAt.cons partP450k20h20_33 (ChainAt.cons partP450k20h20_34 (ChainAt.endAt partP450k20h20_35))))))

private theorem chainP450k20h20_5 : ChainAt false policyP450k20h20 20 20 242532 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP450k20h20_6 (ChainAt.cons partP450k20h20_7 (ChainAt.cons partP450k20h20_8 (ChainAt.cons partP450k20h20_9 (ChainAt.cons partP450k20h20_10 (ChainAt.cons partP450k20h20_11 (ChainAt.cons partP450k20h20_12 (chainP450k20h20_13)))))))) (ChainAt.cons partP450k20h20_22 (ChainAt.cons partP450k20h20_23 (ChainAt.cons partP450k20h20_24 (ChainAt.cons partP450k20h20_25 (ChainAt.cons partP450k20h20_26 (ChainAt.cons partP450k20h20_27 (ChainAt.cons partP450k20h20_28 (chainP450k20h20_29))))))))

private theorem partP450k20h20_36 : entry false policyP450k20h20 20 20 246458 237692 5 1988735 125000 250000 = true := by
  decide +kernel

private theorem partP450k20h20_37 : entry false policyP450k20h20 20 20 237692 236321 5 1947803 125000 250000 = true := by
  decide +kernel

private theorem partP450k20h20_39 : entry false policyP450k20h20 20 20 236321 230985 5 1941311 125000 187500 = true := by
  decide +kernel

private theorem partP450k20h20_40 : entry false policyP450k20h20 20 20 230985 226171 5 1915802 125000 187500 = true := by
  decide +kernel

private theorem partP450k20h20_41 : entry false policyP450k20h20 20 20 226171 215510 5 1892450 125000 187500 = true := by
  decide +kernel

private theorem partP450k20h20_42 : entry false policyP450k20h20 20 20 215510 203678 5 1839508 125000 187500 = true := by
  decide +kernel

private theorem partP450k20h20_43 : entry false policyP450k20h20 20 20 203678 189982 5 1778598 125000 187500 = true := by
  decide +kernel

private theorem partP450k20h20_44 : entry false policyP450k20h20 20 20 189982 170387 5 1704902 125000 187500 = true := by
  decide +kernel

private theorem partP450k20h20_45 : entry false policyP450k20h20 20 20 170387 146263 5 1592420 125000 187500 = true := by
  decide +kernel

private theorem partP450k20h20_46 : entry false policyP450k20h20 20 20 146263 115197 5 1439360 125000 187500 = true := by
  decide +kernel

private theorem partP450k20h20_47 : entry false policyP450k20h20 20 20 115197 80171 5 27587234244 125000 187500 = true := by
  decide +kernel

private theorem partP450k20h20_48 : entry false policyP450k20h20 20 20 80171 41002 5 842568 125000 187500 = true := by
  decide +kernel

private theorem chainP450k20h20_49 : ChainAt false policyP450k20h20 20 20 41002 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 41002) < 125000)

private theorem chainP450k20h20_45 : ChainAt false policyP450k20h20 20 20 170387 125000 187500 :=
  ChainAt.cons partP450k20h20_45 (ChainAt.cons partP450k20h20_46 (ChainAt.cons partP450k20h20_47 (ChainAt.cons partP450k20h20_48 (chainP450k20h20_49))))

private theorem partP450k20h20_50 : entry false policyP450k20h20 20 20 236321 228515 5 1936202 187500 250000 = true := by
  decide +kernel

private theorem partP450k20h20_51 : entry false policyP450k20h20 20 20 228515 215754 5 1895542 187500 250000 = true := by
  decide +kernel

private theorem partP450k20h20_52 : entry false policyP450k20h20 20 20 215754 202755 5 1826614 187500 250000 = true := by
  decide +kernel

private theorem partP450k20h20_53 : entry false policyP450k20h20 20 20 202755 188137 5 1752846 187500 250000 = true := by
  decide +kernel

private theorem partP450k20h20_54 : entry false policyP450k20h20 20 20 188137 167544 5 1664842 187500 250000 = true := by
  decide +kernel

private theorem partP450k20h20_55 : entry false policyP450k20h20 20 20 167544 142669 5 1529492 187500 250000 = true := by
  decide +kernel

private theorem partP450k20h20_56 : entry false policyP450k20h20 20 20 142669 111454 5 1340902 187500 250000 = true := by
  decide +kernel

private theorem partP450k20h20_57 : entry false policyP450k20h20 20 20 111454 76675 5 1031068 187500 250000 = true := by
  decide +kernel

private theorem chainP450k20h20_58 : ChainAt false policyP450k20h20 20 20 76675 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 76675) < 187500)

private theorem chainP450k20h20_56 : ChainAt false policyP450k20h20 20 20 142669 187500 250000 :=
  ChainAt.cons partP450k20h20_56 (ChainAt.cons partP450k20h20_57 (chainP450k20h20_58))

private theorem chainP450k20h20_38 : ChainAt false policyP450k20h20 20 20 236321 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP450k20h20_39 (ChainAt.cons partP450k20h20_40 (ChainAt.cons partP450k20h20_41 (ChainAt.cons partP450k20h20_42 (ChainAt.cons partP450k20h20_43 (ChainAt.cons partP450k20h20_44 (chainP450k20h20_45))))))) (ChainAt.cons partP450k20h20_50 (ChainAt.cons partP450k20h20_51 (ChainAt.cons partP450k20h20_52 (ChainAt.cons partP450k20h20_53 (ChainAt.cons partP450k20h20_54 (ChainAt.cons partP450k20h20_55 (chainP450k20h20_56)))))))

private theorem chainP450k20h20_3 : ChainAt false policyP450k20h20 20 20 246458 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP450k20h20_4 (chainP450k20h20_5)) (ChainAt.cons partP450k20h20_36 (ChainAt.cons partP450k20h20_37 (chainP450k20h20_38)))

private theorem partP450k20h20_59 : entry false policyP450k20h20 20 20 246458 224206 5 1985990 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_60 : entry false policyP450k20h20 20 20 224206 213918 5 1860470 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_61 : entry false policyP450k20h20 20 20 213918 209882 5 1798326 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_62 : entry false policyP450k20h20 20 20 209882 206495 5 1773114 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_63 : entry false policyP450k20h20 20 20 206495 203973 5 1751564 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_64 : entry false policyP450k20h20 20 20 203973 202237 5 1735272 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_65 : entry false policyP450k20h20 20 20 202237 196234 5 1723932 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_66 : entry false policyP450k20h20 20 20 196234 191482 5 1683876 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_67 : entry false policyP450k20h20 20 20 191482 187117 5 1651174 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_68 : entry false policyP450k20h20 20 20 187117 183120 5 1620292 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_69 : entry false policyP450k20h20 20 20 183120 174884 5 1591242 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_70 : entry false policyP450k20h20 20 20 174884 159495 5 1528790 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_71 : entry false policyP450k20h20 20 20 159495 137301 5 1400500 250000 500000 = true := by
  decide +kernel

private theorem partP450k20h20_72 : entry false policyP450k20h20 20 20 137301 105274 5 1173444 250000 500000 = true := by
  decide +kernel

private theorem chainP450k20h20_73 : ChainAt false policyP450k20h20 20 20 105274 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 105274) < 250000)

private theorem chainP450k20h20_69 : ChainAt false policyP450k20h20 20 20 183120 250000 500000 :=
  ChainAt.cons partP450k20h20_69 (ChainAt.cons partP450k20h20_70 (ChainAt.cons partP450k20h20_71 (ChainAt.cons partP450k20h20_72 (chainP450k20h20_73))))

private theorem chainP450k20h20_2 : ChainAt false policyP450k20h20 20 20 246458 0 500000 :=
  ChainAt.split (mid:=250000) (chainP450k20h20_3) (ChainAt.cons partP450k20h20_59 (ChainAt.cons partP450k20h20_60 (ChainAt.cons partP450k20h20_61 (ChainAt.cons partP450k20h20_62 (ChainAt.cons partP450k20h20_63 (ChainAt.cons partP450k20h20_64 (ChainAt.cons partP450k20h20_65 (ChainAt.cons partP450k20h20_66 (ChainAt.cons partP450k20h20_67 (ChainAt.cons partP450k20h20_68 (chainP450k20h20_69)))))))))))

private theorem partP450k20h20_74 : entry false policyP450k20h20 20 20 254000 228702 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partP450k20h20_75 : entry false policyP450k20h20 20 20 228702 203718 5 1816932 500000 1000000 = true := by
  decide +kernel

private theorem partP450k20h20_76 : entry false policyP450k20h20 20 20 203718 166900 5 1514400 500000 1000000 = true := by
  decide +kernel

private theorem chainP450k20h20_77 : ChainAt false policyP450k20h20 20 20 166900 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166900) < 500000)

private theorem chainP450k20h20_0 : ChainAt false policyP450k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP450k20h20_1 (chainP450k20h20_2)) (ChainAt.cons partP450k20h20_74 (ChainAt.cons partP450k20h20_75 (ChainAt.cons partP450k20h20_76 (chainP450k20h20_77))))

private theorem coverP450k20h20 : Covers false policyP450k20h20 20 20 :=
  chainP450k20h20_0

theorem rangeP450k20h20 : Section false 450 474 20 20 :=
  section_of (N:=450) (M:=474) (k:=20) (H:=20) (p:=14684) (u:=102548) (P:=36576) coverP450k20h20 tollP450k20h20 gainP450k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
