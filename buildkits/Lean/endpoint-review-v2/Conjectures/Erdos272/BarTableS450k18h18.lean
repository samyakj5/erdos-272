module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 474, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k18h18 : Mid.Policy := ⟨450, 474, 36, 18, 14372, 106449, false⟩

private theorem gainS450k18h18 : WorstPoint.Gram.checkGain true 18 43973 450 25 = true := by
  decide +kernel

private theorem tollS450k18h18 : WorstPoint.crestToll policyS450k18h18 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k18h18_1 : entry true policyS450k18h18 18 18 254000 249998 5 6456006457 0 500000 = true := by
  decide +kernel

private theorem partS450k18h18_3 : entry true policyS450k18h18 18 18 249998 235730 5 6254006255 0 250000 = true := by
  decide +kernel

private theorem partS450k18h18_4 : entry true policyS450k18h18 18 18 235730 231180 5 6055953137 0 250000 = true := by
  decide +kernel

private theorem partS450k18h18_5 : entry true policyS450k18h18 18 18 231180 228545 5 6055934303 0 250000 = true := by
  decide +kernel

private theorem partS450k18h18_7 : entry true policyS450k18h18 18 18 228545 219001 5 5855923111 0 125000 = true := by
  decide +kernel

private theorem partS450k18h18_8 : entry true policyS450k18h18 18 18 219001 210675 5 5853882755 0 125000 = true := by
  decide +kernel

private theorem partS450k18h18_9 : entry true policyS450k18h18 18 18 210675 206105 5 5655846629 0 125000 = true := by
  decide +kernel

private theorem partS450k18h18_10 : entry true policyS450k18h18 18 18 206105 202810 5 5655826607 0 125000 = true := by
  decide +kernel

private theorem partS450k18h18_11 : entry true policyS450k18h18 18 18 202810 201573 5 5655812033 0 125000 = true := by
  decide +kernel

private theorem partS450k18h18_13 : entry true policyS450k18h18 18 18 201573 192377 5 5455806331 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_14 : entry true policyS450k18h18 18 18 192377 186379 5 5455764889 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_15 : entry true policyS450k18h18 18 18 186379 180173 5 5455737321 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_16 : entry true policyS450k18h18 18 18 180173 175820 5 256211959082 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_17 : entry true policyS450k18h18 18 18 175820 170210 5 270701952936 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_18 : entry true policyS450k18h18 18 18 170210 162583 5 289507944768 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_19 : entry true policyS450k18h18 18 18 162583 151853 5 315315933178 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_20 : entry true policyS450k18h18 18 18 151853 137366 5 352109915842 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_21 : entry true policyS450k18h18 18 18 137366 118579 5 402735890252 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_22 : entry true policyS450k18h18 18 18 118579 92898 5 470125852538 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_23 : entry true policyS450k18h18 18 18 92898 60382 5 565739789906 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_24 : entry true policyS450k18h18 18 18 60382 23988 5 693435681344 0 62500 = true := by
  decide +kernel

private theorem partS450k18h18_25 : entry true policyS450k18h18 18 18 23988 0 2 624524 0 62500 = true := by
  decide +kernel

private theorem chainS450k18h18_13 : ChainAt true policyS450k18h18 18 18 201573 0 62500 :=
  ChainAt.cons partS450k18h18_13 (ChainAt.cons partS450k18h18_14 (ChainAt.cons partS450k18h18_15 (ChainAt.cons partS450k18h18_16 (ChainAt.cons partS450k18h18_17 (ChainAt.cons partS450k18h18_18 (ChainAt.cons partS450k18h18_19 (ChainAt.cons partS450k18h18_20 (ChainAt.cons partS450k18h18_21 (ChainAt.cons partS450k18h18_22 (ChainAt.cons partS450k18h18_23 (ChainAt.cons partS450k18h18_24 (ChainAt.endAt partS450k18h18_25))))))))))))

private theorem partS450k18h18_26 : entry true policyS450k18h18 18 18 201573 189806 5 5455790991 62500 125000 = true := by
  decide +kernel

private theorem partS450k18h18_27 : entry true policyS450k18h18 18 18 189806 180153 5 5455733117 62500 125000 = true := by
  decide +kernel

private theorem partS450k18h18_28 : entry true policyS450k18h18 18 18 180153 172562 5 5455684027 62500 125000 = true := by
  decide +kernel

private theorem partS450k18h18_29 : entry true policyS450k18h18 18 18 172562 163608 5 59179698026 62500 125000 = true := by
  decide +kernel

private theorem partS450k18h18_30 : entry true policyS450k18h18 18 18 163608 151642 5 88705679306 62500 125000 = true := by
  decide +kernel

private theorem partS450k18h18_31 : entry true policyS450k18h18 18 18 151642 136631 5 128737652256 62500 125000 = true := by
  decide +kernel

private theorem partS450k18h18_32 : entry true policyS450k18h18 18 18 136631 115893 5 179933614434 62500 125000 = true := by
  decide +kernel

private theorem partS450k18h18_33 : entry true policyS450k18h18 18 18 115893 89711 5 252577553010 62500 125000 = true := by
  decide +kernel

private theorem partS450k18h18_34 : entry true policyS450k18h18 18 18 89711 59335 5 347793452986 62500 125000 = true := by
  decide +kernel

private theorem partS450k18h18_35 : entry true policyS450k18h18 18 18 59335 24327 5 811900 62500 125000 = true := by
  decide +kernel

private theorem chainS450k18h18_36 : ChainAt true policyS450k18h18 18 18 24327 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 24327) < 62500)

private theorem chainS450k18h18_26 : ChainAt true policyS450k18h18 18 18 201573 62500 125000 :=
  ChainAt.cons partS450k18h18_26 (ChainAt.cons partS450k18h18_27 (ChainAt.cons partS450k18h18_28 (ChainAt.cons partS450k18h18_29 (ChainAt.cons partS450k18h18_30 (ChainAt.cons partS450k18h18_31 (ChainAt.cons partS450k18h18_32 (ChainAt.cons partS450k18h18_33 (ChainAt.cons partS450k18h18_34 (ChainAt.cons partS450k18h18_35 (chainS450k18h18_36))))))))))

private theorem chainS450k18h18_12 : ChainAt true policyS450k18h18 18 18 201573 0 125000 :=
  ChainAt.split (mid:=62500) (chainS450k18h18_13) (chainS450k18h18_26)

private theorem partS450k18h18_37 : entry true policyS450k18h18 18 18 228545 213315 5 1904007 125000 250000 = true := by
  decide +kernel

private theorem partS450k18h18_38 : entry true policyS450k18h18 18 18 213315 203398 5 5655834041 125000 250000 = true := by
  decide +kernel

private theorem partS450k18h18_39 : entry true policyS450k18h18 18 18 203398 198062 5 5655782783 125000 250000 = true := by
  decide +kernel

private theorem partS450k18h18_40 : entry true policyS450k18h18 18 18 198062 195247 5 5655754473 125000 250000 = true := by
  decide +kernel

private theorem partS450k18h18_42 : entry true policyS450k18h18 18 18 195247 186203 5 5455739121 125000 187500 = true := by
  decide +kernel

private theorem partS450k18h18_43 : entry true policyS450k18h18 18 18 186203 175589 5 5455689353 125000 187500 = true := by
  decide +kernel

private theorem partS450k18h18_44 : entry true policyS450k18h18 18 18 175589 167019 5 1623184 125000 187500 = true := by
  decide +kernel

private theorem partS450k18h18_45 : entry true policyS450k18h18 18 18 167019 155854 5 1572120 125000 187500 = true := by
  decide +kernel

private theorem partS450k18h18_46 : entry true policyS450k18h18 18 18 155854 142047 5 1502464 125000 187500 = true := by
  decide +kernel

private theorem partS450k18h18_47 : entry true policyS450k18h18 18 18 142047 121806 5 1410532 125000 187500 = true := by
  decide +kernel

private theorem partS450k18h18_48 : entry true policyS450k18h18 18 18 121806 97499 5 10135270816 125000 187500 = true := by
  decide +kernel

private theorem partS450k18h18_49 : entry true policyS450k18h18 18 18 97499 69589 5 95401139378 125000 187500 = true := by
  decide +kernel

private theorem partS450k18h18_50 : entry true policyS450k18h18 18 18 69589 31035 5 197500871934 125000 187500 = true := by
  decide +kernel

private theorem chainS450k18h18_51 : ChainAt true policyS450k18h18 18 18 31035 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 31035) < 125000)

private theorem chainS450k18h18_43 : ChainAt true policyS450k18h18 18 18 186203 125000 187500 :=
  ChainAt.cons partS450k18h18_43 (ChainAt.cons partS450k18h18_44 (ChainAt.cons partS450k18h18_45 (ChainAt.cons partS450k18h18_46 (ChainAt.cons partS450k18h18_47 (ChainAt.cons partS450k18h18_48 (ChainAt.cons partS450k18h18_49 (ChainAt.cons partS450k18h18_50 (chainS450k18h18_51))))))))

private theorem partS450k18h18_52 : entry true policyS450k18h18 18 18 195247 180596 5 5655714029 187500 250000 = true := by
  decide +kernel

private theorem partS450k18h18_53 : entry true policyS450k18h18 18 18 180596 169795 5 5455622453 187500 250000 = true := by
  decide +kernel

private theorem partS450k18h18_54 : entry true policyS450k18h18 18 18 169795 158857 5 1545052 187500 250000 = true := by
  decide +kernel

private theorem partS450k18h18_55 : entry true policyS450k18h18 18 18 158857 143204 5 1467354 187500 250000 = true := by
  decide +kernel

private theorem partS450k18h18_56 : entry true policyS450k18h18 18 18 143204 123726 5 1345344 187500 250000 = true := by
  decide +kernel

private theorem partS450k18h18_57 : entry true policyS450k18h18 18 18 123726 100130 5 1167554 187500 250000 = true := by
  decide +kernel

private theorem partS450k18h18_58 : entry true policyS450k18h18 18 18 100130 68384 5 872652 187500 250000 = true := by
  decide +kernel

private theorem chainS450k18h18_59 : ChainAt true policyS450k18h18 18 18 68384 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 68384) < 187500)

private theorem chainS450k18h18_53 : ChainAt true policyS450k18h18 18 18 180596 187500 250000 :=
  ChainAt.cons partS450k18h18_53 (ChainAt.cons partS450k18h18_54 (ChainAt.cons partS450k18h18_55 (ChainAt.cons partS450k18h18_56 (ChainAt.cons partS450k18h18_57 (ChainAt.cons partS450k18h18_58 (chainS450k18h18_59))))))

private theorem chainS450k18h18_41 : ChainAt true policyS450k18h18 18 18 195247 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partS450k18h18_42 (chainS450k18h18_43)) (ChainAt.cons partS450k18h18_52 (chainS450k18h18_53))

private theorem chainS450k18h18_6 : ChainAt true policyS450k18h18 18 18 228545 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k18h18_7 (ChainAt.cons partS450k18h18_8 (ChainAt.cons partS450k18h18_9 (ChainAt.cons partS450k18h18_10 (ChainAt.cons partS450k18h18_11 (chainS450k18h18_12)))))) (ChainAt.cons partS450k18h18_37 (ChainAt.cons partS450k18h18_38 (ChainAt.cons partS450k18h18_39 (ChainAt.cons partS450k18h18_40 (chainS450k18h18_41)))))

private theorem partS450k18h18_60 : entry true policyS450k18h18 18 18 249998 226450 5 1999 250000 500000 = true := by
  decide +kernel

private theorem partS450k18h18_61 : entry true policyS450k18h18 18 18 226450 212291 5 6255879905 250000 500000 = true := by
  decide +kernel

private theorem partS450k18h18_62 : entry true policyS450k18h18 18 18 212291 207955 5 6055794277 250000 500000 = true := by
  decide +kernel

private theorem partS450k18h18_63 : entry true policyS450k18h18 18 18 207955 205728 5 5855766755 250000 500000 = true := by
  decide +kernel

private theorem partS450k18h18_65 : entry true policyS450k18h18 18 18 205728 196451 5 5655752287 250000 375000 = true := by
  decide +kernel

private theorem partS450k18h18_66 : entry true policyS450k18h18 18 18 196451 186664 5 5855691201 250000 375000 = true := by
  decide +kernel

private theorem partS450k18h18_67 : entry true policyS450k18h18 18 18 186664 179979 5 5655622691 250000 375000 = true := by
  decide +kernel

private theorem partS450k18h18_68 : entry true policyS450k18h18 18 18 179979 172963 5 5655573513 250000 375000 = true := by
  decide +kernel

private theorem partS450k18h18_69 : entry true policyS450k18h18 18 18 172963 163467 5 5655519323 250000 375000 = true := by
  decide +kernel

private theorem partS450k18h18_70 : entry true policyS450k18h18 18 18 163467 153046 5 1435308 250000 375000 = true := by
  decide +kernel

private theorem partS450k18h18_71 : entry true policyS450k18h18 18 18 153046 140915 5 1340906 250000 375000 = true := by
  decide +kernel

private theorem partS450k18h18_72 : entry true policyS450k18h18 18 18 140915 122412 5 1215382 250000 375000 = true := by
  decide +kernel

private theorem partS450k18h18_73 : entry true policyS450k18h18 18 18 122412 92034 5 961720 250000 375000 = true := by
  decide +kernel

private theorem chainS450k18h18_74 : ChainAt true policyS450k18h18 18 18 92034 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 92034) < 250000)

private theorem chainS450k18h18_70 : ChainAt true policyS450k18h18 18 18 163467 250000 375000 :=
  ChainAt.cons partS450k18h18_70 (ChainAt.cons partS450k18h18_71 (ChainAt.cons partS450k18h18_72 (ChainAt.cons partS450k18h18_73 (chainS450k18h18_74))))

private theorem partS450k18h18_75 : entry true policyS450k18h18 18 18 205728 189364 5 1679203 375000 500000 = true := by
  decide +kernel

private theorem partS450k18h18_76 : entry true policyS450k18h18 18 18 189364 174316 5 1524627 375000 500000 = true := by
  decide +kernel

private theorem partS450k18h18_77 : entry true policyS450k18h18 18 18 174316 155334 5 1347922 375000 500000 = true := by
  decide +kernel

private theorem partS450k18h18_78 : entry true policyS450k18h18 18 18 155334 120200 5 973734 375000 500000 = true := by
  decide +kernel

private theorem chainS450k18h18_79 : ChainAt true policyS450k18h18 18 18 120200 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 120200) < 375000)

private theorem chainS450k18h18_64 : ChainAt true policyS450k18h18 18 18 205728 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS450k18h18_65 (ChainAt.cons partS450k18h18_66 (ChainAt.cons partS450k18h18_67 (ChainAt.cons partS450k18h18_68 (ChainAt.cons partS450k18h18_69 (chainS450k18h18_70)))))) (ChainAt.cons partS450k18h18_75 (ChainAt.cons partS450k18h18_76 (ChainAt.cons partS450k18h18_77 (ChainAt.cons partS450k18h18_78 (chainS450k18h18_79)))))

private theorem chainS450k18h18_2 : ChainAt true policyS450k18h18 18 18 249998 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS450k18h18_3 (ChainAt.cons partS450k18h18_4 (ChainAt.cons partS450k18h18_5 (chainS450k18h18_6)))) (ChainAt.cons partS450k18h18_60 (ChainAt.cons partS450k18h18_61 (ChainAt.cons partS450k18h18_62 (ChainAt.cons partS450k18h18_63 (chainS450k18h18_64)))))

private theorem partS450k18h18_80 : entry true policyS450k18h18 18 18 254000 231246 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS450k18h18_81 : entry true policyS450k18h18 18 18 231246 204649 5 1841623 500000 1000000 = true := by
  decide +kernel

private theorem partS450k18h18_82 : entry true policyS450k18h18 18 18 204649 174391 5 1528819 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k18h18_83 : ChainAt true policyS450k18h18 18 18 174391 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 174391) < 500000)

private theorem chainS450k18h18_0 : ChainAt true policyS450k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k18h18_1 (chainS450k18h18_2)) (ChainAt.cons partS450k18h18_80 (ChainAt.cons partS450k18h18_81 (ChainAt.cons partS450k18h18_82 (chainS450k18h18_83))))

private theorem coverS450k18h18 : Covers true policyS450k18h18 18 18 :=
  chainS450k18h18_0

theorem rangeS450k18h18 : Section true 450 474 18 18 :=
  section_of (N:=450) (M:=474) (k:=18) (H:=18) (p:=14372) (u:=106449) (P:=43973) coverS450k18h18 tollS450k18h18 gainS450k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
