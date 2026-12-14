module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW538k13h13 : Mid.Policy := ⟨538, 574, 37, 13, 9581, 94816, false⟩

private theorem gainW538k13h13 : WorstPoint.Gram.checkGain false 13 25443 538 37 = true := by
  decide +kernel

private theorem tollW538k13h13 : WorstPoint.crestToll policyW538k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW538k13h13_0 : entry false policyW538k13h13 13 13 254000 240431 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_1 : entry false policyW538k13h13 13 13 240431 227646 2 1966353 0 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_2 : entry false policyW538k13h13 13 13 227646 217946 2 1913493 0 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_3 : entry false policyW538k13h13 13 13 217946 211025 2 1872389 0 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_4 : entry false policyW538k13h13 13 13 211025 206485 2 1842501 0 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_5 : entry false policyW538k13h13 13 13 206485 203871 2 1822627 0 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_6 : entry false policyW538k13h13 13 13 203871 201996 2 1811085 0 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_7 : entry false policyW538k13h13 13 13 201996 200414 2 1802761 0 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_9 : entry false policyW538k13h13 13 13 200414 186421 2 1795707 0 277321 = true := by
  decide +kernel

private theorem partW538k13h13_10 : entry false policyW538k13h13 13 13 186421 179813 2 1732061 0 277321 = true := by
  decide +kernel

private theorem partW538k13h13_11 : entry false policyW538k13h13 13 13 179813 172338 2 1701177 0 277321 = true := by
  decide +kernel

private theorem partW538k13h13_12 : entry false policyW538k13h13 13 13 172338 168500 2 1665547 0 277321 = true := by
  decide +kernel

private theorem partW538k13h13_13 : entry false policyW538k13h13 13 13 168500 166325 2 1646953 0 277321 = true := by
  decide +kernel

private theorem partW538k13h13_14 : entry false policyW538k13h13 13 13 166325 164856 2 1636321 0 277321 = true := by
  decide +kernel

private theorem partW538k13h13_16 : entry false policyW538k13h13 13 13 164856 153969 3 1629101 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_17 : entry false policyW538k13h13 13 13 153969 144504 3 1574557 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_18 : entry false policyW538k13h13 13 13 144504 137398 3 1525549 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_19 : entry false policyW538k13h13 13 13 137398 131791 3 1487691 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_20 : entry false policyW538k13h13 13 13 131791 126453 3 1457123 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_21 : entry false policyW538k13h13 13 13 126453 122215 3 1427411 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_22 : entry false policyW538k13h13 13 13 122215 111781 3 1403373 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_23 : entry false policyW538k13h13 13 13 111781 99605 3 1342349 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_24 : entry false policyW538k13h13 13 13 99605 89711 3 1267413 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_25 : entry false policyW538k13h13 13 13 89711 82446 3 1203073 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_26 : entry false policyW538k13h13 13 13 82446 77727 3 1153539 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_27 : entry false policyW538k13h13 13 13 77727 74690 3 1120185 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_28 : entry false policyW538k13h13 13 13 74690 72777 4 1098181 0 138660 = true := by
  decide +kernel

private theorem partW538k13h13_30 : entry false policyW538k13h13 13 13 72777 62326 4 1084091 0 69330 = true := by
  decide +kernel

private theorem partW538k13h13_31 : entry false policyW538k13h13 13 13 62326 54016 4 1003609 0 69330 = true := by
  decide +kernel

private theorem partW538k13h13_32 : entry false policyW538k13h13 13 13 54016 47237 4 934655 0 69330 = true := by
  decide +kernel

private theorem partW538k13h13_33 : entry false policyW538k13h13 13 13 47237 41948 4 874365 0 69330 = true := by
  decide +kernel

private theorem partW538k13h13_34 : entry false policyW538k13h13 13 13 41948 38085 4 824251 0 69330 = true := by
  decide +kernel

private theorem partW538k13h13_35 : entry false policyW538k13h13 13 13 38085 35370 4 785617 0 69330 = true := by
  decide +kernel

private theorem partW538k13h13_36 : entry false policyW538k13h13 13 13 35370 33519 4 757279 0 69330 = true := by
  decide +kernel

private theorem partW538k13h13_38 : entry false policyW538k13h13 13 13 33519 28303 4 737329 0 34665 = true := by
  decide +kernel

private theorem partW538k13h13_39 : entry false policyW538k13h13 13 13 28303 24647 4 677941 0 34665 = true := by
  decide +kernel

private theorem partW538k13h13_40 : entry false policyW538k13h13 13 13 24647 22286 4 632977 0 34665 = true := by
  decide +kernel

private theorem partW538k13h13_41 : entry false policyW538k13h13 13 13 22286 20613 4 602141 0 34665 = true := by
  decide +kernel

private theorem partW538k13h13_43 : entry false policyW538k13h13 13 13 20613 18294 4 579291 0 17332 = true := by
  decide +kernel

private theorem partW538k13h13_45 : entry false policyW538k13h13 13 13 18294 14652 4 1028479574500 0 8666 = true := by
  decide +kernel

private theorem partW538k13h13_46 : entry false policyW538k13h13 13 13 14652 5475 4 1046361535542 0 8666 = true := by
  decide +kernel

private theorem partW538k13h13_47 : entry false policyW538k13h13 13 13 5475 0 2 300974 0 8666 = true := by
  decide +kernel

private theorem partW538k13h13_48 : entry false policyW538k13h13 13 13 18294 12699 4 993707488984 8666 17332 = true := by
  decide +kernel

private theorem partW538k13h13_49 : entry false policyW538k13h13 13 13 12699 0 3 1069013457618 8666 17332 = true := by
  decide +kernel

private theorem chainW538k13h13_44 : ChainAt false policyW538k13h13 13 13 18294 0 17332 :=
  ChainAt.split (mid:=8666) (ChainAt.cons partW538k13h13_45 (ChainAt.cons partW538k13h13_46 (ChainAt.endAt partW538k13h13_47))) (ChainAt.cons partW538k13h13_48 (ChainAt.endAt partW538k13h13_49))

private theorem partW538k13h13_50 : entry false policyW538k13h13 13 13 20613 16573 4 478247 17332 34665 = true := by
  decide +kernel

private theorem partW538k13h13_51 : entry false policyW538k13h13 13 13 16573 7127 4 397036 17332 34665 = true := by
  decide +kernel

private theorem chainW538k13h13_52 : ChainAt false policyW538k13h13 13 13 7127 17332 34665 :=
  ChainAt.close (by decide +kernel : min 34665 (Maple.exteriorCost 7127) < 17332)

private theorem chainW538k13h13_42 : ChainAt false policyW538k13h13 13 13 20613 0 34665 :=
  ChainAt.split (mid:=17332) (ChainAt.cons partW538k13h13_43 (chainW538k13h13_44)) (ChainAt.cons partW538k13h13_50 (ChainAt.cons partW538k13h13_51 (chainW538k13h13_52)))

private theorem chainW538k13h13_41 : ChainAt false policyW538k13h13 13 13 22286 0 34665 :=
  ChainAt.cons partW538k13h13_41 (chainW538k13h13_42)

private theorem partW538k13h13_53 : entry false policyW538k13h13 13 13 33519 25741 4 587937 34665 69330 = true := by
  decide +kernel

private theorem partW538k13h13_54 : entry false policyW538k13h13 13 13 25741 17803 4 447619 34665 69330 = true := by
  decide +kernel

private theorem partW538k13h13_55 : entry false policyW538k13h13 13 13 17803 0 3 939019124410 34665 69330 = true := by
  decide +kernel

private theorem chainW538k13h13_37 : ChainAt false policyW538k13h13 13 13 33519 0 69330 :=
  ChainAt.split (mid:=34665) (ChainAt.cons partW538k13h13_38 (ChainAt.cons partW538k13h13_39 (ChainAt.cons partW538k13h13_40 (chainW538k13h13_41)))) (ChainAt.cons partW538k13h13_53 (ChainAt.cons partW538k13h13_54 (ChainAt.endAt partW538k13h13_55)))

private theorem partW538k13h13_56 : entry false policyW538k13h13 13 13 72777 59686 4 936769 69330 138660 = true := by
  decide +kernel

private theorem partW538k13h13_57 : entry false policyW538k13h13 13 13 59686 46896 4 791399 69330 138660 = true := by
  decide +kernel

private theorem partW538k13h13_58 : entry false policyW538k13h13 13 13 46896 32793 4 607259 69330 138660 = true := by
  decide +kernel

private theorem chainW538k13h13_59 : ChainAt false policyW538k13h13 13 13 32793 69330 138660 :=
  ChainAt.close (by decide +kernel : min 138660 (Maple.exteriorCost 32793) < 69330)

private theorem chainW538k13h13_29 : ChainAt false policyW538k13h13 13 13 72777 0 138660 :=
  ChainAt.split (mid:=69330) (ChainAt.cons partW538k13h13_30 (ChainAt.cons partW538k13h13_31 (ChainAt.cons partW538k13h13_32 (ChainAt.cons partW538k13h13_33 (ChainAt.cons partW538k13h13_34 (ChainAt.cons partW538k13h13_35 (ChainAt.cons partW538k13h13_36 (chainW538k13h13_37)))))))) (ChainAt.cons partW538k13h13_56 (ChainAt.cons partW538k13h13_57 (ChainAt.cons partW538k13h13_58 (chainW538k13h13_59))))

private theorem chainW538k13h13_27 : ChainAt false policyW538k13h13 13 13 77727 0 138660 :=
  ChainAt.cons partW538k13h13_27 (ChainAt.cons partW538k13h13_28 (chainW538k13h13_29))

private theorem partW538k13h13_60 : entry false policyW538k13h13 13 13 164856 147034 3 1549335 138660 277321 = true := by
  decide +kernel

private theorem partW538k13h13_61 : entry false policyW538k13h13 13 13 147034 124595 3 1431309 138660 277321 = true := by
  decide +kernel

private theorem partW538k13h13_62 : entry false policyW538k13h13 13 13 124595 103768 3 1262703 138660 277321 = true := by
  decide +kernel

private theorem partW538k13h13_63 : entry false policyW538k13h13 13 13 103768 84846 3 1074733 138660 277321 = true := by
  decide +kernel

private theorem partW538k13h13_64 : entry false policyW538k13h13 13 13 84846 63684 4 852553 138660 277321 = true := by
  decide +kernel

private theorem chainW538k13h13_65 : ChainAt false policyW538k13h13 13 13 63684 138660 277321 :=
  ChainAt.close (by decide +kernel : min 277321 (Maple.exteriorCost 63684) < 138660)

private theorem chainW538k13h13_15 : ChainAt false policyW538k13h13 13 13 164856 0 277321 :=
  ChainAt.split (mid:=138660) (ChainAt.cons partW538k13h13_16 (ChainAt.cons partW538k13h13_17 (ChainAt.cons partW538k13h13_18 (ChainAt.cons partW538k13h13_19 (ChainAt.cons partW538k13h13_20 (ChainAt.cons partW538k13h13_21 (ChainAt.cons partW538k13h13_22 (ChainAt.cons partW538k13h13_23 (ChainAt.cons partW538k13h13_24 (ChainAt.cons partW538k13h13_25 (ChainAt.cons partW538k13h13_26 (chainW538k13h13_27)))))))))))) (ChainAt.cons partW538k13h13_60 (ChainAt.cons partW538k13h13_61 (ChainAt.cons partW538k13h13_62 (ChainAt.cons partW538k13h13_63 (ChainAt.cons partW538k13h13_64 (chainW538k13h13_65))))))

private theorem chainW538k13h13_13 : ChainAt false policyW538k13h13 13 13 168500 0 277321 :=
  ChainAt.cons partW538k13h13_13 (ChainAt.cons partW538k13h13_14 (chainW538k13h13_15))

private theorem partW538k13h13_66 : entry false policyW538k13h13 13 13 200414 181595 3 1697925 277321 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_67 : entry false policyW538k13h13 13 13 181595 157073 3 1556931 277321 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_68 : entry false policyW538k13h13 13 13 157073 124485 3 1335677 277321 1000000 = true := by
  decide +kernel

private theorem partW538k13h13_69 : entry false policyW538k13h13 13 13 124485 84536 3 843933 277321 1000000 = true := by
  decide +kernel

private theorem chainW538k13h13_70 : ChainAt false policyW538k13h13 13 13 84536 277321 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 84536) < 277321)

private theorem chainW538k13h13_8 : ChainAt false policyW538k13h13 13 13 200414 0 1000000 :=
  ChainAt.split (mid:=277321) (ChainAt.cons partW538k13h13_9 (ChainAt.cons partW538k13h13_10 (ChainAt.cons partW538k13h13_11 (ChainAt.cons partW538k13h13_12 (chainW538k13h13_13))))) (ChainAt.cons partW538k13h13_66 (ChainAt.cons partW538k13h13_67 (ChainAt.cons partW538k13h13_68 (ChainAt.cons partW538k13h13_69 (chainW538k13h13_70)))))

private theorem coverW538k13h13 : Covers false policyW538k13h13 13 13 :=
  ChainAt.cons partW538k13h13_0 (ChainAt.cons partW538k13h13_1 (ChainAt.cons partW538k13h13_2 (ChainAt.cons partW538k13h13_3 (ChainAt.cons partW538k13h13_4 (ChainAt.cons partW538k13h13_5 (ChainAt.cons partW538k13h13_6 (ChainAt.cons partW538k13h13_7 (chainW538k13h13_8))))))))

theorem rangeW538k13h13 : Section false 538 574 13 13 :=
  section_of (N:=538) (M:=574) (k:=13) (H:=13) (p:=9581) (u:=94816) (P:=25443) coverW538k13h13 tollW538k13h13 gainW538k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
