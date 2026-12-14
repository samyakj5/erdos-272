module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW450k21h21 : Mid.Policy := ⟨450, 499, 36, 21, 15816, 102213, false⟩

private theorem gainW450k21h21 : WorstPoint.Gram.checkGain false 21 37563 450 50 = true := by
  decide +kernel

private theorem tollW450k21h21 : WorstPoint.crestToll policyW450k21h21 21 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW450k21h21_1 : entry false policyW450k21h21 21 21 254000 241143 5 1000 0 500000 = true := by
  decide +kernel

private theorem partW450k21h21_2 : entry false policyW450k21h21 21 21 241143 238862 5 1969254 0 500000 = true := by
  decide +kernel

private theorem partW450k21h21_6 : entry false policyW450k21h21 21 21 238862 232004 5 46584006524 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_7 : entry false policyW450k21h21 21 21 232004 224443 5 67607999278 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_8 : entry false policyW450k21h21 21 21 224443 212250 5 90985991002 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_9 : entry false policyW450k21h21 21 21 212250 197267 5 129139976962 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_10 : entry false policyW450k21h21 21 21 197267 178511 5 176823958412 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_11 : entry false policyW450k21h21 21 21 178511 153929 5 237835932858 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_12 : entry false policyW450k21h21 21 21 153929 123653 5 320199894550 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_13 : entry false policyW450k21h21 21 21 123653 86628 5 425797837370 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_14 : entry false policyW450k21h21 21 21 86628 44185 5 562125744430 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_15 : entry false policyW450k21h21 21 21 44185 1412 4 845810 0 62500 = true := by
  decide +kernel

private theorem partW450k21h21_16 : entry false policyW450k21h21 21 21 1412 0 2 155308 0 62500 = true := by
  decide +kernel

private theorem chainW450k21h21_13 : ChainAt false policyW450k21h21 21 21 123653 0 62500 :=
  ChainAt.cons partW450k21h21_13 (ChainAt.cons partW450k21h21_14 (ChainAt.cons partW450k21h21_15 (ChainAt.endAt partW450k21h21_16)))

private theorem partW450k21h21_17 : entry false policyW450k21h21 21 21 238862 231574 5 1956860 62500 125000 = true := by
  decide +kernel

private theorem partW450k21h21_18 : entry false policyW450k21h21 21 21 231574 222798 5 1924662 62500 125000 = true := by
  decide +kernel

private theorem partW450k21h21_19 : entry false policyW450k21h21 21 21 222798 208364 5 1885106 62500 125000 = true := by
  decide +kernel

private theorem partW450k21h21_20 : entry false policyW450k21h21 21 21 208364 191082 5 1818032 62500 125000 = true := by
  decide +kernel

private theorem partW450k21h21_21 : entry false policyW450k21h21 21 21 191082 170945 5 1734038 62500 125000 = true := by
  decide +kernel

private theorem partW450k21h21_22 : entry false policyW450k21h21 21 21 170945 143518 5 40883671132 62500 125000 = true := by
  decide +kernel

private theorem partW450k21h21_23 : entry false policyW450k21h21 21 21 143518 111294 5 131789607862 62500 125000 = true := by
  decide +kernel

private theorem partW450k21h21_24 : entry false policyW450k21h21 21 21 111294 72563 5 243267511832 62500 125000 = true := by
  decide +kernel

private theorem partW450k21h21_25 : entry false policyW450k21h21 21 21 72563 32977 5 952578 62500 125000 = true := by
  decide +kernel

private theorem partW450k21h21_26 : entry false policyW450k21h21 21 21 32977 0 3 674169012152 62500 125000 = true := by
  decide +kernel

private theorem chainW450k21h21_24 : ChainAt false policyW450k21h21 21 21 111294 62500 125000 :=
  ChainAt.cons partW450k21h21_24 (ChainAt.cons partW450k21h21_25 (ChainAt.endAt partW450k21h21_26))

private theorem chainW450k21h21_5 : ChainAt false policyW450k21h21 21 21 238862 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partW450k21h21_6 (ChainAt.cons partW450k21h21_7 (ChainAt.cons partW450k21h21_8 (ChainAt.cons partW450k21h21_9 (ChainAt.cons partW450k21h21_10 (ChainAt.cons partW450k21h21_11 (ChainAt.cons partW450k21h21_12 (chainW450k21h21_13)))))))) (ChainAt.cons partW450k21h21_17 (ChainAt.cons partW450k21h21_18 (ChainAt.cons partW450k21h21_19 (ChainAt.cons partW450k21h21_20 (ChainAt.cons partW450k21h21_21 (ChainAt.cons partW450k21h21_22 (ChainAt.cons partW450k21h21_23 (chainW450k21h21_24))))))))

private theorem partW450k21h21_27 : entry false policyW450k21h21 21 21 238862 233465 5 1953322 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_28 : entry false policyW450k21h21 21 21 233465 227755 5 1927706 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_29 : entry false policyW450k21h21 21 21 227755 217376 5 1900170 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_30 : entry false policyW450k21h21 21 21 217376 206542 5 1848900 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_31 : entry false policyW450k21h21 21 21 206542 195341 5 1793562 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_32 : entry false policyW450k21h21 21 21 195341 183595 5 1734176 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_33 : entry false policyW450k21h21 21 21 183595 165230 5 1669222 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_34 : entry false policyW450k21h21 21 21 165230 144193 5 1561210 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_35 : entry false policyW450k21h21 21 21 144193 116572 5 1425294 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_36 : entry false policyW450k21h21 21 21 116572 85280 5 1218148 125000 250000 = true := by
  decide +kernel

private theorem partW450k21h21_37 : entry false policyW450k21h21 21 21 85280 45094 5 908438 125000 250000 = true := by
  decide +kernel

private theorem chainW450k21h21_38 : ChainAt false policyW450k21h21 21 21 45094 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 45094) < 125000)

private theorem chainW450k21h21_35 : ChainAt false policyW450k21h21 21 21 144193 125000 250000 :=
  ChainAt.cons partW450k21h21_35 (ChainAt.cons partW450k21h21_36 (ChainAt.cons partW450k21h21_37 (chainW450k21h21_38)))

private theorem chainW450k21h21_4 : ChainAt false policyW450k21h21 21 21 238862 0 250000 :=
  ChainAt.split (mid:=125000) (chainW450k21h21_5) (ChainAt.cons partW450k21h21_27 (ChainAt.cons partW450k21h21_28 (ChainAt.cons partW450k21h21_29 (ChainAt.cons partW450k21h21_30 (ChainAt.cons partW450k21h21_31 (ChainAt.cons partW450k21h21_32 (ChainAt.cons partW450k21h21_33 (ChainAt.cons partW450k21h21_34 (chainW450k21h21_35)))))))))

private theorem partW450k21h21_39 : entry false policyW450k21h21 21 21 238862 217966 5 1944374 250000 500000 = true := by
  decide +kernel

private theorem partW450k21h21_40 : entry false policyW450k21h21 21 21 217966 207307 5 1823126 250000 500000 = true := by
  decide +kernel

private theorem partW450k21h21_41 : entry false policyW450k21h21 21 21 207307 199657 5 1756764 250000 500000 = true := by
  decide +kernel

private theorem partW450k21h21_42 : entry false policyW450k21h21 21 21 199657 189156 5 1706880 250000 500000 = true := by
  decide +kernel

private theorem partW450k21h21_43 : entry false policyW450k21h21 21 21 189156 180086 5 1634822 250000 500000 = true := by
  decide +kernel

private theorem partW450k21h21_44 : entry false policyW450k21h21 21 21 180086 165358 5 1568662 250000 500000 = true := by
  decide +kernel

private theorem partW450k21h21_45 : entry false policyW450k21h21 21 21 165358 140113 5 1451430 250000 500000 = true := by
  decide +kernel

private theorem partW450k21h21_46 : entry false policyW450k21h21 21 21 140113 104649 5 1206292 250000 500000 = true := by
  decide +kernel

private theorem chainW450k21h21_47 : ChainAt false policyW450k21h21 21 21 104649 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 104649) < 250000)

private theorem chainW450k21h21_3 : ChainAt false policyW450k21h21 21 21 238862 0 500000 :=
  ChainAt.split (mid:=250000) (chainW450k21h21_4) (ChainAt.cons partW450k21h21_39 (ChainAt.cons partW450k21h21_40 (ChainAt.cons partW450k21h21_41 (ChainAt.cons partW450k21h21_42 (ChainAt.cons partW450k21h21_43 (ChainAt.cons partW450k21h21_44 (ChainAt.cons partW450k21h21_45 (ChainAt.cons partW450k21h21_46 (chainW450k21h21_47)))))))))

private theorem partW450k21h21_48 : entry false policyW450k21h21 21 21 254000 224470 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partW450k21h21_49 : entry false policyW450k21h21 21 21 224470 195574 5 1774104 500000 1000000 = true := by
  decide +kernel

private theorem partW450k21h21_50 : entry false policyW450k21h21 21 21 195574 148754 5 1364422 500000 1000000 = true := by
  decide +kernel

private theorem chainW450k21h21_51 : ChainAt false policyW450k21h21 21 21 148754 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 148754) < 500000)

private theorem chainW450k21h21_0 : ChainAt false policyW450k21h21 21 21 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW450k21h21_1 (ChainAt.cons partW450k21h21_2 (chainW450k21h21_3))) (ChainAt.cons partW450k21h21_48 (ChainAt.cons partW450k21h21_49 (ChainAt.cons partW450k21h21_50 (chainW450k21h21_51))))

private theorem coverW450k21h21 : Covers false policyW450k21h21 21 21 :=
  chainW450k21h21_0

theorem rangeW450k21h21 : Section false 450 499 21 21 :=
  section_of (N:=450) (M:=499) (k:=21) (H:=21) (p:=15816) (u:=102213) (P:=37563) coverW450k21h21 tollW450k21h21 gainW450k21h21
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
