module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW538k21h21 : Mid.Policy := ⟨538, 574, 37, 21, 12992, 101183, false⟩

private theorem gainW538k21h21 : WorstPoint.Gram.checkGain false 21 40062 538 37 = true := by
  decide +kernel

private theorem tollW538k21h21 : WorstPoint.crestToll policyW538k21h21 21 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW538k21h21_1 : entry false policyW538k21h21 21 21 254000 240157 5 1000 0 500000 = true := by
  decide +kernel

private theorem partW538k21h21_2 : entry false policyW538k21h21 21 21 240157 237196 5 1965234 0 500000 = true := by
  decide +kernel

private theorem partW538k21h21_3 : entry false policyW538k21h21 21 21 237196 235610 5 1953112 0 500000 = true := by
  decide +kernel

private theorem partW538k21h21_5 : entry false policyW538k21h21 21 21 235610 229188 5 1946589 0 250000 = true := by
  decide +kernel

private theorem partW538k21h21_6 : entry false policyW538k21h21 21 21 229188 223223 5 1919945 0 250000 = true := by
  decide +kernel

private theorem partW538k21h21_7 : entry false policyW538k21h21 21 21 223223 220814 5 1894861 0 250000 = true := by
  decide +kernel

private theorem partW538k21h21_9 : entry false policyW538k21h21 21 21 220814 211560 5 1884637 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_10 : entry false policyW538k21h21 21 21 211560 203619 5 176268021094 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_11 : entry false policyW538k21h21 21 21 203619 194553 5 201910011876 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_12 : entry false policyW538k21h21 21 21 194553 182751 5 231514000840 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_13 : entry false policyW538k21h21 21 21 182751 167614 5 270599985574 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_14 : entry false policyW538k21h21 21 21 167614 148469 5 321683964310 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_15 : entry false policyW538k21h21 21 21 148469 125583 5 387931934198 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_16 : entry false policyW538k21h21 21 21 125583 101014 5 469747892254 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_17 : entry false policyW538k21h21 21 21 101014 68750 5 561113837420 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_18 : entry false policyW538k21h21 21 21 68750 33509 5 1053810 0 125000 = true := by
  decide +kernel

private theorem partW538k21h21_19 : entry false policyW538k21h21 21 21 33509 0 3 737220 0 125000 = true := by
  decide +kernel

private theorem chainW538k21h21_13 : ChainAt false policyW538k21h21 21 21 182751 0 125000 :=
  ChainAt.cons partW538k21h21_13 (ChainAt.cons partW538k21h21_14 (ChainAt.cons partW538k21h21_15 (ChainAt.cons partW538k21h21_16 (ChainAt.cons partW538k21h21_17 (ChainAt.cons partW538k21h21_18 (ChainAt.endAt partW538k21h21_19))))))

private theorem partW538k21h21_20 : entry false policyW538k21h21 21 21 220814 208340 5 1866065 125000 250000 = true := by
  decide +kernel

private theorem partW538k21h21_21 : entry false policyW538k21h21 21 21 208340 197253 5 1802884 125000 250000 = true := by
  decide +kernel

private theorem partW538k21h21_22 : entry false policyW538k21h21 21 21 197253 182521 5 1744480 125000 250000 = true := by
  decide +kernel

private theorem partW538k21h21_23 : entry false policyW538k21h21 21 21 182521 164393 5 1663134 125000 250000 = true := by
  decide +kernel

private theorem partW538k21h21_24 : entry false policyW538k21h21 21 21 164393 144134 5 1556072 125000 250000 = true := by
  decide +kernel

private theorem partW538k21h21_25 : entry false policyW538k21h21 21 21 144134 117904 5 1424892 125000 250000 = true := by
  decide +kernel

private theorem partW538k21h21_26 : entry false policyW538k21h21 21 21 117904 88314 5 1229148 125000 250000 = true := by
  decide +kernel

private theorem partW538k21h21_27 : entry false policyW538k21h21 21 21 88314 50492 5 944584 125000 250000 = true := by
  decide +kernel

private theorem chainW538k21h21_28 : ChainAt false policyW538k21h21 21 21 50492 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 50492) < 125000)

private theorem chainW538k21h21_24 : ChainAt false policyW538k21h21 21 21 164393 125000 250000 :=
  ChainAt.cons partW538k21h21_24 (ChainAt.cons partW538k21h21_25 (ChainAt.cons partW538k21h21_26 (ChainAt.cons partW538k21h21_27 (chainW538k21h21_28))))

private theorem chainW538k21h21_8 : ChainAt false policyW538k21h21 21 21 220814 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW538k21h21_9 (ChainAt.cons partW538k21h21_10 (ChainAt.cons partW538k21h21_11 (ChainAt.cons partW538k21h21_12 (chainW538k21h21_13))))) (ChainAt.cons partW538k21h21_20 (ChainAt.cons partW538k21h21_21 (ChainAt.cons partW538k21h21_22 (ChainAt.cons partW538k21h21_23 (chainW538k21h21_24)))))

private theorem partW538k21h21_29 : entry false policyW538k21h21 21 21 235610 216759 5 1926184 250000 500000 = true := by
  decide +kernel

private theorem partW538k21h21_30 : entry false policyW538k21h21 21 21 216759 207085 5 1815780 250000 500000 = true := by
  decide +kernel

private theorem partW538k21h21_31 : entry false policyW538k21h21 21 21 207085 196340 5 1755344 250000 500000 = true := by
  decide +kernel

private theorem partW538k21h21_32 : entry false policyW538k21h21 21 21 196340 187181 5 1684594 250000 500000 = true := by
  decide +kernel

private theorem partW538k21h21_33 : entry false policyW538k21h21 21 21 187181 179011 5 1620750 250000 500000 = true := by
  decide +kernel

private theorem partW538k21h21_34 : entry false policyW538k21h21 21 21 179011 163872 5 1560546 250000 500000 = true := by
  decide +kernel

private theorem partW538k21h21_35 : entry false policyW538k21h21 21 21 163872 140103 5 1438784 250000 500000 = true := by
  decide +kernel

private theorem partW538k21h21_36 : entry false policyW538k21h21 21 21 140103 107173 5 1206178 250000 500000 = true := by
  decide +kernel

private theorem chainW538k21h21_37 : ChainAt false policyW538k21h21 21 21 107173 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 107173) < 250000)

private theorem chainW538k21h21_4 : ChainAt false policyW538k21h21 21 21 235610 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW538k21h21_5 (ChainAt.cons partW538k21h21_6 (ChainAt.cons partW538k21h21_7 (chainW538k21h21_8)))) (ChainAt.cons partW538k21h21_29 (ChainAt.cons partW538k21h21_30 (ChainAt.cons partW538k21h21_31 (ChainAt.cons partW538k21h21_32 (ChainAt.cons partW538k21h21_33 (ChainAt.cons partW538k21h21_34 (ChainAt.cons partW538k21h21_35 (ChainAt.cons partW538k21h21_36 (chainW538k21h21_37)))))))))

private theorem partW538k21h21_38 : entry false policyW538k21h21 21 21 254000 223904 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partW538k21h21_39 : entry false policyW538k21h21 21 21 223904 192339 5 1768194 500000 1000000 = true := by
  decide +kernel

private theorem partW538k21h21_40 : entry false policyW538k21h21 21 21 192339 145750 6 1283252 500000 1000000 = true := by
  decide +kernel

private theorem chainW538k21h21_41 : ChainAt false policyW538k21h21 21 21 145750 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 145750) < 500000)

private theorem chainW538k21h21_0 : ChainAt false policyW538k21h21 21 21 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW538k21h21_1 (ChainAt.cons partW538k21h21_2 (ChainAt.cons partW538k21h21_3 (chainW538k21h21_4)))) (ChainAt.cons partW538k21h21_38 (ChainAt.cons partW538k21h21_39 (ChainAt.cons partW538k21h21_40 (chainW538k21h21_41))))

private theorem coverW538k21h21 : Covers false policyW538k21h21 21 21 :=
  chainW538k21h21_0

theorem rangeW538k21h21 : Section false 538 574 21 21 :=
  section_of (N:=538) (M:=574) (k:=21) (H:=21) (p:=12992) (u:=101183) (P:=40062) coverW538k21h21 tollW538k21h21 gainW538k21h21
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
