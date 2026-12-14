module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS538k19h19 : Mid.Policy := ⟨538, 574, 37, 19, 12463, 104284, false⟩

private theorem gainS538k19h19 : WorstPoint.Gram.checkGain true 19 47182 538 37 = true := by
  decide +kernel

private theorem tollS538k19h19 : WorstPoint.crestToll policyS538k19h19 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS538k19h19_1 : entry true policyS538k19h19 19 19 254000 230957 5 1999 0 500000 = true := by
  decide +kernel

private theorem partS538k19h19_2 : entry true policyS538k19h19 19 19 230957 224197 5 1927321 0 500000 = true := by
  decide +kernel

private theorem partS538k19h19_3 : entry true policyS538k19h19 19 19 224197 217920 5 1898979 0 500000 = true := by
  decide +kernel

private theorem partS538k19h19_4 : entry true policyS538k19h19 19 19 217920 215244 5 1872279 0 500000 = true := by
  decide +kernel

private theorem partS538k19h19_6 : entry true policyS538k19h19 19 19 215244 201345 5 1860777 0 250000 = true := by
  decide +kernel

private theorem partS538k19h19_7 : entry true policyS538k19h19 19 19 201345 195508 5 1799861 0 250000 = true := by
  decide +kernel

private theorem partS538k19h19_8 : entry true policyS538k19h19 19 19 195508 189780 5 1773653 0 250000 = true := by
  decide +kernel

private theorem partS538k19h19_9 : entry true policyS538k19h19 19 19 189780 187604 5 1747551 0 250000 = true := by
  decide +kernel

private theorem partS538k19h19_11 : entry true policyS538k19h19 19 19 187604 175575 5 1737533 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_12 : entry true policyS538k19h19 19 19 175575 165973 5 1681069 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_13 : entry true policyS538k19h19 19 19 165973 159370 5 1634593 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_14 : entry true policyS538k19h19 19 19 159370 152735 5 359129960976 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_15 : entry true policyS538k19h19 19 19 152735 143796 5 382249950502 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_16 : entry true policyS538k19h19 19 19 143796 133015 5 413769935586 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_17 : entry true policyS538k19h19 19 19 133015 120383 5 452383916232 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_18 : entry true policyS538k19h19 19 19 120383 101659 5 498503891354 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_19 : entry true policyS538k19h19 19 19 101659 77787 5 568727849088 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_20 : entry true policyS538k19h19 19 19 77787 50136 5 1120614 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_21 : entry true policyS538k19h19 19 19 50136 15417 5 900644 0 125000 = true := by
  decide +kernel

private theorem partS538k19h19_22 : entry true policyS538k19h19 19 19 15417 0 2 501662 0 125000 = true := by
  decide +kernel

private theorem chainS538k19h19_13 : ChainAt true policyS538k19h19 19 19 165973 0 125000 :=
  ChainAt.cons partS538k19h19_13 (ChainAt.cons partS538k19h19_14 (ChainAt.cons partS538k19h19_15 (ChainAt.cons partS538k19h19_16 (ChainAt.cons partS538k19h19_17 (ChainAt.cons partS538k19h19_18 (ChainAt.cons partS538k19h19_19 (ChainAt.cons partS538k19h19_20 (ChainAt.cons partS538k19h19_21 (ChainAt.endAt partS538k19h19_22)))))))))

private theorem partS538k19h19_23 : entry true policyS538k19h19 19 19 187604 170487 5 1691721 125000 250000 = true := by
  decide +kernel

private theorem partS538k19h19_24 : entry true policyS538k19h19 19 19 170487 157290 5 1593019 125000 250000 = true := by
  decide +kernel

private theorem partS538k19h19_25 : entry true policyS538k19h19 19 19 157290 148504 5 1511641 125000 250000 = true := by
  decide +kernel

private theorem partS538k19h19_26 : entry true policyS538k19h19 19 19 148504 135399 5 1454402 125000 250000 = true := by
  decide +kernel

private theorem partS538k19h19_27 : entry true policyS538k19h19 19 19 135399 119085 5 1363552 125000 250000 = true := by
  decide +kernel

private theorem partS538k19h19_28 : entry true policyS538k19h19 19 19 119085 99405 5 1238800 125000 250000 = true := by
  decide +kernel

private theorem partS538k19h19_29 : entry true policyS538k19h19 19 19 99405 72844 5 1063072 125000 250000 = true := by
  decide +kernel

private theorem partS538k19h19_30 : entry true policyS538k19h19 19 19 72844 35219 6 732498 125000 250000 = true := by
  decide +kernel

private theorem chainS538k19h19_31 : ChainAt true policyS538k19h19 19 19 35219 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 35219) < 125000)

private theorem chainS538k19h19_25 : ChainAt true policyS538k19h19 19 19 157290 125000 250000 :=
  ChainAt.cons partS538k19h19_25 (ChainAt.cons partS538k19h19_26 (ChainAt.cons partS538k19h19_27 (ChainAt.cons partS538k19h19_28 (ChainAt.cons partS538k19h19_29 (ChainAt.cons partS538k19h19_30 (chainS538k19h19_31))))))

private theorem chainS538k19h19_10 : ChainAt true policyS538k19h19 19 19 187604 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS538k19h19_11 (ChainAt.cons partS538k19h19_12 (chainS538k19h19_13))) (ChainAt.cons partS538k19h19_23 (ChainAt.cons partS538k19h19_24 (chainS538k19h19_25)))

private theorem partS538k19h19_32 : entry true policyS538k19h19 19 19 215244 193700 5 1806503 250000 500000 = true := by
  decide +kernel

private theorem partS538k19h19_33 : entry true policyS538k19h19 19 19 193700 179154 5 1666553 250000 500000 = true := by
  decide +kernel

private theorem partS538k19h19_34 : entry true policyS538k19h19 19 19 179154 163594 5 1561631 250000 500000 = true := by
  decide +kernel

private theorem partS538k19h19_35 : entry true policyS538k19h19 19 19 163594 144332 5 1436401 250000 500000 = true := by
  decide +kernel

private theorem partS538k19h19_36 : entry true policyS538k19h19 19 19 144332 125173 5 1252872 250000 500000 = true := by
  decide +kernel

private theorem partS538k19h19_37 : entry true policyS538k19h19 19 19 125173 95133 5 1007762 250000 500000 = true := by
  decide +kernel

private theorem chainS538k19h19_38 : ChainAt true policyS538k19h19 19 19 95133 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 95133) < 250000)

private theorem chainS538k19h19_5 : ChainAt true policyS538k19h19 19 19 215244 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS538k19h19_6 (ChainAt.cons partS538k19h19_7 (ChainAt.cons partS538k19h19_8 (ChainAt.cons partS538k19h19_9 (chainS538k19h19_10))))) (ChainAt.cons partS538k19h19_32 (ChainAt.cons partS538k19h19_33 (ChainAt.cons partS538k19h19_34 (ChainAt.cons partS538k19h19_35 (ChainAt.cons partS538k19h19_36 (ChainAt.cons partS538k19h19_37 (chainS538k19h19_38)))))))

private theorem partS538k19h19_39 : entry true policyS538k19h19 19 19 254000 212018 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS538k19h19_40 : entry true policyS538k19h19 19 19 212018 165344 5 1631331 500000 1000000 = true := by
  decide +kernel

private theorem chainS538k19h19_41 : ChainAt true policyS538k19h19 19 19 165344 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 165344) < 500000)

private theorem chainS538k19h19_0 : ChainAt true policyS538k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS538k19h19_1 (ChainAt.cons partS538k19h19_2 (ChainAt.cons partS538k19h19_3 (ChainAt.cons partS538k19h19_4 (chainS538k19h19_5))))) (ChainAt.cons partS538k19h19_39 (ChainAt.cons partS538k19h19_40 (chainS538k19h19_41)))

private theorem coverS538k19h19 : Covers true policyS538k19h19 19 19 :=
  chainS538k19h19_0

theorem rangeS538k19h19 : Section true 538 574 19 19 :=
  section_of (N:=538) (M:=574) (k:=19) (H:=19) (p:=12463) (u:=104284) (P:=47182) coverS538k19h19 tollS538k19h19 gainS538k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
