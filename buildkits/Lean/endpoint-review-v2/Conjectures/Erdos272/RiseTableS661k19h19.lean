module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 661 to 689, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS661k19h19 : Mid.Policy := ⟨661, 689, 8, 5, 10359, 101657, false⟩

private theorem gainS661k19h19 : WorstPoint.Gram.checkGain true 19 48351 661 29 = true := by
  decide +kernel

private theorem tollS661k19h19 : WorstPoint.hitToll policyS661k19h19 20 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partS661k19h19_0 : entry true policyS661k19h19 19 19 254000 154160 5 999 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_1 : entry true policyS661k19h19 19 19 154160 136862 5 1573731 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_2 : entry true policyS661k19h19 19 19 136862 128119 5 1482997 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_3 : entry true policyS661k19h19 19 19 128119 123333 5 1434951 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_4 : entry true policyS661k19h19 19 19 123333 115749 5 1407953 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_5 : entry true policyS661k19h19 19 19 115749 109397 5 1364079 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_6 : entry true policyS661k19h19 19 19 109397 104715 5 1326211 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_7 : entry true policyS661k19h19 19 19 104715 101601 5 1297589 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_8 : entry true policyS661k19h19 19 19 101601 99471 5 1278199 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_9 : entry true policyS661k19h19 19 19 99471 98172 5 1264763 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_10 : entry true policyS661k19h19 19 19 98172 97333 5 1256499 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_11 : entry true policyS661k19h19 19 19 97333 96863 5 1251131 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_12 : entry true policyS661k19h19 19 19 96863 96304 5 1248115 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_13 : entry true policyS661k19h19 19 19 96304 95953 5 1244517 0 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_15 : entry true policyS661k19h19 19 19 95953 90341 5 1242253 0 107512 = true := by
  decide +kernel

private theorem partS661k19h19_16 : entry true policyS661k19h19 19 19 90341 85776 5 1205472 0 107512 = true := by
  decide +kernel

private theorem partS661k19h19_17 : entry true policyS661k19h19 19 19 85776 79707 5 1174702 0 107512 = true := by
  decide +kernel

private theorem partS661k19h19_18 : entry true policyS661k19h19 19 19 79707 71774 5 1132498 0 107512 = true := by
  decide +kernel

private theorem partS661k19h19_19 : entry true policyS661k19h19 19 19 71774 61138 5 1074828 0 107512 = true := by
  decide +kernel

private theorem partS661k19h19_20 : entry true policyS661k19h19 19 19 61138 46930 5 992244 0 107512 = true := by
  decide +kernel

private theorem partS661k19h19_21 : entry true policyS661k19h19 19 19 46930 26499 5 869734 0 107512 = true := by
  decide +kernel

private theorem partS661k19h19_22 : entry true policyS661k19h19 19 19 26499 0 3 654342 0 107512 = true := by
  decide +kernel

private theorem partS661k19h19_23 : entry true policyS661k19h19 19 19 95953 91087 5 1067571 107512 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_24 : entry true policyS661k19h19 19 19 91087 87548 5 1020431 107512 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_25 : entry true policyS661k19h19 19 19 87548 82971 5 984324 107512 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_26 : entry true policyS661k19h19 19 19 82971 76076 5 934936 107512 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_27 : entry true policyS661k19h19 19 19 76076 65384 5 853328 107512 1000000 = true := by
  decide +kernel

private theorem partS661k19h19_28 : entry true policyS661k19h19 19 19 65384 47719 5 700182 107512 1000000 = true := by
  decide +kernel

private theorem chainS661k19h19_29 : ChainAt true policyS661k19h19 19 19 47719 107512 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 47719) < 107512)

private theorem chainS661k19h19_14 : ChainAt true policyS661k19h19 19 19 95953 0 1000000 :=
  ChainAt.split (mid:=107512) (ChainAt.cons partS661k19h19_15 (ChainAt.cons partS661k19h19_16 (ChainAt.cons partS661k19h19_17 (ChainAt.cons partS661k19h19_18 (ChainAt.cons partS661k19h19_19 (ChainAt.cons partS661k19h19_20 (ChainAt.cons partS661k19h19_21 (ChainAt.endAt partS661k19h19_22)))))))) (ChainAt.cons partS661k19h19_23 (ChainAt.cons partS661k19h19_24 (ChainAt.cons partS661k19h19_25 (ChainAt.cons partS661k19h19_26 (ChainAt.cons partS661k19h19_27 (ChainAt.cons partS661k19h19_28 (chainS661k19h19_29)))))))

private theorem chainS661k19h19_13 : ChainAt true policyS661k19h19 19 19 96304 0 1000000 :=
  ChainAt.cons partS661k19h19_13 (chainS661k19h19_14)

private theorem coverS661k19h19 : Covers true policyS661k19h19 19 19 :=
  ChainAt.cons partS661k19h19_0 (ChainAt.cons partS661k19h19_1 (ChainAt.cons partS661k19h19_2 (ChainAt.cons partS661k19h19_3 (ChainAt.cons partS661k19h19_4 (ChainAt.cons partS661k19h19_5 (ChainAt.cons partS661k19h19_6 (ChainAt.cons partS661k19h19_7 (ChainAt.cons partS661k19h19_8 (ChainAt.cons partS661k19h19_9 (ChainAt.cons partS661k19h19_10 (ChainAt.cons partS661k19h19_11 (ChainAt.cons partS661k19h19_12 (chainS661k19h19_13)))))))))))))

theorem rangeS661k19h19 : Section true 661 689 19 19 :=
  section_of (p:=10359) (u:=101657) (P:=48351) coverS661k19h19 tollS661k19h19 gainS661k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
