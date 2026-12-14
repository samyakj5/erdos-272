module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 463 to 474, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS463k16h16 : Mid.Policy := ⟨463, 474, 36, 16, 12706, 103743, false⟩

private theorem gainS463k16h16 : WorstPoint.Gram.checkGain true 16 38842 463 12 = true := by
  decide +kernel

private theorem tollS463k16h16 : WorstPoint.crestToll policyS463k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS463k16h16_1 : entry true policyS463k16h16 16 16 254000 238818 4 1999 0 500000 = true := by
  decide +kernel

private theorem partS463k16h16_2 : entry true policyS463k16h16 16 16 238818 232192 4 6055965817 0 500000 = true := by
  decide +kernel

private theorem partS463k16h16_3 : entry true policyS463k16h16 16 16 232192 228929 4 6055938509 0 500000 = true := by
  decide +kernel

private theorem partS463k16h16_4 : entry true policyS463k16h16 16 16 228929 225464 4 6053924915 0 500000 = true := by
  decide +kernel

private theorem partS463k16h16_5 : entry true policyS463k16h16 16 16 225464 222618 4 6051910373 0 500000 = true := by
  decide +kernel

private theorem partS463k16h16_6 : entry true policyS463k16h16 16 16 222618 220022 4 5853898151 0 500000 = true := by
  decide +kernel

private theorem partS463k16h16_8 : entry true policyS463k16h16 16 16 220022 205230 4 5653886915 0 250000 = true := by
  decide +kernel

private theorem partS463k16h16_9 : entry true policyS463k16h16 16 16 205230 197341 4 5451822545 0 250000 = true := by
  decide +kernel

private theorem partS463k16h16_10 : entry true policyS463k16h16 16 16 197341 192359 4 5453787377 0 250000 = true := by
  decide +kernel

private theorem partS463k16h16_11 : entry true policyS463k16h16 16 16 192359 190270 4 5451764803 0 250000 = true := by
  decide +kernel

private theorem partS463k16h16_12 : entry true policyS463k16h16 16 16 190270 188488 4 5251755049 0 250000 = true := by
  decide +kernel

private theorem partS463k16h16_14 : entry true policyS463k16h16 16 16 188488 176079 4 5051746661 0 125000 = true := by
  decide +kernel

private theorem partS463k16h16_15 : entry true policyS463k16h16 16 16 176079 164841 4 4851688323 0 125000 = true := by
  decide +kernel

private theorem partS463k16h16_16 : entry true policyS463k16h16 16 16 164841 156158 4 4851633877 0 125000 = true := by
  decide +kernel

private theorem partS463k16h16_17 : entry true policyS463k16h16 16 16 156158 150514 4 4851590525 0 125000 = true := by
  decide +kernel

private theorem partS463k16h16_18 : entry true policyS463k16h16 16 16 150514 145651 4 4851561697 0 125000 = true := by
  decide +kernel

private theorem partS463k16h16_19 : entry true policyS463k16h16 16 16 145651 141715 4 4851536423 0 125000 = true := by
  decide +kernel

private theorem partS463k16h16_20 : entry true policyS463k16h16 16 16 141715 138821 4 4651515455 0 125000 = true := by
  decide +kernel

private theorem partS463k16h16_21 : entry true policyS463k16h16 16 16 138821 136745 4 4651499999 0 125000 = true := by
  decide +kernel

private theorem partS463k16h16_23 : entry true policyS463k16h16 16 16 136745 127872 4 4651488813 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_24 : entry true policyS463k16h16 16 16 127872 120730 5 4673440041 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_25 : entry true policyS463k16h16 16 16 120730 112253 5 4673399523 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_26 : entry true policyS463k16h16 16 16 112253 103981 5 4673349841 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_27 : entry true policyS463k16h16 16 16 103981 96914 5 4673299517 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_28 : entry true policyS463k16h16 16 16 96914 91512 5 4675254917 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_29 : entry true policyS463k16h16 16 16 91512 85735 5 603067818106 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_30 : entry true policyS463k16h16 16 16 85735 78114 5 625587801808 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_31 : entry true policyS463k16h16 16 16 78114 68008 5 655679778634 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_32 : entry true policyS463k16h16 16 16 68008 55245 5 696291744424 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_33 : entry true policyS463k16h16 16 16 55245 39155 5 945172 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_34 : entry true policyS463k16h16 16 16 39155 15228 4 796506 0 62500 = true := by
  decide +kernel

private theorem partS463k16h16_35 : entry true policyS463k16h16 16 16 15228 0 2 498608 0 62500 = true := by
  decide +kernel

private theorem chainS463k16h16_27 : ChainAt true policyS463k16h16 16 16 103981 0 62500 :=
  ChainAt.cons partS463k16h16_27 (ChainAt.cons partS463k16h16_28 (ChainAt.cons partS463k16h16_29 (ChainAt.cons partS463k16h16_30 (ChainAt.cons partS463k16h16_31 (ChainAt.cons partS463k16h16_32 (ChainAt.cons partS463k16h16_33 (ChainAt.cons partS463k16h16_34 (ChainAt.endAt partS463k16h16_35))))))))

private theorem partS463k16h16_36 : entry true policyS463k16h16 16 16 136745 121689 4 4853440053 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_37 : entry true policyS463k16h16 16 16 121689 108922 5 4873344275 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_38 : entry true policyS463k16h16 16 16 108922 98714 5 4875256651 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_39 : entry true policyS463k16h16 16 16 98714 90628 5 4875181321 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_40 : entry true policyS463k16h16 16 16 90628 84731 5 4895117583 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_41 : entry true policyS463k16h16 16 16 84731 80224 5 397849461294 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_42 : entry true policyS463k16h16 16 16 80224 74657 5 415073439058 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_43 : entry true policyS463k16h16 16 16 74657 67644 5 972698 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_44 : entry true policyS463k16h16 16 16 67644 57670 5 903260 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_45 : entry true policyS463k16h16 16 16 57670 43275 5 792078 62500 125000 = true := by
  decide +kernel

private theorem partS463k16h16_46 : entry true policyS463k16h16 16 16 43275 17213 5 586098 62500 125000 = true := by
  decide +kernel

private theorem chainS463k16h16_47 : ChainAt true policyS463k16h16 16 16 17213 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 17213) < 62500)

private theorem chainS463k16h16_40 : ChainAt true policyS463k16h16 16 16 90628 62500 125000 :=
  ChainAt.cons partS463k16h16_40 (ChainAt.cons partS463k16h16_41 (ChainAt.cons partS463k16h16_42 (ChainAt.cons partS463k16h16_43 (ChainAt.cons partS463k16h16_44 (ChainAt.cons partS463k16h16_45 (ChainAt.cons partS463k16h16_46 (chainS463k16h16_47)))))))

private theorem chainS463k16h16_22 : ChainAt true policyS463k16h16 16 16 136745 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS463k16h16_23 (ChainAt.cons partS463k16h16_24 (ChainAt.cons partS463k16h16_25 (ChainAt.cons partS463k16h16_26 (chainS463k16h16_27))))) (ChainAt.cons partS463k16h16_36 (ChainAt.cons partS463k16h16_37 (ChainAt.cons partS463k16h16_38 (ChainAt.cons partS463k16h16_39 (chainS463k16h16_40)))))

private theorem partS463k16h16_48 : entry true policyS463k16h16 16 16 188488 170864 4 5251701885 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_49 : entry true policyS463k16h16 16 16 170864 155694 4 5053600325 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_50 : entry true policyS463k16h16 16 16 155694 144393 4 5053506491 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_51 : entry true policyS463k16h16 16 16 144393 131139 4 5053431715 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_52 : entry true policyS463k16h16 16 16 131139 120987 5 5055337425 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_53 : entry true policyS463k16h16 16 16 120987 112922 5 5075259221 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_54 : entry true policyS463k16h16 16 16 112922 105785 5 5075192413 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_55 : entry true policyS463k16h16 16 16 105785 99220 5 5075129017 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_56 : entry true policyS463k16h16 16 16 99220 92585 5 5075066315 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_57 : entry true policyS463k16h16 16 16 92585 85970 5 5074997545 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_58 : entry true policyS463k16h16 16 16 85970 79416 5 5094921927 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_59 : entry true policyS463k16h16 16 16 79416 72505 5 832198 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_60 : entry true policyS463k16h16 16 16 72505 60432 5 726784 125000 250000 = true := by
  decide +kernel

private theorem partS463k16h16_61 : entry true policyS463k16h16 16 16 60432 35127 5 264036690536 125000 250000 = true := by
  decide +kernel

private theorem chainS463k16h16_62 : ChainAt true policyS463k16h16 16 16 35127 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 35127) < 125000)

private theorem chainS463k16h16_61 : ChainAt true policyS463k16h16 16 16 60432 125000 250000 :=
  ChainAt.cons partS463k16h16_61 (chainS463k16h16_62)

private theorem chainS463k16h16_13 : ChainAt true policyS463k16h16 16 16 188488 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS463k16h16_14 (ChainAt.cons partS463k16h16_15 (ChainAt.cons partS463k16h16_16 (ChainAt.cons partS463k16h16_17 (ChainAt.cons partS463k16h16_18 (ChainAt.cons partS463k16h16_19 (ChainAt.cons partS463k16h16_20 (ChainAt.cons partS463k16h16_21 (chainS463k16h16_22))))))))) (ChainAt.cons partS463k16h16_48 (ChainAt.cons partS463k16h16_49 (ChainAt.cons partS463k16h16_50 (ChainAt.cons partS463k16h16_51 (ChainAt.cons partS463k16h16_52 (ChainAt.cons partS463k16h16_53 (ChainAt.cons partS463k16h16_54 (ChainAt.cons partS463k16h16_55 (ChainAt.cons partS463k16h16_56 (ChainAt.cons partS463k16h16_57 (ChainAt.cons partS463k16h16_58 (ChainAt.cons partS463k16h16_59 (ChainAt.cons partS463k16h16_60 (chainS463k16h16_61))))))))))))))

private theorem partS463k16h16_63 : entry true policyS463k16h16 16 16 220022 200674 4 1835547 250000 500000 = true := by
  decide +kernel

private theorem partS463k16h16_64 : entry true policyS463k16h16 16 16 200674 183415 4 5651719281 250000 500000 = true := by
  decide +kernel

private theorem partS463k16h16_65 : entry true policyS463k16h16 16 16 183415 168525 4 5453598865 250000 500000 = true := by
  decide +kernel

private theorem partS463k16h16_66 : entry true policyS463k16h16 16 16 168525 152794 4 1477833 250000 500000 = true := by
  decide +kernel

private theorem partS463k16h16_67 : entry true policyS463k16h16 16 16 152794 137794 4 1338491 250000 500000 = true := by
  decide +kernel

private theorem partS463k16h16_68 : entry true policyS463k16h16 16 16 137794 120828 5 1179319 250000 500000 = true := by
  decide +kernel

private theorem partS463k16h16_69 : entry true policyS463k16h16 16 16 120828 99083 5 933077 250000 500000 = true := by
  decide +kernel

private theorem chainS463k16h16_70 : ChainAt true policyS463k16h16 16 16 99083 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 99083) < 250000)

private theorem chainS463k16h16_68 : ChainAt true policyS463k16h16 16 16 137794 250000 500000 :=
  ChainAt.cons partS463k16h16_68 (ChainAt.cons partS463k16h16_69 (chainS463k16h16_70))

private theorem chainS463k16h16_7 : ChainAt true policyS463k16h16 16 16 220022 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS463k16h16_8 (ChainAt.cons partS463k16h16_9 (ChainAt.cons partS463k16h16_10 (ChainAt.cons partS463k16h16_11 (ChainAt.cons partS463k16h16_12 (chainS463k16h16_13)))))) (ChainAt.cons partS463k16h16_63 (ChainAt.cons partS463k16h16_64 (ChainAt.cons partS463k16h16_65 (ChainAt.cons partS463k16h16_66 (ChainAt.cons partS463k16h16_67 (chainS463k16h16_68))))))

private theorem partS463k16h16_71 : entry true policyS463k16h16 16 16 254000 217539 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS463k16h16_72 : entry true policyS463k16h16 16 16 217539 176672 4 1698273 500000 1000000 = true := by
  decide +kernel

private theorem chainS463k16h16_73 : ChainAt true policyS463k16h16 16 16 176672 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 176672) < 500000)

private theorem chainS463k16h16_0 : ChainAt true policyS463k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS463k16h16_1 (ChainAt.cons partS463k16h16_2 (ChainAt.cons partS463k16h16_3 (ChainAt.cons partS463k16h16_4 (ChainAt.cons partS463k16h16_5 (ChainAt.cons partS463k16h16_6 (chainS463k16h16_7))))))) (ChainAt.cons partS463k16h16_71 (ChainAt.cons partS463k16h16_72 (chainS463k16h16_73)))

private theorem coverS463k16h16 : Covers true policyS463k16h16 16 16 :=
  chainS463k16h16_0

theorem rangeS463k16h16 : Section true 463 474 16 16 :=
  section_of (N:=463) (M:=474) (k:=16) (H:=16) (p:=12706) (u:=103743) (P:=38842) coverS463k16h16 tollS463k16h16 gainS463k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
