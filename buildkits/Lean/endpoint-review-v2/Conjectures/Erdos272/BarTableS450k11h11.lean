module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k11h11 : Mid.Policy := ⟨450, 499, 36, 11, 10797, 95578, false⟩

private theorem gainS450k11h11 : WorstPoint.Gram.checkGain true 11 24319 450 50 = true := by
  decide +kernel

private theorem tollS450k11h11 : WorstPoint.crestToll policyS450k11h11 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k11h11_1 : entry true policyS450k11h11 11 11 254000 229261 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS450k11h11_2 : entry true policyS450k11h11 11 11 229261 221408 2 1920251 0 500000 = true := by
  decide +kernel

private theorem partS450k11h11_3 : entry true policyS450k11h11 11 11 221408 217752 2 1887163 0 500000 = true := by
  decide +kernel

private theorem partS450k11h11_4 : entry true policyS450k11h11 11 11 217752 216061 2 1871559 0 500000 = true := by
  decide +kernel

private theorem partS450k11h11_6 : entry true policyS450k11h11 11 11 216061 202118 2 1864297 0 250000 = true := by
  decide +kernel

private theorem partS450k11h11_7 : entry true policyS450k11h11 11 11 202118 195387 2 1803303 0 250000 = true := by
  decide +kernel

private theorem partS450k11h11_8 : entry true policyS450k11h11 11 11 195387 193122 2 1773107 0 250000 = true := by
  decide +kernel

private theorem partS450k11h11_9 : entry true policyS450k11h11 11 11 193122 191650 2 1762827 0 250000 = true := by
  decide +kernel

private theorem partS450k11h11_11 : entry true policyS450k11h11 11 11 191650 180374 2 1756115 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_12 : entry true policyS450k11h11 11 11 180374 167633 2 4447708267 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_13 : entry true policyS450k11h11 11 11 167633 152934 2 4447647169 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_14 : entry true policyS450k11h11 11 11 152934 137446 2 4447573719 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_15 : entry true policyS450k11h11 11 11 137446 126765 2 4449492399 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_16 : entry true policyS450k11h11 11 11 126765 118250 2 4249433413 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_17 : entry true policyS450k11h11 11 11 118250 105118 2 4049384549 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_18 : entry true policyS450k11h11 11 11 105118 91368 3 4049305927 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_19 : entry true policyS450k11h11 11 11 91368 79844 3 4249218335 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_20 : entry true policyS450k11h11 11 11 79844 70137 3 4251139519 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_21 : entry true policyS450k11h11 11 11 70137 63487 3 4251068587 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_22 : entry true policyS450k11h11 11 11 63487 58904 3 4451017317 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_23 : entry true policyS450k11h11 11 11 58904 56192 3 4470980277 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_24 : entry true policyS450k11h11 11 11 56192 53137 3 4270957467 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_25 : entry true policyS450k11h11 11 11 53137 50663 3 4270931331 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_26 : entry true policyS450k11h11 11 11 50663 48326 3 4270909609 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_27 : entry true policyS450k11h11 11 11 48326 45818 3 4070888399 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_28 : entry true policyS450k11h11 11 11 45818 43893 3 4070865277 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_29 : entry true policyS450k11h11 11 11 43893 42008 3 4070847099 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_30 : entry true policyS450k11h11 11 11 42008 39310 4 4070828907 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_31 : entry true policyS450k11h11 11 11 39310 36363 4 4070802141 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_32 : entry true policyS450k11h11 11 11 36363 32585 4 4070771835 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_33 : entry true policyS450k11h11 11 11 32585 27921 4 4070731125 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_34 : entry true policyS450k11h11 11 11 27921 22430 4 4090677475 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_35 : entry true policyS450k11h11 11 11 22430 15722 4 4092608159 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_36 : entry true policyS450k11h11 11 11 15722 8539 4 3890510441 0 125000 = true := by
  decide +kernel

private theorem partS450k11h11_37 : entry true policyS450k11h11 11 11 8539 0 3 374628 0 125000 = true := by
  decide +kernel

private theorem chainS450k11h11_27 : ChainAt true policyS450k11h11 11 11 48326 0 125000 :=
  ChainAt.cons partS450k11h11_27 (ChainAt.cons partS450k11h11_28 (ChainAt.cons partS450k11h11_29 (ChainAt.cons partS450k11h11_30 (ChainAt.cons partS450k11h11_31 (ChainAt.cons partS450k11h11_32 (ChainAt.cons partS450k11h11_33 (ChainAt.cons partS450k11h11_34 (ChainAt.cons partS450k11h11_35 (ChainAt.cons partS450k11h11_36 (ChainAt.endAt partS450k11h11_37))))))))))

private theorem chainS450k11h11_13 : ChainAt true policyS450k11h11 11 11 167633 0 125000 :=
  ChainAt.cons partS450k11h11_13 (ChainAt.cons partS450k11h11_14 (ChainAt.cons partS450k11h11_15 (ChainAt.cons partS450k11h11_16 (ChainAt.cons partS450k11h11_17 (ChainAt.cons partS450k11h11_18 (ChainAt.cons partS450k11h11_19 (ChainAt.cons partS450k11h11_20 (ChainAt.cons partS450k11h11_21 (ChainAt.cons partS450k11h11_22 (ChainAt.cons partS450k11h11_23 (ChainAt.cons partS450k11h11_24 (ChainAt.cons partS450k11h11_25 (ChainAt.cons partS450k11h11_26 (chainS450k11h11_27))))))))))))))

private theorem partS450k11h11_38 : entry true policyS450k11h11 11 11 191650 179858 2 1714077 125000 250000 = true := by
  decide +kernel

private theorem partS450k11h11_39 : entry true policyS450k11h11 11 11 179858 167793 2 4447652369 125000 250000 = true := by
  decide +kernel

private theorem partS450k11h11_40 : entry true policyS450k11h11 11 11 167793 154966 2 4447581261 125000 250000 = true := by
  decide +kernel

private theorem partS450k11h11_41 : entry true policyS450k11h11 11 11 154966 140787 2 4449501205 125000 250000 = true := by
  decide +kernel

private theorem partS450k11h11_42 : entry true policyS450k11h11 11 11 140787 119754 2 4449406225 125000 250000 = true := by
  decide +kernel

private theorem partS450k11h11_43 : entry true policyS450k11h11 11 11 119754 101404 3 4449248673 125000 250000 = true := by
  decide +kernel

private theorem partS450k11h11_44 : entry true policyS450k11h11 11 11 101404 83821 3 4451087077 125000 250000 = true := by
  decide +kernel

private theorem partS450k11h11_45 : entry true policyS450k11h11 11 11 83821 65951 3 4450894775 125000 250000 = true := by
  decide +kernel

private theorem partS450k11h11_46 : entry true policyS450k11h11 11 11 65951 48380 4 598099 125000 250000 = true := by
  decide +kernel

private theorem chainS450k11h11_47 : ChainAt true policyS450k11h11 11 11 48380 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 48380) < 125000)

private theorem chainS450k11h11_40 : ChainAt true policyS450k11h11 11 11 167793 125000 250000 :=
  ChainAt.cons partS450k11h11_40 (ChainAt.cons partS450k11h11_41 (ChainAt.cons partS450k11h11_42 (ChainAt.cons partS450k11h11_43 (ChainAt.cons partS450k11h11_44 (ChainAt.cons partS450k11h11_45 (ChainAt.cons partS450k11h11_46 (chainS450k11h11_47)))))))

private theorem chainS450k11h11_10 : ChainAt true policyS450k11h11 11 11 191650 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k11h11_11 (ChainAt.cons partS450k11h11_12 (chainS450k11h11_13))) (ChainAt.cons partS450k11h11_38 (ChainAt.cons partS450k11h11_39 (chainS450k11h11_40)))

private theorem partS450k11h11_48 : entry true policyS450k11h11 11 11 216061 197300 2 1811515 250000 500000 = true := by
  decide +kernel

private theorem partS450k11h11_49 : entry true policyS450k11h11 11 11 197300 189664 2 1691089 250000 500000 = true := by
  decide +kernel

private theorem partS450k11h11_50 : entry true policyS450k11h11 11 11 189664 185772 2 1638415 250000 500000 = true := by
  decide +kernel

private theorem partS450k11h11_51 : entry true policyS450k11h11 11 11 185772 183739 2 1610603 250000 500000 = true := by
  decide +kernel

private theorem partS450k11h11_52 : entry true policyS450k11h11 11 11 183739 177973 2 1595793 250000 500000 = true := by
  decide +kernel

private theorem partS450k11h11_53 : entry true policyS450k11h11 11 11 177973 168866 2 1552651 250000 500000 = true := by
  decide +kernel

private theorem partS450k11h11_54 : entry true policyS450k11h11 11 11 168866 155920 2 1480633 250000 500000 = true := by
  decide +kernel

private theorem partS450k11h11_55 : entry true policyS450k11h11 11 11 155920 134251 2 4449372421 250000 500000 = true := by
  decide +kernel

private theorem partS450k11h11_56 : entry true policyS450k11h11 11 11 134251 112222 3 1135887 250000 500000 = true := by
  decide +kernel

private theorem partS450k11h11_57 : entry true policyS450k11h11 11 11 112222 79947 3 718431 250000 500000 = true := by
  decide +kernel

private theorem chainS450k11h11_58 : ChainAt true policyS450k11h11 11 11 79947 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 79947) < 250000)

private theorem chainS450k11h11_55 : ChainAt true policyS450k11h11 11 11 155920 250000 500000 :=
  ChainAt.cons partS450k11h11_55 (ChainAt.cons partS450k11h11_56 (ChainAt.cons partS450k11h11_57 (chainS450k11h11_58)))

private theorem chainS450k11h11_5 : ChainAt true policyS450k11h11 11 11 216061 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS450k11h11_6 (ChainAt.cons partS450k11h11_7 (ChainAt.cons partS450k11h11_8 (ChainAt.cons partS450k11h11_9 (chainS450k11h11_10))))) (ChainAt.cons partS450k11h11_48 (ChainAt.cons partS450k11h11_49 (ChainAt.cons partS450k11h11_50 (ChainAt.cons partS450k11h11_51 (ChainAt.cons partS450k11h11_52 (ChainAt.cons partS450k11h11_53 (ChainAt.cons partS450k11h11_54 (chainS450k11h11_55))))))))

private theorem partS450k11h11_59 : entry true policyS450k11h11 11 11 254000 208427 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS450k11h11_60 : entry true policyS450k11h11 11 11 208427 170622 2 1583649 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k11h11_61 : ChainAt true policyS450k11h11 11 11 170622 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 170622) < 500000)

private theorem chainS450k11h11_0 : ChainAt true policyS450k11h11 11 11 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k11h11_1 (ChainAt.cons partS450k11h11_2 (ChainAt.cons partS450k11h11_3 (ChainAt.cons partS450k11h11_4 (chainS450k11h11_5))))) (ChainAt.cons partS450k11h11_59 (ChainAt.cons partS450k11h11_60 (chainS450k11h11_61)))

private theorem coverS450k11h11 : Covers true policyS450k11h11 11 11 :=
  chainS450k11h11_0

theorem rangeS450k11h11 : Section true 450 499 11 11 :=
  section_of (N:=450) (M:=499) (k:=11) (H:=11) (p:=10797) (u:=95578) (P:=24319) coverS450k11h11 tollS450k11h11 gainS450k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
