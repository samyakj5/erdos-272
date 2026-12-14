module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 770 to 784, witness sizes 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW770k21h21 : Mid.Policy := ⟨770, 784, 8, 5, 9213, 98896, false⟩

private theorem gainW770k21h21 : WorstPoint.Gram.checkGain false 21 45642 770 15 = true := by
  decide +kernel

private theorem tollW770k21h21 : WorstPoint.hitToll policyW770k21h21 21 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW770k21h21_0 : entry false policyW770k21h21 21 21 254000 143343 5 999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_1 : entry false policyW770k21h21 21 21 143343 125813 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_2 : entry false policyW770k21h21 21 21 125813 118976 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_3 : entry false policyW770k21h21 21 21 118976 109120 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_4 : entry false policyW770k21h21 21 21 109120 103011 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_5 : entry false policyW770k21h21 21 21 103011 99576 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_6 : entry false policyW770k21h21 21 21 99576 97773 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_7 : entry false policyW770k21h21 21 21 97773 96887 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_8 : entry false policyW770k21h21 21 21 96887 96472 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_9 : entry false policyW770k21h21 21 21 96472 96119 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_11 : entry false policyW770k21h21 21 21 96119 90971 5 1999 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_12 : entry false policyW770k21h21 21 21 90971 88776 5 1999 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_13 : entry false policyW770k21h21 21 21 88776 87402 5 1000 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_14 : entry false policyW770k21h21 21 21 87402 85425 5 1000 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_15 : entry false policyW770k21h21 21 21 85425 82978 5 1000 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_16 : entry false policyW770k21h21 21 21 82978 79928 5 1000 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_17 : entry false policyW770k21h21 21 21 79928 74011 5 1210384 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_18 : entry false policyW770k21h21 21 21 74011 65574 5 1116074 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_19 : entry false policyW770k21h21 21 21 65574 53716 5 1028888 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_20 : entry false policyW770k21h21 21 21 53716 36829 5 929870 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_21 : entry false policyW770k21h21 21 21 36829 9174 5 770436 0 107724 = true := by
  decide +kernel

private theorem partW770k21h21_22 : entry false policyW770k21h21 21 21 9174 0 2 385926 0 107724 = true := by
  decide +kernel

private theorem chainW770k21h21_13 : ChainAt false policyW770k21h21 21 21 88776 0 107724 :=
  ChainAt.cons partW770k21h21_13 (ChainAt.cons partW770k21h21_14 (ChainAt.cons partW770k21h21_15 (ChainAt.cons partW770k21h21_16 (ChainAt.cons partW770k21h21_17 (ChainAt.cons partW770k21h21_18 (ChainAt.cons partW770k21h21_19 (ChainAt.cons partW770k21h21_20 (ChainAt.cons partW770k21h21_21 (ChainAt.endAt partW770k21h21_22)))))))))

private theorem partW770k21h21_23 : entry false policyW770k21h21 21 21 96119 94990 5 1999 107724 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_24 : entry false policyW770k21h21 21 21 94990 94339 5 1999 107724 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_25 : entry false policyW770k21h21 21 21 94339 94008 5 1999 107724 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_27 : entry false policyW770k21h21 21 21 94008 91469 5 1999 107724 158904 = true := by
  decide +kernel

private theorem partW770k21h21_28 : entry false policyW770k21h21 21 21 91469 90201 5 1999 107724 158904 = true := by
  decide +kernel

private theorem partW770k21h21_29 : entry false policyW770k21h21 21 21 90201 89711 5 1999 107724 158904 = true := by
  decide +kernel

private theorem partW770k21h21_31 : entry false policyW770k21h21 21 21 89711 87965 5 1999 107724 133314 = true := by
  decide +kernel

private theorem partW770k21h21_32 : entry false policyW770k21h21 21 21 87965 85982 5 1000 107724 133314 = true := by
  decide +kernel

private theorem partW770k21h21_33 : entry false policyW770k21h21 21 21 85982 83418 5 1000 107724 133314 = true := by
  decide +kernel

private theorem partW770k21h21_34 : entry false policyW770k21h21 21 21 83418 80190 5 1000 107724 133314 = true := by
  decide +kernel

private theorem partW770k21h21_35 : entry false policyW770k21h21 21 21 80190 73953 5 1216346 107724 133314 = true := by
  decide +kernel

private theorem partW770k21h21_36 : entry false policyW770k21h21 21 21 73953 64733 5 1115354 107724 133314 = true := by
  decide +kernel

private theorem partW770k21h21_37 : entry false policyW770k21h21 21 21 64733 50912 5 1021542 107724 133314 = true := by
  decide +kernel

private theorem chainW770k21h21_38 : ChainAt false policyW770k21h21 21 21 50912 107724 133314 :=
  ChainAt.close (by decide +kernel : min 133314 (Maple.exteriorCost 50912) < 107724)

private theorem partW770k21h21_39 : entry false policyW770k21h21 21 21 89711 88591 5 1999 133314 158904 = true := by
  decide +kernel

private theorem partW770k21h21_40 : entry false policyW770k21h21 21 21 88591 87436 5 1000 133314 158904 = true := by
  decide +kernel

private theorem partW770k21h21_41 : entry false policyW770k21h21 21 21 87436 85739 5 1000 133314 158904 = true := by
  decide +kernel

private theorem partW770k21h21_42 : entry false policyW770k21h21 21 21 85739 83492 5 1000 133314 158904 = true := by
  decide +kernel

private theorem partW770k21h21_43 : entry false policyW770k21h21 21 21 83492 80589 5 1000 133314 158904 = true := by
  decide +kernel

private theorem partW770k21h21_44 : entry false policyW770k21h21 21 21 80589 74739 5 1226078 133314 158904 = true := by
  decide +kernel

private theorem partW770k21h21_45 : entry false policyW770k21h21 21 21 74739 65566 5 1125324 133314 158904 = true := by
  decide +kernel

private theorem partW770k21h21_46 : entry false policyW770k21h21 21 21 65566 49731 5 1028816 133314 158904 = true := by
  decide +kernel

private theorem chainW770k21h21_47 : ChainAt false policyW770k21h21 21 21 49731 133314 158904 :=
  ChainAt.close (by decide +kernel : min 158904 (Maple.exteriorCost 49731) < 133314)

private theorem chainW770k21h21_30 : ChainAt false policyW770k21h21 21 21 89711 107724 158904 :=
  ChainAt.split (mid:=133314) (ChainAt.cons partW770k21h21_31 (ChainAt.cons partW770k21h21_32 (ChainAt.cons partW770k21h21_33 (ChainAt.cons partW770k21h21_34 (ChainAt.cons partW770k21h21_35 (ChainAt.cons partW770k21h21_36 (ChainAt.cons partW770k21h21_37 (chainW770k21h21_38)))))))) (ChainAt.cons partW770k21h21_39 (ChainAt.cons partW770k21h21_40 (ChainAt.cons partW770k21h21_41 (ChainAt.cons partW770k21h21_42 (ChainAt.cons partW770k21h21_43 (ChainAt.cons partW770k21h21_44 (ChainAt.cons partW770k21h21_45 (ChainAt.cons partW770k21h21_46 (chainW770k21h21_47)))))))))

private theorem partW770k21h21_48 : entry false policyW770k21h21 21 21 94008 92279 5 1999 158904 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_49 : entry false policyW770k21h21 21 21 92279 91120 5 1999 158904 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_50 : entry false policyW770k21h21 21 21 91120 90298 5 1999 158904 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_51 : entry false policyW770k21h21 21 21 90298 89805 5 1999 158904 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_52 : entry false policyW770k21h21 21 21 89805 89482 5 1999 158904 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_54 : entry false policyW770k21h21 21 21 89482 88183 5 1999 158904 178805 = true := by
  decide +kernel

private theorem partW770k21h21_55 : entry false policyW770k21h21 21 21 88183 86456 5 1000 158904 178805 = true := by
  decide +kernel

private theorem partW770k21h21_56 : entry false policyW770k21h21 21 21 86456 83965 5 1000 158904 178805 = true := by
  decide +kernel

private theorem partW770k21h21_57 : entry false policyW770k21h21 21 21 83965 80553 5 1000 158904 178805 = true := by
  decide +kernel

private theorem partW770k21h21_58 : entry false policyW770k21h21 21 21 80553 73459 5 1225164 158904 178805 = true := by
  decide +kernel

private theorem partW770k21h21_59 : entry false policyW770k21h21 21 21 73459 59768 5 1109316 158904 178805 = true := by
  decide +kernel

private theorem chainW770k21h21_60 : ChainAt false policyW770k21h21 21 21 59768 158904 178805 :=
  ChainAt.close (by decide +kernel : min 178805 (Maple.exteriorCost 59768) < 158904)

private theorem partW770k21h21_61 : entry false policyW770k21h21 21 21 89482 87495 5 1999 178805 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_62 : entry false policyW770k21h21 21 21 87495 84318 5 1000 178805 1000000 = true := by
  decide +kernel

private theorem partW770k21h21_63 : entry false policyW770k21h21 21 21 84318 78882 5 1000 178805 1000000 = true := by
  decide +kernel

private theorem chainW770k21h21_64 : ChainAt false policyW770k21h21 21 21 78882 178805 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 78882) < 178805)

private theorem chainW770k21h21_53 : ChainAt false policyW770k21h21 21 21 89482 158904 1000000 :=
  ChainAt.split (mid:=178805) (ChainAt.cons partW770k21h21_54 (ChainAt.cons partW770k21h21_55 (ChainAt.cons partW770k21h21_56 (ChainAt.cons partW770k21h21_57 (ChainAt.cons partW770k21h21_58 (ChainAt.cons partW770k21h21_59 (chainW770k21h21_60))))))) (ChainAt.cons partW770k21h21_61 (ChainAt.cons partW770k21h21_62 (ChainAt.cons partW770k21h21_63 (chainW770k21h21_64))))

private theorem chainW770k21h21_26 : ChainAt false policyW770k21h21 21 21 94008 107724 1000000 :=
  ChainAt.split (mid:=158904) (ChainAt.cons partW770k21h21_27 (ChainAt.cons partW770k21h21_28 (ChainAt.cons partW770k21h21_29 (chainW770k21h21_30)))) (ChainAt.cons partW770k21h21_48 (ChainAt.cons partW770k21h21_49 (ChainAt.cons partW770k21h21_50 (ChainAt.cons partW770k21h21_51 (ChainAt.cons partW770k21h21_52 (chainW770k21h21_53))))))

private theorem chainW770k21h21_25 : ChainAt false policyW770k21h21 21 21 94339 107724 1000000 :=
  ChainAt.cons partW770k21h21_25 (chainW770k21h21_26)

private theorem chainW770k21h21_10 : ChainAt false policyW770k21h21 21 21 96119 0 1000000 :=
  ChainAt.split (mid:=107724) (ChainAt.cons partW770k21h21_11 (ChainAt.cons partW770k21h21_12 (chainW770k21h21_13))) (ChainAt.cons partW770k21h21_23 (ChainAt.cons partW770k21h21_24 (chainW770k21h21_25)))

private theorem coverW770k21h21 : Covers false policyW770k21h21 21 21 :=
  ChainAt.cons partW770k21h21_0 (ChainAt.cons partW770k21h21_1 (ChainAt.cons partW770k21h21_2 (ChainAt.cons partW770k21h21_3 (ChainAt.cons partW770k21h21_4 (ChainAt.cons partW770k21h21_5 (ChainAt.cons partW770k21h21_6 (ChainAt.cons partW770k21h21_7 (ChainAt.cons partW770k21h21_8 (ChainAt.cons partW770k21h21_9 (chainW770k21h21_10))))))))))

theorem rangeW770k21h21 : Section false 770 784 21 21 :=
  section_of (p:=9213) (u:=98896) (P:=45642) coverW770k21h21 tollW770k21h21 gainW770k21h21
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
