module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 499, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k12h12 : Mid.Policy := ⟨450, 499, 36, 12, 11735, 97034, false⟩

private theorem gainS450k12h12 : WorstPoint.Gram.checkGain true 12 27224 450 50 = true := by
  decide +kernel

private theorem tollS450k12h12 : WorstPoint.crestToll policyS450k12h12 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k12h12_1 : entry true policyS450k12h12 12 12 254000 236041 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS450k12h12_2 : entry true policyS450k12h12 12 12 236041 231809 2 1948365 0 500000 = true := by
  decide +kernel

private theorem partS450k12h12_3 : entry true policyS450k12h12 12 12 231809 230058 2 1930863 0 500000 = true := by
  decide +kernel

private theorem partS450k12h12_4 : entry true policyS450k12h12 12 12 230058 228573 2 1923577 0 500000 = true := by
  decide +kernel

private theorem partS450k12h12_6 : entry true policyS450k12h12 12 12 228573 215869 2 1917375 0 250000 = true := by
  decide +kernel

private theorem partS450k12h12_7 : entry true policyS450k12h12 12 12 215869 210547 2 1863471 0 250000 = true := by
  decide +kernel

private theorem partS450k12h12_8 : entry true policyS450k12h12 12 12 210547 208665 2 1840419 0 250000 = true := by
  decide +kernel

private theorem partS450k12h12_9 : entry true policyS450k12h12 12 12 208665 207306 2 1832197 0 250000 = true := by
  decide +kernel

private theorem partS450k12h12_11 : entry true policyS450k12h12 12 12 207306 193070 2 4849831085 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_12 : entry true policyS450k12h12 12 12 193070 178053 2 4849767439 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_13 : entry true policyS450k12h12 12 12 178053 164935 2 4649697503 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_14 : entry true policyS450k12h12 12 12 164935 156057 2 4449633937 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_15 : entry true policyS450k12h12 12 12 156057 149208 2 4449589613 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_16 : entry true policyS450k12h12 12 12 149208 144083 2 4249554349 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_17 : entry true policyS450k12h12 12 12 144083 140304 3 4249527581 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_18 : entry true policyS450k12h12 12 12 140304 137084 3 4249507537 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_19 : entry true policyS450k12h12 12 12 137084 133998 3 4249490245 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_20 : entry true policyS450k12h12 12 12 133998 131365 3 4249473479 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_21 : entry true policyS450k12h12 12 12 131365 128507 3 4249459023 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_22 : entry true policyS450k12h12 12 12 128507 125597 3 4249443165 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_23 : entry true policyS450k12h12 12 12 125597 123435 3 4249426837 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_24 : entry true policyS450k12h12 12 12 123435 114624 3 4249414583 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_25 : entry true policyS450k12h12 12 12 114624 103259 3 4249363497 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_26 : entry true policyS450k12h12 12 12 103259 93775 3 4249294607 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_27 : entry true policyS450k12h12 12 12 93775 86022 3 4251234161 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_28 : entry true policyS450k12h12 12 12 86022 80107 3 4251182433 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_29 : entry true policyS450k12h12 12 12 80107 76159 3 4251141379 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_30 : entry true policyS450k12h12 12 12 76159 73770 3 4251113129 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_31 : entry true policyS450k12h12 12 12 73770 72030 3 4271095697 0 125000 = true := by
  decide +kernel

private theorem partS450k12h12_33 : entry true policyS450k12h12 12 12 72030 63442 4 4071082609 0 62500 = true := by
  decide +kernel

private theorem partS450k12h12_34 : entry true policyS450k12h12 12 12 63442 56098 4 4071016579 0 62500 = true := by
  decide +kernel

private theorem partS450k12h12_35 : entry true policyS450k12h12 12 12 56098 49936 4 4070956473 0 62500 = true := by
  decide +kernel

private theorem partS450k12h12_36 : entry true policyS450k12h12 12 12 49936 45203 4 4070902927 0 62500 = true := by
  decide +kernel

private theorem partS450k12h12_37 : entry true policyS450k12h12 12 12 45203 41689 4 4272859713 0 62500 = true := by
  decide +kernel

private theorem partS450k12h12_38 : entry true policyS450k12h12 12 12 41689 38861 4 4272825989 0 62500 = true := by
  decide +kernel

private theorem partS450k12h12_39 : entry true policyS450k12h12 12 12 38861 36782 4 4292797821 0 62500 = true := by
  decide +kernel

private theorem partS450k12h12_40 : entry true policyS450k12h12 12 12 36782 35168 4 4292776439 0 62500 = true := by
  decide +kernel

private theorem partS450k12h12_41 : entry true policyS450k12h12 12 12 35168 33938 4 4292759419 0 62500 = true := by
  decide +kernel

private theorem partS450k12h12_43 : entry true policyS450k12h12 12 12 33938 28634 4 3890745783 0 31250 = true := by
  decide +kernel

private theorem partS450k12h12_44 : entry true policyS450k12h12 12 12 28634 24522 4 3890685755 0 31250 = true := by
  decide +kernel

private theorem partS450k12h12_45 : entry true policyS450k12h12 12 12 24522 21845 4 3892635275 0 31250 = true := by
  decide +kernel

private theorem partS450k12h12_46 : entry true policyS450k12h12 12 12 21845 20073 4 3892600097 0 31250 = true := by
  decide +kernel

private theorem partS450k12h12_48 : entry true policyS450k12h12 12 12 20073 17137 4 3692575411 0 15625 = true := by
  decide +kernel

private theorem partS450k12h12_49 : entry true policyS450k12h12 12 12 17137 14236 3 1049495578128 0 15625 = true := by
  decide +kernel

private theorem partS450k12h12_50 : entry true policyS450k12h12 12 12 14236 5801 3 482260 0 15625 = true := by
  decide +kernel

private theorem partS450k12h12_51 : entry true policyS450k12h12 12 12 5801 0 2 309658 0 15625 = true := by
  decide +kernel

private theorem partS450k12h12_52 : entry true policyS450k12h12 12 12 20073 16885 4 3892484153 15625 31250 = true := by
  decide +kernel

private theorem partS450k12h12_53 : entry true policyS450k12h12 12 12 16885 9128 3 418530 15625 31250 = true := by
  decide +kernel

private theorem partS450k12h12_54 : entry true policyS450k12h12 12 12 9128 0 2 184658 15625 31250 = true := by
  decide +kernel

private theorem chainS450k12h12_47 : ChainAt true policyS450k12h12 12 12 20073 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partS450k12h12_48 (ChainAt.cons partS450k12h12_49 (ChainAt.cons partS450k12h12_50 (ChainAt.endAt partS450k12h12_51)))) (ChainAt.cons partS450k12h12_52 (ChainAt.cons partS450k12h12_53 (ChainAt.endAt partS450k12h12_54)))

private theorem partS450k12h12_55 : entry true policyS450k12h12 12 12 33938 27310 4 4292616693 31250 62500 = true := by
  decide +kernel

private theorem partS450k12h12_56 : entry true policyS450k12h12 12 12 27310 21377 4 4292508677 31250 62500 = true := by
  decide +kernel

private theorem partS450k12h12_57 : entry true policyS450k12h12 12 12 21377 14806 4 4094381335 31250 62500 = true := by
  decide +kernel

private theorem chainS450k12h12_58 : ChainAt true policyS450k12h12 12 12 14806 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 14806) < 31250)

private theorem chainS450k12h12_42 : ChainAt true policyS450k12h12 12 12 33938 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS450k12h12_43 (ChainAt.cons partS450k12h12_44 (ChainAt.cons partS450k12h12_45 (ChainAt.cons partS450k12h12_46 (chainS450k12h12_47))))) (ChainAt.cons partS450k12h12_55 (ChainAt.cons partS450k12h12_56 (ChainAt.cons partS450k12h12_57 (chainS450k12h12_58))))

private theorem chainS450k12h12_41 : ChainAt true policyS450k12h12 12 12 35168 0 62500 :=
  ChainAt.cons partS450k12h12_41 (chainS450k12h12_42)

private theorem partS450k12h12_59 : entry true policyS450k12h12 12 12 72030 61113 4 4470951849 62500 125000 = true := by
  decide +kernel

private theorem partS450k12h12_60 : entry true policyS450k12h12 12 12 61113 51979 4 4672837121 62500 125000 = true := by
  decide +kernel

private theorem partS450k12h12_61 : entry true policyS450k12h12 12 12 51979 41854 4 4672723987 62500 125000 = true := by
  decide +kernel

private theorem partS450k12h12_62 : entry true policyS450k12h12 12 12 41854 30100 4 4494564949 62500 125000 = true := by
  decide +kernel

private theorem chainS450k12h12_63 : ChainAt true policyS450k12h12 12 12 30100 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 30100) < 62500)

private theorem chainS450k12h12_32 : ChainAt true policyS450k12h12 12 12 72030 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS450k12h12_33 (ChainAt.cons partS450k12h12_34 (ChainAt.cons partS450k12h12_35 (ChainAt.cons partS450k12h12_36 (ChainAt.cons partS450k12h12_37 (ChainAt.cons partS450k12h12_38 (ChainAt.cons partS450k12h12_39 (ChainAt.cons partS450k12h12_40 (chainS450k12h12_41))))))))) (ChainAt.cons partS450k12h12_59 (ChainAt.cons partS450k12h12_60 (ChainAt.cons partS450k12h12_61 (ChainAt.cons partS450k12h12_62 (chainS450k12h12_63)))))

private theorem chainS450k12h12_27 : ChainAt true policyS450k12h12 12 12 93775 0 125000 :=
  ChainAt.cons partS450k12h12_27 (ChainAt.cons partS450k12h12_28 (ChainAt.cons partS450k12h12_29 (ChainAt.cons partS450k12h12_30 (ChainAt.cons partS450k12h12_31 (chainS450k12h12_32)))))

private theorem chainS450k12h12_13 : ChainAt true policyS450k12h12 12 12 178053 0 125000 :=
  ChainAt.cons partS450k12h12_13 (ChainAt.cons partS450k12h12_14 (ChainAt.cons partS450k12h12_15 (ChainAt.cons partS450k12h12_16 (ChainAt.cons partS450k12h12_17 (ChainAt.cons partS450k12h12_18 (ChainAt.cons partS450k12h12_19 (ChainAt.cons partS450k12h12_20 (ChainAt.cons partS450k12h12_21 (ChainAt.cons partS450k12h12_22 (ChainAt.cons partS450k12h12_23 (ChainAt.cons partS450k12h12_24 (ChainAt.cons partS450k12h12_25 (ChainAt.cons partS450k12h12_26 (chainS450k12h12_27))))))))))))))

private theorem partS450k12h12_64 : entry true policyS450k12h12 12 12 207306 193000 2 4849802379 125000 250000 = true := by
  decide +kernel

private theorem partS450k12h12_65 : entry true policyS450k12h12 12 12 193000 178216 2 4849726309 125000 250000 = true := by
  decide +kernel

private theorem partS450k12h12_66 : entry true policyS450k12h12 12 12 178216 163939 3 4649643107 125000 250000 = true := by
  decide +kernel

private theorem partS450k12h12_67 : entry true policyS450k12h12 12 12 163939 151907 3 4649557927 125000 250000 = true := by
  decide +kernel

private theorem partS450k12h12_68 : entry true policyS450k12h12 12 12 151907 137019 3 4649481539 125000 250000 = true := by
  decide +kernel

private theorem partS450k12h12_69 : entry true policyS450k12h12 12 12 137019 119037 3 4651379833 125000 250000 = true := by
  decide +kernel

private theorem partS450k12h12_70 : entry true policyS450k12h12 12 12 119037 102788 3 4651243061 125000 250000 = true := by
  decide +kernel

private theorem partS450k12h12_71 : entry true policyS450k12h12 12 12 102788 88317 3 4651100549 125000 250000 = true := by
  decide +kernel

private theorem partS450k12h12_72 : entry true policyS450k12h12 12 12 88317 74489 3 4650949269 125000 250000 = true := by
  decide +kernel

private theorem partS450k12h12_73 : entry true policyS450k12h12 12 12 74489 57084 4 4872764179 125000 250000 = true := by
  decide +kernel

private theorem chainS450k12h12_74 : ChainAt true policyS450k12h12 12 12 57084 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 57084) < 125000)

private theorem chainS450k12h12_66 : ChainAt true policyS450k12h12 12 12 178216 125000 250000 :=
  ChainAt.cons partS450k12h12_66 (ChainAt.cons partS450k12h12_67 (ChainAt.cons partS450k12h12_68 (ChainAt.cons partS450k12h12_69 (ChainAt.cons partS450k12h12_70 (ChainAt.cons partS450k12h12_71 (ChainAt.cons partS450k12h12_72 (ChainAt.cons partS450k12h12_73 (chainS450k12h12_74))))))))

private theorem chainS450k12h12_10 : ChainAt true policyS450k12h12 12 12 207306 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k12h12_11 (ChainAt.cons partS450k12h12_12 (chainS450k12h12_13))) (ChainAt.cons partS450k12h12_64 (ChainAt.cons partS450k12h12_65 (chainS450k12h12_66)))

private theorem partS450k12h12_75 : entry true policyS450k12h12 12 12 228573 209003 2 1886005 250000 500000 = true := by
  decide +kernel

private theorem partS450k12h12_76 : entry true policyS450k12h12 12 12 209003 201749 3 1767559 250000 500000 = true := by
  decide +kernel

private theorem partS450k12h12_77 : entry true policyS450k12h12 12 12 201749 198898 3 1720725 250000 500000 = true := by
  decide +kernel

private theorem partS450k12h12_78 : entry true policyS450k12h12 12 12 198898 197625 3 1701817 250000 500000 = true := by
  decide +kernel

private theorem partS450k12h12_80 : entry true policyS450k12h12 12 12 197625 181059 3 4849698127 250000 375000 = true := by
  decide +kernel

private theorem partS450k12h12_81 : entry true policyS450k12h12 12 12 181059 163120 3 4849580805 250000 375000 = true := by
  decide +kernel

private theorem partS450k12h12_82 : entry true policyS450k12h12 12 12 163120 147693 3 1432321 250000 375000 = true := by
  decide +kernel

private theorem partS450k12h12_83 : entry true policyS450k12h12 12 12 147693 131042 3 1288001 250000 375000 = true := by
  decide +kernel

private theorem partS450k12h12_84 : entry true policyS450k12h12 12 12 131042 110588 3 1093791 250000 375000 = true := by
  decide +kernel

private theorem partS450k12h12_85 : entry true policyS450k12h12 12 12 110588 78254 4 644315 250000 375000 = true := by
  decide +kernel

private theorem chainS450k12h12_86 : ChainAt true policyS450k12h12 12 12 78254 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 78254) < 250000)

private theorem chainS450k12h12_82 : ChainAt true policyS450k12h12 12 12 163120 250000 375000 :=
  ChainAt.cons partS450k12h12_82 (ChainAt.cons partS450k12h12_83 (ChainAt.cons partS450k12h12_84 (ChainAt.cons partS450k12h12_85 (chainS450k12h12_86))))

private theorem partS450k12h12_87 : entry true policyS450k12h12 12 12 197625 175485 3 1606177 375000 500000 = true := by
  decide +kernel

private theorem partS450k12h12_88 : entry true policyS450k12h12 12 12 175485 147670 3 1363491 375000 500000 = true := by
  decide +kernel

private theorem chainS450k12h12_89 : ChainAt true policyS450k12h12 12 12 147670 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 147670) < 375000)

private theorem chainS450k12h12_79 : ChainAt true policyS450k12h12 12 12 197625 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS450k12h12_80 (ChainAt.cons partS450k12h12_81 (chainS450k12h12_82))) (ChainAt.cons partS450k12h12_87 (ChainAt.cons partS450k12h12_88 (chainS450k12h12_89)))

private theorem chainS450k12h12_5 : ChainAt true policyS450k12h12 12 12 228573 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS450k12h12_6 (ChainAt.cons partS450k12h12_7 (ChainAt.cons partS450k12h12_8 (ChainAt.cons partS450k12h12_9 (chainS450k12h12_10))))) (ChainAt.cons partS450k12h12_75 (ChainAt.cons partS450k12h12_76 (ChainAt.cons partS450k12h12_77 (ChainAt.cons partS450k12h12_78 (chainS450k12h12_79)))))

private theorem partS450k12h12_90 : entry true policyS450k12h12 12 12 254000 217569 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS450k12h12_91 : entry true policyS450k12h12 12 12 217569 182038 3 1698619 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k12h12_92 : ChainAt true policyS450k12h12 12 12 182038 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 182038) < 500000)

private theorem chainS450k12h12_0 : ChainAt true policyS450k12h12 12 12 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k12h12_1 (ChainAt.cons partS450k12h12_2 (ChainAt.cons partS450k12h12_3 (ChainAt.cons partS450k12h12_4 (chainS450k12h12_5))))) (ChainAt.cons partS450k12h12_90 (ChainAt.cons partS450k12h12_91 (chainS450k12h12_92)))

private theorem coverS450k12h12 : Covers true policyS450k12h12 12 12 :=
  chainS450k12h12_0

theorem rangeS450k12h12 : Section true 450 499 12 12 :=
  section_of (N:=450) (M:=499) (k:=12) (H:=12) (p:=11735) (u:=97034) (P:=27224) coverS450k12h12 tollS450k12h12 gainS450k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
