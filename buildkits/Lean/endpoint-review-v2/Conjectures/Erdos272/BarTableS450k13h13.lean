module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 474, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k13h13 : Mid.Policy := ⟨450, 474, 36, 13, 11662, 99137, false⟩

private theorem gainS450k13h13 : WorstPoint.Gram.checkGain true 13 30108 450 25 = true := by
  decide +kernel

private theorem tollS450k13h13 : WorstPoint.crestToll policyS450k13h13 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k13h13_1 : entry true policyS450k13h13 13 13 254000 241770 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS450k13h13_2 : entry true policyS450k13h13 13 13 241770 238841 3 1971807 0 500000 = true := by
  decide +kernel

private theorem partS450k13h13_3 : entry true policyS450k13h13 13 13 238841 237640 3 1959857 0 500000 = true := by
  decide +kernel

private theorem partS450k13h13_5 : entry true policyS450k13h13 13 13 237640 222278 3 1954935 0 250000 = true := by
  decide +kernel

private theorem partS450k13h13_6 : entry true policyS450k13h13 13 13 222278 211288 3 5049895905 0 250000 = true := by
  decide +kernel

private theorem partS450k13h13_7 : entry true policyS450k13h13 13 13 211288 204192 3 5049848693 0 250000 = true := by
  decide +kernel

private theorem partS450k13h13_8 : entry true policyS450k13h13 13 13 204192 197432 3 5049817555 0 250000 = true := by
  decide +kernel

private theorem partS450k13h13_9 : entry true policyS450k13h13 13 13 197432 191786 3 5049787383 0 250000 = true := by
  decide +kernel

private theorem partS450k13h13_10 : entry true policyS450k13h13 13 13 191786 189152 3 5049761785 0 250000 = true := by
  decide +kernel

private theorem partS450k13h13_11 : entry true policyS450k13h13 13 13 189152 187837 3 5049749715 0 250000 = true := by
  decide +kernel

private theorem partS450k13h13_13 : entry true policyS450k13h13 13 13 187837 173661 3 4649743257 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_14 : entry true policyS450k13h13 13 13 173661 160231 3 4449676357 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_15 : entry true policyS450k13h13 13 13 160231 149316 3 4449610605 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_16 : entry true policyS450k13h13 13 13 149316 140847 3 4449555107 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_17 : entry true policyS450k13h13 13 13 140847 134084 3 4249510433 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_18 : entry true policyS450k13h13 13 13 134084 128271 3 4249473949 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_19 : entry true policyS450k13h13 13 13 128271 122888 3 4251441849 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_20 : entry true policyS450k13h13 13 13 122888 114171 3 4251411467 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_21 : entry true policyS450k13h13 13 13 114171 104586 3 4251360819 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_22 : entry true policyS450k13h13 13 13 104586 95673 4 4251302843 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_23 : entry true policyS450k13h13 13 13 95673 87848 4 4451246695 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_24 : entry true policyS450k13h13 13 13 87848 81732 4 4471195039 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_25 : entry true policyS450k13h13 13 13 81732 77359 4 4471153025 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_26 : entry true policyS450k13h13 13 13 77359 73730 4 4471122011 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_27 : entry true policyS450k13h13 13 13 73730 70995 4 4471095603 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_28 : entry true policyS450k13h13 13 13 70995 69224 4 4471075267 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_29 : entry true policyS450k13h13 13 13 69224 67967 4 4471061891 0 125000 = true := by
  decide +kernel

private theorem partS450k13h13_31 : entry true policyS450k13h13 13 13 67967 60037 4 4271052091 0 62500 = true := by
  decide +kernel

private theorem partS450k13h13_32 : entry true policyS450k13h13 13 13 60037 54220 4 4272989371 0 62500 = true := by
  decide +kernel

private theorem partS450k13h13_33 : entry true policyS450k13h13 13 13 54220 50559 4 4292940701 0 62500 = true := by
  decide +kernel

private theorem partS450k13h13_34 : entry true policyS450k13h13 13 13 50559 47760 4 4292908707 0 62500 = true := by
  decide +kernel

private theorem partS450k13h13_35 : entry true policyS450k13h13 13 13 47760 45999 4 4292883457 0 62500 = true := by
  decide +kernel

private theorem partS450k13h13_37 : entry true policyS450k13h13 13 13 45999 41923 4 4092866989 0 31250 = true := by
  decide +kernel

private theorem partS450k13h13_38 : entry true policyS450k13h13 13 13 41923 39057 4 4092828099 0 31250 = true := by
  decide +kernel

private theorem partS450k13h13_39 : entry true policyS450k13h13 13 13 39057 37114 4 3892799407 0 31250 = true := by
  decide +kernel

private theorem partS450k13h13_40 : entry true policyS450k13h13 13 13 37114 35531 4 3892779493 0 31250 = true := by
  decide +kernel

private theorem partS450k13h13_42 : entry true policyS450k13h13 13 13 35531 33310 4 908077667064 0 15625 = true := by
  decide +kernel

private theorem partS450k13h13_43 : entry true policyS450k13h13 13 13 33310 29014 4 918211653252 0 15625 = true := by
  decide +kernel

private theorem partS450k13h13_44 : entry true policyS450k13h13 13 13 29014 21033 4 937979624318 0 15625 = true := by
  decide +kernel

private theorem partS450k13h13_45 : entry true policyS450k13h13 13 13 21033 5625 4 975317560428 0 15625 = true := by
  decide +kernel

private theorem partS450k13h13_46 : entry true policyS450k13h13 13 13 5625 0 2 305002 0 15625 = true := by
  decide +kernel

private theorem partS450k13h13_47 : entry true policyS450k13h13 13 13 35531 33215 4 846931549868 15625 31250 = true := by
  decide +kernel

private theorem partS450k13h13_48 : entry true policyS450k13h13 13 13 33215 28800 4 857383531924 15625 31250 = true := by
  decide +kernel

private theorem partS450k13h13_49 : entry true policyS450k13h13 13 13 28800 20430 4 877477494052 15625 31250 = true := by
  decide +kernel

private theorem partS450k13h13_50 : entry true policyS450k13h13 13 13 20430 3227 4 486648 15625 31250 = true := by
  decide +kernel

private theorem chainS450k13h13_51 : ChainAt true policyS450k13h13 13 13 3227 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 3227) < 15625)

private theorem chainS450k13h13_41 : ChainAt true policyS450k13h13 13 13 35531 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partS450k13h13_42 (ChainAt.cons partS450k13h13_43 (ChainAt.cons partS450k13h13_44 (ChainAt.cons partS450k13h13_45 (ChainAt.endAt partS450k13h13_46))))) (ChainAt.cons partS450k13h13_47 (ChainAt.cons partS450k13h13_48 (ChainAt.cons partS450k13h13_49 (ChainAt.cons partS450k13h13_50 (chainS450k13h13_51)))))

private theorem partS450k13h13_52 : entry true policyS450k13h13 13 13 45999 40460 4 4294771717 31250 62500 = true := by
  decide +kernel

private theorem partS450k13h13_53 : entry true policyS450k13h13 13 13 40460 36647 4 4294705251 31250 62500 = true := by
  decide +kernel

private theorem partS450k13h13_54 : entry true policyS450k13h13 13 13 36647 34157 4 4294655113 31250 62500 = true := by
  decide +kernel

private theorem partS450k13h13_55 : entry true policyS450k13h13 13 13 34157 32264 4 4092619699 31250 62500 = true := by
  decide +kernel

private theorem partS450k13h13_56 : entry true policyS450k13h13 13 13 32264 28343 4 587242 31250 62500 = true := by
  decide +kernel

private theorem partS450k13h13_57 : entry true policyS450k13h13 13 13 28343 18953 4 522906 31250 62500 = true := by
  decide +kernel

private theorem partS450k13h13_58 : entry true policyS450k13h13 13 13 18953 0 3 306570 31250 62500 = true := by
  decide +kernel

private theorem chainS450k13h13_56 : ChainAt true policyS450k13h13 13 13 32264 31250 62500 :=
  ChainAt.cons partS450k13h13_56 (ChainAt.cons partS450k13h13_57 (ChainAt.endAt partS450k13h13_58))

private theorem chainS450k13h13_36 : ChainAt true policyS450k13h13 13 13 45999 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS450k13h13_37 (ChainAt.cons partS450k13h13_38 (ChainAt.cons partS450k13h13_39 (ChainAt.cons partS450k13h13_40 (chainS450k13h13_41))))) (ChainAt.cons partS450k13h13_52 (ChainAt.cons partS450k13h13_53 (ChainAt.cons partS450k13h13_54 (ChainAt.cons partS450k13h13_55 (chainS450k13h13_56)))))

private theorem partS450k13h13_59 : entry true policyS450k13h13 13 13 67967 57797 4 4672911267 62500 125000 = true := by
  decide +kernel

private theorem partS450k13h13_60 : entry true policyS450k13h13 13 13 57797 50805 4 4672798283 62500 125000 = true := by
  decide +kernel

private theorem partS450k13h13_61 : entry true policyS450k13h13 13 13 50805 43941 4 4492707647 62500 125000 = true := by
  decide +kernel

private theorem partS450k13h13_62 : entry true policyS450k13h13 13 13 43941 36841 4 4294601929 62500 125000 = true := by
  decide +kernel

private theorem partS450k13h13_63 : entry true policyS450k13h13 13 13 36841 29015 4 4094458257 62500 125000 = true := by
  decide +kernel

private theorem chainS450k13h13_64 : ChainAt true policyS450k13h13 13 13 29015 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 29015) < 62500)

private theorem chainS450k13h13_30 : ChainAt true policyS450k13h13 13 13 67967 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS450k13h13_31 (ChainAt.cons partS450k13h13_32 (ChainAt.cons partS450k13h13_33 (ChainAt.cons partS450k13h13_34 (ChainAt.cons partS450k13h13_35 (chainS450k13h13_36)))))) (ChainAt.cons partS450k13h13_59 (ChainAt.cons partS450k13h13_60 (ChainAt.cons partS450k13h13_61 (ChainAt.cons partS450k13h13_62 (ChainAt.cons partS450k13h13_63 (chainS450k13h13_64))))))

private theorem chainS450k13h13_27 : ChainAt true policyS450k13h13 13 13 73730 0 125000 :=
  ChainAt.cons partS450k13h13_27 (ChainAt.cons partS450k13h13_28 (ChainAt.cons partS450k13h13_29 (chainS450k13h13_30)))

private theorem chainS450k13h13_13 : ChainAt true policyS450k13h13 13 13 187837 0 125000 :=
  ChainAt.cons partS450k13h13_13 (ChainAt.cons partS450k13h13_14 (ChainAt.cons partS450k13h13_15 (ChainAt.cons partS450k13h13_16 (ChainAt.cons partS450k13h13_17 (ChainAt.cons partS450k13h13_18 (ChainAt.cons partS450k13h13_19 (ChainAt.cons partS450k13h13_20 (ChainAt.cons partS450k13h13_21 (ChainAt.cons partS450k13h13_22 (ChainAt.cons partS450k13h13_23 (ChainAt.cons partS450k13h13_24 (ChainAt.cons partS450k13h13_25 (ChainAt.cons partS450k13h13_26 (chainS450k13h13_27))))))))))))))

private theorem partS450k13h13_65 : entry true policyS450k13h13 13 13 187837 168809 3 4849697867 125000 250000 = true := by
  decide +kernel

private theorem partS450k13h13_66 : entry true policyS450k13h13 13 13 168809 151739 3 4651587599 125000 250000 = true := by
  decide +kernel

private theorem partS450k13h13_67 : entry true policyS450k13h13 13 13 151739 134098 3 4651480441 125000 250000 = true := by
  decide +kernel

private theorem partS450k13h13_68 : entry true policyS450k13h13 13 13 134098 115761 3 4451358573 125000 250000 = true := by
  decide +kernel

private theorem partS450k13h13_69 : entry true policyS450k13h13 13 13 115761 101456 4 4651216039 125000 250000 = true := by
  decide +kernel

private theorem partS450k13h13_70 : entry true policyS450k13h13 13 13 101456 87191 4 4853087983 125000 250000 = true := by
  decide +kernel

private theorem partS450k13h13_71 : entry true policyS450k13h13 13 13 87191 71464 4 5074936505 125000 250000 = true := by
  decide +kernel

private theorem partS450k13h13_72 : entry true policyS450k13h13 13 13 71464 54048 4 4874713665 125000 250000 = true := by
  decide +kernel

private theorem chainS450k13h13_73 : ChainAt true policyS450k13h13 13 13 54048 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 54048) < 125000)

private theorem chainS450k13h13_65 : ChainAt true policyS450k13h13 13 13 187837 125000 250000 :=
  ChainAt.cons partS450k13h13_65 (ChainAt.cons partS450k13h13_66 (ChainAt.cons partS450k13h13_67 (ChainAt.cons partS450k13h13_68 (ChainAt.cons partS450k13h13_69 (ChainAt.cons partS450k13h13_70 (ChainAt.cons partS450k13h13_71 (ChainAt.cons partS450k13h13_72 (chainS450k13h13_73))))))))

private theorem chainS450k13h13_12 : ChainAt true policyS450k13h13 13 13 187837 0 250000 :=
  ChainAt.split (mid:=125000) (chainS450k13h13_13) (chainS450k13h13_65)

private theorem partS450k13h13_74 : entry true policyS450k13h13 13 13 237640 206504 3 1937567 250000 500000 = true := by
  decide +kernel

private theorem partS450k13h13_75 : entry true policyS450k13h13 13 13 206504 194401 3 1751623 250000 500000 = true := by
  decide +kernel

private theorem partS450k13h13_76 : entry true policyS450k13h13 13 13 194401 184490 3 5049676419 250000 500000 = true := by
  decide +kernel

private theorem partS450k13h13_77 : entry true policyS450k13h13 13 13 184490 170700 3 5049606335 250000 500000 = true := by
  decide +kernel

private theorem partS450k13h13_78 : entry true policyS450k13h13 13 13 170700 155764 3 1495557 250000 500000 = true := by
  decide +kernel

private theorem partS450k13h13_79 : entry true policyS450k13h13 13 13 155764 139059 3 1366527 250000 500000 = true := by
  decide +kernel

private theorem partS450k13h13_80 : entry true policyS450k13h13 13 13 139059 121063 3 1194163 250000 500000 = true := by
  decide +kernel

private theorem partS450k13h13_81 : entry true policyS450k13h13 13 13 121063 94447 4 937447 250000 500000 = true := by
  decide +kernel

private theorem chainS450k13h13_82 : ChainAt true policyS450k13h13 13 13 94447 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 94447) < 250000)

private theorem chainS450k13h13_4 : ChainAt true policyS450k13h13 13 13 237640 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS450k13h13_5 (ChainAt.cons partS450k13h13_6 (ChainAt.cons partS450k13h13_7 (ChainAt.cons partS450k13h13_8 (ChainAt.cons partS450k13h13_9 (ChainAt.cons partS450k13h13_10 (ChainAt.cons partS450k13h13_11 (chainS450k13h13_12)))))))) (ChainAt.cons partS450k13h13_74 (ChainAt.cons partS450k13h13_75 (ChainAt.cons partS450k13h13_76 (ChainAt.cons partS450k13h13_77 (ChainAt.cons partS450k13h13_78 (ChainAt.cons partS450k13h13_79 (ChainAt.cons partS450k13h13_80 (ChainAt.cons partS450k13h13_81 (chainS450k13h13_82)))))))))

private theorem partS450k13h13_83 : entry true policyS450k13h13 13 13 254000 218659 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS450k13h13_84 : entry true policyS450k13h13 13 13 218659 179945 3 1711079 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k13h13_85 : ChainAt true policyS450k13h13 13 13 179945 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 179945) < 500000)

private theorem chainS450k13h13_0 : ChainAt true policyS450k13h13 13 13 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k13h13_1 (ChainAt.cons partS450k13h13_2 (ChainAt.cons partS450k13h13_3 (chainS450k13h13_4)))) (ChainAt.cons partS450k13h13_83 (ChainAt.cons partS450k13h13_84 (chainS450k13h13_85)))

private theorem coverS450k13h13 : Covers true policyS450k13h13 13 13 :=
  chainS450k13h13_0

theorem rangeS450k13h13 : Section true 450 474 13 13 :=
  section_of (N:=450) (M:=474) (k:=13) (H:=13) (p:=11662) (u:=99137) (P:=30108) coverS450k13h13 tollS450k13h13 gainS450k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
