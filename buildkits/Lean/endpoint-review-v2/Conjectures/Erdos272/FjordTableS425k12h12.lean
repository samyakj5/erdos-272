module

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 425 to 449, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS425k12h12 : Mid.Policy := ⟨425, 449, 39, 12, 11976, 98211, false⟩

private theorem gainS425k12h12 : WorstPoint.Gram.checkGain true 12 27131 425 25 = true := by
  decide +kernel

private theorem tollS425k12h12 : WorstPoint.crestToll policyS425k12h12 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS425k12h12_1 : entry true policyS425k12h12 12 12 254000 239982 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS425k12h12_2 : entry true policyS425k12h12 12 12 239982 237326 2 1964521 0 500000 = true := by
  decide +kernel

private theorem partS425k12h12_3 : entry true policyS425k12h12 12 12 237326 235760 2 1953647 0 500000 = true := by
  decide +kernel

private theorem partS425k12h12_5 : entry true policyS425k12h12 12 12 235760 223809 2 1947207 0 250000 = true := by
  decide +kernel

private theorem partS425k12h12_6 : entry true policyS425k12h12 12 12 223809 216759 3 1897341 0 250000 = true := by
  decide +kernel

private theorem partS425k12h12_7 : entry true policyS425k12h12 12 12 216759 212721 3 1867297 0 250000 = true := by
  decide +kernel

private theorem partS425k12h12_8 : entry true policyS425k12h12 12 12 212721 211178 3 1849869 0 250000 = true := by
  decide +kernel

private theorem partS425k12h12_9 : entry true policyS425k12h12 12 12 211178 210122 3 1843167 0 250000 = true := by
  decide +kernel

private theorem partS425k12h12_11 : entry true policyS425k12h12 12 12 210122 193035 2 4849843413 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_12 : entry true policyS425k12h12 12 12 193035 177372 3 4849767279 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_13 : entry true policyS425k12h12 12 12 177372 164264 3 4649694273 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_14 : entry true policyS425k12h12 12 12 164264 153481 3 4649630829 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_15 : entry true policyS425k12h12 12 12 153481 143794 3 4449576517 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_16 : entry true policyS425k12h12 12 12 143794 136612 3 4449526257 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_17 : entry true policyS425k12h12 12 12 136612 130186 3 4449487893 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_18 : entry true policyS425k12h12 12 12 130186 125028 3 4449452701 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_19 : entry true policyS425k12h12 12 12 125028 120798 3 4451423823 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_20 : entry true policyS425k12h12 12 12 120798 110948 3 4451399693 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_21 : entry true policyS425k12h12 12 12 110948 100752 3 4451341807 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_22 : entry true policyS425k12h12 12 12 100752 92663 3 4451279111 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_23 : entry true policyS425k12h12 12 12 92663 86357 3 4251226875 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_24 : entry true policyS425k12h12 12 12 86357 82255 3 4271184735 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_25 : entry true policyS425k12h12 12 12 82255 79082 4 4271156477 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_26 : entry true policyS425k12h12 12 12 79082 76593 4 4271134133 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_27 : entry true policyS425k12h12 12 12 76593 74798 4 4271116289 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_28 : entry true policyS425k12h12 12 12 74798 73633 4 4271103241 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_29 : entry true policyS425k12h12 12 12 73633 72476 4 4471094889 0 125000 = true := by
  decide +kernel

private theorem partS425k12h12_31 : entry true policyS425k12h12 12 12 72476 63245 4 4273086129 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_32 : entry true policyS425k12h12 12 12 63245 56008 4 4273015217 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_33 : entry true policyS425k12h12 12 12 56008 50488 4 4272955915 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_34 : entry true policyS425k12h12 12 12 50488 45367 4 4272908055 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_35 : entry true policyS425k12h12 12 12 45367 41644 4 4292861275 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_36 : entry true policyS425k12h12 12 12 41644 38846 4 4292825569 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_37 : entry true policyS425k12h12 12 12 38846 36636 4 4092797469 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_38 : entry true policyS425k12h12 12 12 36636 34943 4 4092774715 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_39 : entry true policyS425k12h12 12 12 34943 33474 4 4092756815 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_40 : entry true policyS425k12h12 12 12 33474 32540 4 4092740931 0 62500 = true := by
  decide +kernel

private theorem partS425k12h12_42 : entry true policyS425k12h12 12 12 32540 26602 4 3892730447 0 31250 = true := by
  decide +kernel

private theorem partS425k12h12_43 : entry true policyS425k12h12 12 12 26602 22754 4 3892661299 0 31250 = true := by
  decide +kernel

private theorem partS425k12h12_44 : entry true policyS425k12h12 12 12 22754 20356 4 3892612271 0 31250 = true := by
  decide +kernel

private theorem partS425k12h12_45 : entry true policyS425k12h12 12 12 20356 15335 4 1992003984577690 0 31250 = true := by
  decide +kernel

private theorem partS425k12h12_46 : entry true policyS425k12h12 12 12 15335 2138 3 820001640501160 0 31250 = true := by
  decide +kernel

private theorem partS425k12h12_47 : entry true policyS425k12h12 12 12 2138 0 2 189956 0 31250 = true := by
  decide +kernel

private theorem partS425k12h12_48 : entry true policyS425k12h12 12 12 32540 27421 4 4294595767 31250 62500 = true := by
  decide +kernel

private theorem partS425k12h12_49 : entry true policyS425k12h12 12 12 27421 22264 4 4094510507 31250 62500 = true := by
  decide +kernel

private theorem partS425k12h12_50 : entry true policyS425k12h12 12 12 22264 10885 3 1104002208400464 31250 62500 = true := by
  decide +kernel

private theorem chainS425k12h12_51 : ChainAt true policyS425k12h12 12 12 10885 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 10885) < 31250)

private theorem chainS425k12h12_41 : ChainAt true policyS425k12h12 12 12 32540 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS425k12h12_42 (ChainAt.cons partS425k12h12_43 (ChainAt.cons partS425k12h12_44 (ChainAt.cons partS425k12h12_45 (ChainAt.cons partS425k12h12_46 (ChainAt.endAt partS425k12h12_47)))))) (ChainAt.cons partS425k12h12_48 (ChainAt.cons partS425k12h12_49 (ChainAt.cons partS425k12h12_50 (chainS425k12h12_51))))

private theorem partS425k12h12_52 : entry true policyS425k12h12 12 12 72476 61972 4 4672956405 62500 125000 = true := by
  decide +kernel

private theorem partS425k12h12_53 : entry true policyS425k12h12 12 12 61972 53125 4 4672846837 62500 125000 = true := by
  decide +kernel

private theorem partS425k12h12_54 : entry true policyS425k12h12 12 12 53125 44683 4 4672739343 62500 125000 = true := by
  decide +kernel

private theorem partS425k12h12_55 : entry true policyS425k12h12 12 12 44683 34528 4 4494614655 62500 125000 = true := by
  decide +kernel

private theorem partS425k12h12_56 : entry true policyS425k12h12 12 12 34528 21795 4 4294395205 62500 125000 = true := by
  decide +kernel

private theorem chainS425k12h12_57 : ChainAt true policyS425k12h12 12 12 21795 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 21795) < 62500)

private theorem chainS425k12h12_30 : ChainAt true policyS425k12h12 12 12 72476 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS425k12h12_31 (ChainAt.cons partS425k12h12_32 (ChainAt.cons partS425k12h12_33 (ChainAt.cons partS425k12h12_34 (ChainAt.cons partS425k12h12_35 (ChainAt.cons partS425k12h12_36 (ChainAt.cons partS425k12h12_37 (ChainAt.cons partS425k12h12_38 (ChainAt.cons partS425k12h12_39 (ChainAt.cons partS425k12h12_40 (chainS425k12h12_41))))))))))) (ChainAt.cons partS425k12h12_52 (ChainAt.cons partS425k12h12_53 (ChainAt.cons partS425k12h12_54 (ChainAt.cons partS425k12h12_55 (ChainAt.cons partS425k12h12_56 (chainS425k12h12_57))))))

private theorem chainS425k12h12_27 : ChainAt true policyS425k12h12 12 12 76593 0 125000 :=
  ChainAt.cons partS425k12h12_27 (ChainAt.cons partS425k12h12_28 (ChainAt.cons partS425k12h12_29 (chainS425k12h12_30)))

private theorem chainS425k12h12_13 : ChainAt true policyS425k12h12 12 12 177372 0 125000 :=
  ChainAt.cons partS425k12h12_13 (ChainAt.cons partS425k12h12_14 (ChainAt.cons partS425k12h12_15 (ChainAt.cons partS425k12h12_16 (ChainAt.cons partS425k12h12_17 (ChainAt.cons partS425k12h12_18 (ChainAt.cons partS425k12h12_19 (ChainAt.cons partS425k12h12_20 (ChainAt.cons partS425k12h12_21 (ChainAt.cons partS425k12h12_22 (ChainAt.cons partS425k12h12_23 (ChainAt.cons partS425k12h12_24 (ChainAt.cons partS425k12h12_25 (ChainAt.cons partS425k12h12_26 (chainS425k12h12_27))))))))))))))

private theorem partS425k12h12_58 : entry true policyS425k12h12 12 12 210122 194187 3 4849816915 125000 250000 = true := by
  decide +kernel

private theorem partS425k12h12_59 : entry true policyS425k12h12 12 12 194187 177426 3 4849732769 125000 250000 = true := by
  decide +kernel

private theorem partS425k12h12_60 : entry true policyS425k12h12 12 12 177426 160469 3 4849638733 125000 250000 = true := by
  decide +kernel

private theorem partS425k12h12_61 : entry true policyS425k12h12 12 12 160469 146393 3 4649536367 125000 250000 = true := by
  decide +kernel

private theorem partS425k12h12_62 : entry true policyS425k12h12 12 12 146393 127855 3 4651444889 125000 250000 = true := by
  decide +kernel

private theorem partS425k12h12_63 : entry true policyS425k12h12 12 12 127855 110760 3 4651312353 125000 250000 = true := by
  decide +kernel

private theorem partS425k12h12_64 : entry true policyS425k12h12 12 12 110760 98542 3 4851173449 125000 250000 = true := by
  decide +kernel

private theorem partS425k12h12_65 : entry true policyS425k12h12 12 12 98542 86575 4 4853059337 125000 250000 = true := by
  decide +kernel

private theorem partS425k12h12_66 : entry true policyS425k12h12 12 12 86575 72445 4 4872928977 125000 250000 = true := by
  decide +kernel

private theorem partS425k12h12_67 : entry true policyS425k12h12 12 12 72445 54812 4 4874730641 125000 250000 = true := by
  decide +kernel

private theorem chainS425k12h12_68 : ChainAt true policyS425k12h12 12 12 54812 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 54812) < 125000)

private theorem chainS425k12h12_60 : ChainAt true policyS425k12h12 12 12 177426 125000 250000 :=
  ChainAt.cons partS425k12h12_60 (ChainAt.cons partS425k12h12_61 (ChainAt.cons partS425k12h12_62 (ChainAt.cons partS425k12h12_63 (ChainAt.cons partS425k12h12_64 (ChainAt.cons partS425k12h12_65 (ChainAt.cons partS425k12h12_66 (ChainAt.cons partS425k12h12_67 (chainS425k12h12_68))))))))

private theorem chainS425k12h12_10 : ChainAt true policyS425k12h12 12 12 210122 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS425k12h12_11 (ChainAt.cons partS425k12h12_12 (chainS425k12h12_13))) (ChainAt.cons partS425k12h12_58 (ChainAt.cons partS425k12h12_59 (chainS425k12h12_60)))

private theorem partS425k12h12_69 : entry true policyS425k12h12 12 12 235760 207715 3 1927029 250000 500000 = true := by
  decide +kernel

private theorem partS425k12h12_70 : entry true policyS425k12h12 12 12 207715 198308 3 1759371 250000 500000 = true := by
  decide +kernel

private theorem partS425k12h12_71 : entry true policyS425k12h12 12 12 198308 193918 3 1697867 250000 500000 = true := by
  decide +kernel

private theorem partS425k12h12_72 : entry true policyS425k12h12 12 12 193918 192318 3 1668053 250000 500000 = true := by
  decide +kernel

private theorem partS425k12h12_73 : entry true policyS425k12h12 12 12 192318 190485 3 4849661843 250000 500000 = true := by
  decide +kernel

private theorem partS425k12h12_75 : entry true policyS425k12h12 12 12 190485 172885 3 4849649043 250000 375000 = true := by
  decide +kernel

private theorem partS425k12h12_76 : entry true policyS425k12h12 12 12 172885 157952 3 1513049 250000 375000 = true := by
  decide +kernel

private theorem partS425k12h12_77 : entry true policyS425k12h12 12 12 157952 131427 3 4851391459 250000 375000 = true := by
  decide +kernel

private theorem partS425k12h12_78 : entry true policyS425k12h12 12 12 131427 114337 3 1098999 250000 375000 = true := by
  decide +kernel

private theorem partS425k12h12_79 : entry true policyS425k12h12 12 12 114337 87656 4 786767 250000 375000 = true := by
  decide +kernel

private theorem chainS425k12h12_80 : ChainAt true policyS425k12h12 12 12 87656 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 87656) < 250000)

private theorem chainS425k12h12_77 : ChainAt true policyS425k12h12 12 12 157952 250000 375000 :=
  ChainAt.cons partS425k12h12_77 (ChainAt.cons partS425k12h12_78 (ChainAt.cons partS425k12h12_79 (chainS425k12h12_80)))

private theorem partS425k12h12_81 : entry true policyS425k12h12 12 12 190485 167349 3 1536193 375000 500000 = true := by
  decide +kernel

private theorem partS425k12h12_82 : entry true policyS425k12h12 12 12 167349 137476 3 1244985 375000 500000 = true := by
  decide +kernel

private theorem chainS425k12h12_83 : ChainAt true policyS425k12h12 12 12 137476 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 137476) < 375000)

private theorem chainS425k12h12_74 : ChainAt true policyS425k12h12 12 12 190485 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS425k12h12_75 (ChainAt.cons partS425k12h12_76 (chainS425k12h12_77))) (ChainAt.cons partS425k12h12_81 (ChainAt.cons partS425k12h12_82 (chainS425k12h12_83)))

private theorem chainS425k12h12_4 : ChainAt true policyS425k12h12 12 12 235760 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS425k12h12_5 (ChainAt.cons partS425k12h12_6 (ChainAt.cons partS425k12h12_7 (ChainAt.cons partS425k12h12_8 (ChainAt.cons partS425k12h12_9 (chainS425k12h12_10)))))) (ChainAt.cons partS425k12h12_69 (ChainAt.cons partS425k12h12_70 (ChainAt.cons partS425k12h12_71 (ChainAt.cons partS425k12h12_72 (ChainAt.cons partS425k12h12_73 (chainS425k12h12_74))))))

private theorem partS425k12h12_84 : entry true policyS425k12h12 12 12 254000 221379 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS425k12h12_85 : entry true policyS425k12h12 12 12 221379 183726 3 1741251 500000 1000000 = true := by
  decide +kernel

private theorem chainS425k12h12_86 : ChainAt true policyS425k12h12 12 12 183726 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 183726) < 500000)

private theorem chainS425k12h12_0 : ChainAt true policyS425k12h12 12 12 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS425k12h12_1 (ChainAt.cons partS425k12h12_2 (ChainAt.cons partS425k12h12_3 (chainS425k12h12_4)))) (ChainAt.cons partS425k12h12_84 (ChainAt.cons partS425k12h12_85 (chainS425k12h12_86)))

private theorem coverS425k12h12 : Covers true policyS425k12h12 12 12 :=
  chainS425k12h12_0

theorem rangeS425k12h12 : Section true 425 449 12 12 :=
  section_of (N:=425) (M:=449) (k:=12) (H:=12) (p:=11976) (u:=98211) (P:=27131) coverS425k12h12 tollS425k12h12 gainS425k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
