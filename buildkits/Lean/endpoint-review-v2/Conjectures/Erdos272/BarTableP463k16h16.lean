module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 463 to 474, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP463k16h16 : Mid.Policy := ⟨463, 474, 36, 16, 12128, 99729, false⟩

private theorem gainP463k16h16 : WorstPoint.Gram.checkGain false 16 31231 463 12 = true := by
  decide +kernel

private theorem tollP463k16h16 : WorstPoint.crestToll policyP463k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP463k16h16_1 : entry false policyP463k16h16 16 16 254000 238112 3 6052006053 0 500000 = true := by
  decide +kernel

private theorem partP463k16h16_2 : entry false policyP463k16h16 16 16 238112 233520 3 6053962923 0 500000 = true := by
  decide +kernel

private theorem partP463k16h16_3 : entry false policyP463k16h16 16 16 233520 230205 3 6053944011 0 500000 = true := by
  decide +kernel

private theorem partP463k16h16_4 : entry false policyP463k16h16 16 16 230205 227746 4 6053930241 0 500000 = true := by
  decide +kernel

private theorem partP463k16h16_6 : entry false policyP463k16h16 16 16 227746 210826 4 5653919563 0 250000 = true := by
  decide +kernel

private theorem partP463k16h16_7 : entry false policyP463k16h16 16 16 210826 201183 4 5251846883 0 250000 = true := by
  decide +kernel

private theorem partP463k16h16_8 : entry false policyP463k16h16 16 16 201183 197153 4 5251804389 0 250000 = true := by
  decide +kernel

private theorem partP463k16h16_9 : entry false policyP463k16h16 16 16 197153 193241 4 5251786329 0 250000 = true := by
  decide +kernel

private theorem partP463k16h16_10 : entry false policyP463k16h16 16 16 193241 191365 4 5251768619 0 250000 = true := by
  decide +kernel

private theorem partP463k16h16_11 : entry false policyP463k16h16 16 16 191365 189908 4 5251760063 0 250000 = true := by
  decide +kernel

private theorem partP463k16h16_13 : entry false policyP463k16h16 16 16 189908 177613 4 5051753189 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_14 : entry false policyP463k16h16 16 16 177613 167161 4 4851695619 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_15 : entry false policyP463k16h16 16 16 167161 158174 4 4651645065 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_16 : entry false policyP463k16h16 16 16 158174 150795 4 4651600495 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_17 : entry false policyP463k16h16 16 16 150795 144869 4 4651562945 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_18 : entry false policyP463k16h16 16 16 144869 140029 4 4651532119 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_19 : entry false policyP463k16h16 16 16 140029 136565 4 4651506469 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_20 : entry false policyP463k16h16 16 16 136565 134895 4 4651487841 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_21 : entry false policyP463k16h16 16 16 134895 132580 4 4651478775 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_22 : entry false policyP463k16h16 16 16 132580 131346 4 4651466113 0 125000 = true := by
  decide +kernel

private theorem partP463k16h16_24 : entry false policyP463k16h16 16 16 131346 120809 4 4451459119 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_25 : entry false policyP463k16h16 16 16 120809 111324 4 4671399975 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_26 : entry false policyP463k16h16 16 16 111324 102574 4 4473344085 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_27 : entry false policyP463k16h16 16 16 102574 96282 4 4473290561 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_28 : entry false policyP463k16h16 16 16 96282 90605 5 4473250647 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_29 : entry false policyP463k16h16 16 16 90605 85713 5 4473213501 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_30 : entry false policyP463k16h16 16 16 85713 82022 5 4673180745 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_31 : entry false policyP463k16h16 16 16 82022 79382 5 4673155253 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_32 : entry false policyP463k16h16 16 16 79382 77081 5 4693136687 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_33 : entry false policyP463k16h16 16 16 77081 75288 5 4493120033 0 62500 = true := by
  decide +kernel

private theorem partP463k16h16_35 : entry false policyP463k16h16 16 16 75288 71772 5 4493107041 0 31250 = true := by
  decide +kernel

private theorem partP463k16h16_36 : entry false policyP463k16h16 16 16 71772 68992 5 4493081105 0 31250 = true := by
  decide +kernel

private theorem partP463k16h16_37 : entry false policyP463k16h16 16 16 68992 65424 4 754121809774 0 31250 = true := by
  decide +kernel

private theorem partP463k16h16_38 : entry false policyP463k16h16 16 16 65424 60276 4 769103797228 0 31250 = true := by
  decide +kernel

private theorem partP463k16h16_39 : entry false policyP463k16h16 16 16 60276 52908 4 790933777980 0 31250 = true := by
  decide +kernel

private theorem partP463k16h16_40 : entry false policyP463k16h16 16 16 52908 42420 4 822625747694 0 31250 = true := by
  decide +kernel

private theorem partP463k16h16_41 : entry false policyP463k16h16 16 16 42420 27516 4 868701697546 0 31250 = true := by
  decide +kernel

private theorem partP463k16h16_42 : entry false policyP463k16h16 16 16 27516 3251 4 668518 0 31250 = true := by
  decide +kernel

private theorem partP463k16h16_43 : entry false policyP463k16h16 16 16 3251 0 2 233072 0 31250 = true := by
  decide +kernel

private theorem chainP463k16h16_41 : ChainAt false policyP463k16h16 16 16 42420 0 31250 :=
  ChainAt.cons partP463k16h16_41 (ChainAt.cons partP463k16h16_42 (ChainAt.endAt partP463k16h16_43))

private theorem partP463k16h16_44 : entry false policyP463k16h16 16 16 75288 69568 5 4695051233 31250 62500 = true := by
  decide +kernel

private theorem partP463k16h16_45 : entry false policyP463k16h16 16 16 69568 65608 5 4695003321 31250 62500 = true := by
  decide +kernel

private theorem partP463k16h16_46 : entry false policyP463k16h16 16 16 65608 62974 5 4694968653 31250 62500 = true := by
  decide +kernel

private theorem partP463k16h16_47 : entry false policyP463k16h16 16 16 62974 59793 4 660247600382 31250 62500 = true := by
  decide +kernel

private theorem partP463k16h16_48 : entry false policyP463k16h16 16 16 59793 55328 4 673527583994 31250 62500 = true := by
  decide +kernel

private theorem partP463k16h16_49 : entry false policyP463k16h16 16 16 55328 49171 4 692323559294 31250 62500 = true := by
  decide +kernel

private theorem partP463k16h16_50 : entry false policyP463k16h16 16 16 49171 40508 4 718551521334 31250 62500 = true := by
  decide +kernel

private theorem partP463k16h16_51 : entry false policyP463k16h16 16 16 40508 26995 4 701562 31250 62500 = true := by
  decide +kernel

private theorem partP463k16h16_52 : entry false policyP463k16h16 16 16 26995 2521 4 498576 31250 62500 = true := by
  decide +kernel

private theorem chainP463k16h16_53 : ChainAt false policyP463k16h16 16 16 2521 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 2521) < 31250)

private theorem chainP463k16h16_50 : ChainAt false policyP463k16h16 16 16 49171 31250 62500 :=
  ChainAt.cons partP463k16h16_50 (ChainAt.cons partP463k16h16_51 (ChainAt.cons partP463k16h16_52 (chainP463k16h16_53)))

private theorem chainP463k16h16_34 : ChainAt false policyP463k16h16 16 16 75288 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP463k16h16_35 (ChainAt.cons partP463k16h16_36 (ChainAt.cons partP463k16h16_37 (ChainAt.cons partP463k16h16_38 (ChainAt.cons partP463k16h16_39 (ChainAt.cons partP463k16h16_40 (chainP463k16h16_41))))))) (ChainAt.cons partP463k16h16_44 (ChainAt.cons partP463k16h16_45 (ChainAt.cons partP463k16h16_46 (ChainAt.cons partP463k16h16_47 (ChainAt.cons partP463k16h16_48 (ChainAt.cons partP463k16h16_49 (chainP463k16h16_50)))))))

private theorem chainP463k16h16_27 : ChainAt false policyP463k16h16 16 16 102574 0 62500 :=
  ChainAt.cons partP463k16h16_27 (ChainAt.cons partP463k16h16_28 (ChainAt.cons partP463k16h16_29 (ChainAt.cons partP463k16h16_30 (ChainAt.cons partP463k16h16_31 (ChainAt.cons partP463k16h16_32 (ChainAt.cons partP463k16h16_33 (chainP463k16h16_34)))))))

private theorem partP463k16h16_54 : entry false policyP463k16h16 16 16 131346 114531 4 4853406531 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_55 : entry false policyP463k16h16 16 16 114531 102615 4 4673295761 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_56 : entry false policyP463k16h16 16 16 102615 94377 5 4673210529 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_57 : entry false policyP463k16h16 16 16 94377 87461 5 4673147421 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_58 : entry false policyP463k16h16 16 16 87461 81307 5 4875091433 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_59 : entry false policyP463k16h16 16 16 81307 76977 5 4875038501 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_60 : entry false policyP463k16h16 16 16 76977 73192 5 4894999337 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_61 : entry false policyP463k16h16 16 16 73192 70514 5 4894963567 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_62 : entry false policyP463k16h16 16 16 70514 68858 5 4894937299 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_63 : entry false policyP463k16h16 16 16 68858 67574 5 4894920615 62500 125000 = true := by
  decide +kernel

private theorem partP463k16h16_65 : entry false policyP463k16h16 16 16 67574 62851 5 4694907231 62500 93750 = true := by
  decide +kernel

private theorem partP463k16h16_66 : entry false policyP463k16h16 16 16 62851 59563 5 4694856667 62500 93750 = true := by
  decide +kernel

private theorem partP463k16h16_67 : entry false policyP463k16h16 16 16 59563 57308 5 4694819263 62500 93750 = true := by
  decide +kernel

private theorem partP463k16h16_68 : entry false policyP463k16h16 16 16 57308 54677 5 516561304248 62500 93750 = true := by
  decide +kernel

private theorem partP463k16h16_69 : entry false policyP463k16h16 16 16 54677 51139 5 527201282066 62500 93750 = true := by
  decide +kernel

private theorem partP463k16h16_70 : entry false policyP463k16h16 16 16 51139 45622 4 707798 62500 93750 = true := by
  decide +kernel

private theorem partP463k16h16_71 : entry false policyP463k16h16 16 16 45622 36420 4 625558 62500 93750 = true := by
  decide +kernel

private theorem partP463k16h16_72 : entry false policyP463k16h16 16 16 36420 17460 4 443602 62500 93750 = true := by
  decide +kernel

private theorem chainP463k16h16_73 : ChainAt false policyP463k16h16 16 16 17460 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 17460) < 62500)

private theorem chainP463k16h16_71 : ChainAt false policyP463k16h16 16 16 45622 62500 93750 :=
  ChainAt.cons partP463k16h16_71 (ChainAt.cons partP463k16h16_72 (chainP463k16h16_73))

private theorem partP463k16h16_74 : entry false policyP463k16h16 16 16 67574 61124 5 4894802657 93750 125000 = true := by
  decide +kernel

private theorem partP463k16h16_75 : entry false policyP463k16h16 16 16 61124 56146 5 4894710367 93750 125000 = true := by
  decide +kernel

private theorem partP463k16h16_76 : entry false policyP463k16h16 16 16 56146 51949 5 620860 93750 125000 = true := by
  decide +kernel

private theorem partP463k16h16_77 : entry false policyP463k16h16 16 16 51949 43244 5 533588 93750 125000 = true := by
  decide +kernel

private theorem chainP463k16h16_78 : ChainAt false policyP463k16h16 16 16 43244 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 43244) < 93750)

private theorem chainP463k16h16_64 : ChainAt false policyP463k16h16 16 16 67574 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP463k16h16_65 (ChainAt.cons partP463k16h16_66 (ChainAt.cons partP463k16h16_67 (ChainAt.cons partP463k16h16_68 (ChainAt.cons partP463k16h16_69 (ChainAt.cons partP463k16h16_70 (chainP463k16h16_71))))))) (ChainAt.cons partP463k16h16_74 (ChainAt.cons partP463k16h16_75 (ChainAt.cons partP463k16h16_76 (ChainAt.cons partP463k16h16_77 (chainP463k16h16_78)))))

private theorem chainP463k16h16_57 : ChainAt false policyP463k16h16 16 16 94377 62500 125000 :=
  ChainAt.cons partP463k16h16_57 (ChainAt.cons partP463k16h16_58 (ChainAt.cons partP463k16h16_59 (ChainAt.cons partP463k16h16_60 (ChainAt.cons partP463k16h16_61 (ChainAt.cons partP463k16h16_62 (ChainAt.cons partP463k16h16_63 (chainP463k16h16_64)))))))

private theorem chainP463k16h16_23 : ChainAt false policyP463k16h16 16 16 131346 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP463k16h16_24 (ChainAt.cons partP463k16h16_25 (ChainAt.cons partP463k16h16_26 (chainP463k16h16_27)))) (ChainAt.cons partP463k16h16_54 (ChainAt.cons partP463k16h16_55 (ChainAt.cons partP463k16h16_56 (chainP463k16h16_57))))

private theorem chainP463k16h16_13 : ChainAt false policyP463k16h16 16 16 189908 0 125000 :=
  ChainAt.cons partP463k16h16_13 (ChainAt.cons partP463k16h16_14 (ChainAt.cons partP463k16h16_15 (ChainAt.cons partP463k16h16_16 (ChainAt.cons partP463k16h16_17 (ChainAt.cons partP463k16h16_18 (ChainAt.cons partP463k16h16_19 (ChainAt.cons partP463k16h16_20 (ChainAt.cons partP463k16h16_21 (ChainAt.cons partP463k16h16_22 (chainP463k16h16_23))))))))))

private theorem partP463k16h16_79 : entry false policyP463k16h16 16 16 189908 171716 4 5051709545 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_80 : entry false policyP463k16h16 16 16 171716 156017 4 4851605199 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_81 : entry false policyP463k16h16 16 16 156017 143766 4 4851508359 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_82 : entry false policyP463k16h16 16 16 143766 128138 4 4851427223 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_83 : entry false policyP463k16h16 16 16 128138 116375 4 5053314903 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_84 : entry false policyP463k16h16 16 16 116375 107851 4 5055221565 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_85 : entry false policyP463k16h16 16 16 107851 101772 4 5075147835 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_86 : entry false policyP463k16h16 16 16 101772 96079 5 5075091251 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_87 : entry false policyP463k16h16 16 16 96079 89868 5 5075034521 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_88 : entry false policyP463k16h16 16 16 89868 82388 5 5074967457 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_89 : entry false policyP463k16h16 16 16 82388 74665 5 5074877091 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_90 : entry false policyP463k16h16 16 16 74665 65814 5 5094767185 125000 250000 = true := by
  decide +kernel

private theorem partP463k16h16_91 : entry false policyP463k16h16 16 16 65814 55314 5 4896599787 125000 250000 = true := by
  decide +kernel

private theorem chainP463k16h16_92 : ChainAt false policyP463k16h16 16 16 55314 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55314) < 125000)

private theorem chainP463k16h16_79 : ChainAt false policyP463k16h16 16 16 189908 125000 250000 :=
  ChainAt.cons partP463k16h16_79 (ChainAt.cons partP463k16h16_80 (ChainAt.cons partP463k16h16_81 (ChainAt.cons partP463k16h16_82 (ChainAt.cons partP463k16h16_83 (ChainAt.cons partP463k16h16_84 (ChainAt.cons partP463k16h16_85 (ChainAt.cons partP463k16h16_86 (ChainAt.cons partP463k16h16_87 (ChainAt.cons partP463k16h16_88 (ChainAt.cons partP463k16h16_89 (ChainAt.cons partP463k16h16_90 (ChainAt.cons partP463k16h16_91 (chainP463k16h16_92)))))))))))))

private theorem chainP463k16h16_12 : ChainAt false policyP463k16h16 16 16 189908 0 250000 :=
  ChainAt.split (mid:=125000) (chainP463k16h16_13) (chainP463k16h16_79)

private theorem partP463k16h16_93 : entry false policyP463k16h16 16 16 227746 203561 4 1881205 250000 500000 = true := by
  decide +kernel

private theorem partP463k16h16_94 : entry false policyP463k16h16 16 16 203561 185265 4 5451738041 250000 500000 = true := by
  decide +kernel

private theorem partP463k16h16_95 : entry false policyP463k16h16 16 16 185265 174569 4 5251612177 250000 500000 = true := by
  decide +kernel

private theorem partP463k16h16_96 : entry false policyP463k16h16 16 16 174569 160234 4 1526327 250000 500000 = true := by
  decide +kernel

private theorem partP463k16h16_97 : entry false policyP463k16h16 16 16 160234 143411 4 1407079 250000 500000 = true := by
  decide +kernel

private theorem partP463k16h16_98 : entry false policyP463k16h16 16 16 143411 126590 4 1242955 250000 500000 = true := by
  decide +kernel

private theorem partP463k16h16_99 : entry false policyP463k16h16 16 16 126590 108497 4 1029825 250000 500000 = true := by
  decide +kernel

private theorem chainP463k16h16_100 : ChainAt false policyP463k16h16 16 16 108497 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 108497) < 250000)

private theorem chainP463k16h16_5 : ChainAt false policyP463k16h16 16 16 227746 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP463k16h16_6 (ChainAt.cons partP463k16h16_7 (ChainAt.cons partP463k16h16_8 (ChainAt.cons partP463k16h16_9 (ChainAt.cons partP463k16h16_10 (ChainAt.cons partP463k16h16_11 (chainP463k16h16_12))))))) (ChainAt.cons partP463k16h16_93 (ChainAt.cons partP463k16h16_94 (ChainAt.cons partP463k16h16_95 (ChainAt.cons partP463k16h16_96 (ChainAt.cons partP463k16h16_97 (ChainAt.cons partP463k16h16_98 (ChainAt.cons partP463k16h16_99 (chainP463k16h16_100))))))))

private theorem partP463k16h16_101 : entry false policyP463k16h16 16 16 254000 218956 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP463k16h16_102 : entry false policyP463k16h16 16 16 218956 178645 4 1714435 500000 1000000 = true := by
  decide +kernel

private theorem chainP463k16h16_103 : ChainAt false policyP463k16h16 16 16 178645 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 178645) < 500000)

private theorem chainP463k16h16_0 : ChainAt false policyP463k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP463k16h16_1 (ChainAt.cons partP463k16h16_2 (ChainAt.cons partP463k16h16_3 (ChainAt.cons partP463k16h16_4 (chainP463k16h16_5))))) (ChainAt.cons partP463k16h16_101 (ChainAt.cons partP463k16h16_102 (chainP463k16h16_103)))

private theorem coverP463k16h16 : Covers false policyP463k16h16 16 16 :=
  chainP463k16h16_0

theorem rangeP463k16h16 : Section false 463 474 16 16 :=
  section_of (N:=463) (M:=474) (k:=16) (H:=16) (p:=12128) (u:=99729) (P:=31231) coverP463k16h16 tollP463k16h16 gainP463k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
