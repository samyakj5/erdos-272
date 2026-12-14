module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 463 to 474, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL463k15h15 : Mid.Policy := ⟨463, 474, 36, 15, 11822, 102776, false⟩

private theorem gainL463k15h15 : WorstPoint.Gram.checkGain true 14 33259 463 12 = true := by
  decide +kernel

private theorem tollL463k15h15 : WorstPoint.crestToll policyL463k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL463k15h15_1 : entry false policyL463k15h15 15 15 254000 244352 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL463k15h15_2 : entry false policyL463k15h15 15 15 244352 242489 3 1982281 0 500000 = true := by
  decide +kernel

private theorem partL463k15h15_4 : entry false policyL463k15h15 15 15 242489 222244 3 5451980179 0 250000 = true := by
  decide +kernel

private theorem partL463k15h15_5 : entry false policyL463k15h15 15 15 222244 209567 3 5251895963 0 250000 = true := by
  decide +kernel

private theorem partL463k15h15_6 : entry false policyL463k15h15 15 15 209567 203592 3 5251841391 0 250000 = true := by
  decide +kernel

private theorem partL463k15h15_7 : entry false policyL463k15h15 15 15 203592 199641 3 5051814899 0 250000 = true := by
  decide +kernel

private theorem partL463k15h15_8 : entry false policyL463k15h15 15 15 199641 197198 4 5051797301 0 250000 = true := by
  decide +kernel

private theorem partL463k15h15_10 : entry false policyL463k15h15 15 15 197198 184813 4 4851786131 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_11 : entry false policyL463k15h15 15 15 184813 175067 4 4651729247 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_12 : entry false policyL463k15h15 15 15 175067 166713 4 4651683293 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_13 : entry false policyL463k15h15 15 15 166713 160271 4 4451642673 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_14 : entry false policyL463k15h15 15 15 160271 154128 4 4451610807 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_15 : entry false policyL463k15h15 15 15 154128 149135 4 4451579817 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_16 : entry false policyL463k15h15 15 15 149135 144316 4 4451554173 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_17 : entry false policyL463k15h15 15 15 144316 140972 4 4451529009 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_18 : entry false policyL463k15h15 15 15 140972 137828 4 4451511301 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_19 : entry false policyL463k15h15 15 15 137828 136066 4 4451494459 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_20 : entry false policyL463k15h15 15 15 136066 133489 4 4251484737 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_21 : entry false policyL463k15h15 15 15 133489 132085 4 4251470697 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_22 : entry false policyL463k15h15 15 15 132085 130761 4 4251462993 0 125000 = true := by
  decide +kernel

private theorem partL463k15h15_24 : entry false policyL463k15h15 15 15 130761 119500 4 4251455687 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_25 : entry false policyL463k15h15 15 15 119500 107323 4 4451392203 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_26 : entry false policyL463k15h15 15 15 107323 96384 4 4473319881 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_27 : entry false policyL463k15h15 15 15 96384 88400 4 4271251103 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_28 : entry false policyL463k15h15 15 15 88400 82183 4 4273198559 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_29 : entry false policyL463k15h15 15 15 82183 77788 4 4273155977 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_30 : entry false policyL463k15h15 15 15 77788 74136 5 4273124895 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_31 : entry false policyL463k15h15 15 15 74136 71493 5 4273098391 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_32 : entry false policyL463k15h15 15 15 71493 69300 5 4273078801 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_33 : entry false policyL463k15h15 15 15 69300 67554 5 4293062289 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_34 : entry false policyL463k15h15 15 15 67554 66038 5 4493049141 0 62500 = true := by
  decide +kernel

private theorem partL463k15h15_36 : entry false policyL463k15h15 15 15 66038 61559 5 4293037209 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_37 : entry false policyL463k15h15 15 15 61559 57944 5 4293001737 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_38 : entry false policyL463k15h15 15 15 57944 55542 5 4294972159 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_39 : entry false policyL463k15h15 15 15 55542 53463 5 4294951991 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_40 : entry false policyL463k15h15 15 15 53463 51197 4 825529755412 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_41 : entry false policyL463k15h15 15 15 51197 47665 4 835401745472 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_42 : entry false policyL463k15h15 15 15 47665 41981 4 850897729190 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_43 : entry false policyL463k15h15 15 15 41981 32966 4 876115700686 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_44 : entry false policyL463k15h15 15 15 32966 17264 4 731262 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_45 : entry false policyL463k15h15 15 15 17264 77 2 530572 0 31250 = true := by
  decide +kernel

private theorem partL463k15h15_46 : entry false policyL463k15h15 15 15 77 0 2 40100 0 31250 = true := by
  decide +kernel

private theorem chainL463k15h15_41 : ChainAt false policyL463k15h15 15 15 51197 0 31250 :=
  ChainAt.cons partL463k15h15_41 (ChainAt.cons partL463k15h15_42 (ChainAt.cons partL463k15h15_43 (ChainAt.cons partL463k15h15_44 (ChainAt.cons partL463k15h15_45 (ChainAt.endAt partL463k15h15_46)))))

private theorem partL463k15h15_47 : entry false policyL463k15h15 15 15 66038 59884 5 4494972281 31250 62500 = true := by
  decide +kernel

private theorem partL463k15h15_48 : entry false policyL463k15h15 15 15 59884 54819 5 4494915827 31250 62500 = true := by
  decide +kernel

private theorem partL463k15h15_49 : entry false policyL463k15h15 15 15 54819 51140 5 4494866357 31250 62500 = true := by
  decide +kernel

private theorem partL463k15h15_50 : entry false policyL463k15h15 15 15 51140 48357 5 4494828399 31250 62500 = true := by
  decide +kernel

private theorem partL463k15h15_51 : entry false policyL463k15h15 15 15 48357 44428 4 727315521188 31250 62500 = true := by
  decide +kernel

private theorem partL463k15h15_52 : entry false policyL463k15h15 15 15 44428 38164 4 749230 31250 62500 = true := by
  decide +kernel

private theorem partL463k15h15_53 : entry false policyL463k15h15 15 15 38164 25925 4 671264 31250 62500 = true := by
  decide +kernel

private theorem partL463k15h15_54 : entry false policyL463k15h15 15 15 25925 734 4 478240 31250 62500 = true := by
  decide +kernel

private theorem chainL463k15h15_55 : ChainAt false policyL463k15h15 15 15 734 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 734) < 31250)

private theorem chainL463k15h15_52 : ChainAt false policyL463k15h15 15 15 44428 31250 62500 :=
  ChainAt.cons partL463k15h15_52 (ChainAt.cons partL463k15h15_53 (ChainAt.cons partL463k15h15_54 (chainL463k15h15_55)))

private theorem chainL463k15h15_35 : ChainAt false policyL463k15h15 15 15 66038 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL463k15h15_36 (ChainAt.cons partL463k15h15_37 (ChainAt.cons partL463k15h15_38 (ChainAt.cons partL463k15h15_39 (ChainAt.cons partL463k15h15_40 (chainL463k15h15_41)))))) (ChainAt.cons partL463k15h15_47 (ChainAt.cons partL463k15h15_48 (ChainAt.cons partL463k15h15_49 (ChainAt.cons partL463k15h15_50 (ChainAt.cons partL463k15h15_51 (chainL463k15h15_52))))))

private theorem chainL463k15h15_27 : ChainAt false policyL463k15h15 15 15 96384 0 62500 :=
  ChainAt.cons partL463k15h15_27 (ChainAt.cons partL463k15h15_28 (ChainAt.cons partL463k15h15_29 (ChainAt.cons partL463k15h15_30 (ChainAt.cons partL463k15h15_31 (ChainAt.cons partL463k15h15_32 (ChainAt.cons partL463k15h15_33 (ChainAt.cons partL463k15h15_34 (chainL463k15h15_35))))))))

private theorem partL463k15h15_56 : entry false policyL463k15h15 15 15 130761 112213 4 4451402443 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_57 : entry false policyL463k15h15 15 15 112213 98214 4 4653279657 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_58 : entry false policyL463k15h15 15 15 98214 87775 4 4673177291 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_59 : entry false policyL463k15h15 15 15 87775 80080 4 4673093853 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_60 : entry false policyL463k15h15 15 15 80080 74564 5 4673027369 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_61 : entry false policyL463k15h15 15 15 74564 69738 5 4674976489 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_62 : entry false policyL463k15h15 15 15 69738 65906 5 4674929303 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_63 : entry false policyL463k15h15 15 15 65906 62397 5 4694889759 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_64 : entry false policyL463k15h15 15 15 62397 59499 5 4694851617 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_65 : entry false policyL463k15h15 15 15 59499 57163 5 4694818515 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_66 : entry false policyL463k15h15 15 15 57163 55017 5 4694790617 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_67 : entry false policyL463k15h15 15 15 55017 53004 5 4694763899 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_68 : entry false policyL463k15h15 15 15 53004 50467 5 4694737763 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_69 : entry false policyL463k15h15 15 15 50467 47971 5 4694703113 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_70 : entry false policyL463k15h15 15 15 47971 44173 4 662130 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_71 : entry false policyL463k15h15 15 15 44173 36042 4 601586 62500 125000 = true := by
  decide +kernel

private theorem partL463k15h15_72 : entry false policyL463k15h15 15 15 36042 18006 4 433806 62500 125000 = true := by
  decide +kernel

private theorem chainL463k15h15_73 : ChainAt false policyL463k15h15 15 15 18006 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 18006) < 62500)

private theorem chainL463k15h15_59 : ChainAt false policyL463k15h15 15 15 87775 62500 125000 :=
  ChainAt.cons partL463k15h15_59 (ChainAt.cons partL463k15h15_60 (ChainAt.cons partL463k15h15_61 (ChainAt.cons partL463k15h15_62 (ChainAt.cons partL463k15h15_63 (ChainAt.cons partL463k15h15_64 (ChainAt.cons partL463k15h15_65 (ChainAt.cons partL463k15h15_66 (ChainAt.cons partL463k15h15_67 (ChainAt.cons partL463k15h15_68 (ChainAt.cons partL463k15h15_69 (ChainAt.cons partL463k15h15_70 (ChainAt.cons partL463k15h15_71 (ChainAt.cons partL463k15h15_72 (chainL463k15h15_73))))))))))))))

private theorem chainL463k15h15_23 : ChainAt false policyL463k15h15 15 15 130761 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL463k15h15_24 (ChainAt.cons partL463k15h15_25 (ChainAt.cons partL463k15h15_26 (chainL463k15h15_27)))) (ChainAt.cons partL463k15h15_56 (ChainAt.cons partL463k15h15_57 (ChainAt.cons partL463k15h15_58 (chainL463k15h15_59))))

private theorem chainL463k15h15_13 : ChainAt false policyL463k15h15 15 15 166713 0 125000 :=
  ChainAt.cons partL463k15h15_13 (ChainAt.cons partL463k15h15_14 (ChainAt.cons partL463k15h15_15 (ChainAt.cons partL463k15h15_16 (ChainAt.cons partL463k15h15_17 (ChainAt.cons partL463k15h15_18 (ChainAt.cons partL463k15h15_19 (ChainAt.cons partL463k15h15_20 (ChainAt.cons partL463k15h15_21 (ChainAt.cons partL463k15h15_22 (chainL463k15h15_23))))))))))

private theorem partL463k15h15_74 : entry false policyL463k15h15 15 15 197198 180223 4 5051749235 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_75 : entry false policyL463k15h15 15 15 180223 164661 4 4651654667 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_76 : entry false policyL463k15h15 15 15 164661 152329 4 4651562371 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_77 : entry false policyL463k15h15 15 15 152329 138362 4 4651484301 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_78 : entry false policyL463k15h15 15 15 138362 123714 4 4651389383 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_79 : entry false policyL463k15h15 15 15 123714 111496 4 4651280399 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_80 : entry false policyL463k15h15 15 15 111496 101713 4 4853179873 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_81 : entry false policyL463k15h15 15 15 101713 92261 4 4853090461 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_82 : entry false policyL463k15h15 15 15 92261 83152 4 4874993821 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_83 : entry false policyL463k15h15 15 15 83152 73705 5 4674886519 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_84 : entry false policyL463k15h15 15 15 73705 61594 5 4874751587 125000 250000 = true := by
  decide +kernel

private theorem partL463k15h15_85 : entry false policyL463k15h15 15 15 61594 44059 5 4896478997 125000 250000 = true := by
  decide +kernel

private theorem chainL463k15h15_86 : ChainAt false policyL463k15h15 15 15 44059 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 44059) < 125000)

private theorem chainL463k15h15_77 : ChainAt false policyL463k15h15 15 15 152329 125000 250000 :=
  ChainAt.cons partL463k15h15_77 (ChainAt.cons partL463k15h15_78 (ChainAt.cons partL463k15h15_79 (ChainAt.cons partL463k15h15_80 (ChainAt.cons partL463k15h15_81 (ChainAt.cons partL463k15h15_82 (ChainAt.cons partL463k15h15_83 (ChainAt.cons partL463k15h15_84 (ChainAt.cons partL463k15h15_85 (chainL463k15h15_86)))))))))

private theorem chainL463k15h15_9 : ChainAt false policyL463k15h15 15 15 197198 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL463k15h15_10 (ChainAt.cons partL463k15h15_11 (ChainAt.cons partL463k15h15_12 (chainL463k15h15_13)))) (ChainAt.cons partL463k15h15_74 (ChainAt.cons partL463k15h15_75 (ChainAt.cons partL463k15h15_76 (chainL463k15h15_77))))

private theorem partL463k15h15_87 : entry false policyL463k15h15 15 15 242489 217073 3 1964393 250000 500000 = true := by
  decide +kernel

private theorem partL463k15h15_88 : entry false policyL463k15h15 15 15 217073 197657 3 5451823147 250000 500000 = true := by
  decide +kernel

private theorem partL463k15h15_89 : entry false policyL463k15h15 15 15 197657 185340 4 5251698743 250000 500000 = true := by
  decide +kernel

private theorem partL463k15h15_90 : entry false policyL463k15h15 15 15 185340 177601 4 5051612521 250000 500000 = true := by
  decide +kernel

private theorem partL463k15h15_91 : entry false policyL463k15h15 15 15 177601 161152 4 4851554657 250000 500000 = true := by
  decide +kernel

private theorem partL463k15h15_92 : entry false policyL463k15h15 15 15 161152 146075 4 1415185 250000 500000 = true := by
  decide +kernel

private theorem partL463k15h15_93 : entry false policyL463k15h15 15 15 146075 129201 4 1271291 250000 500000 = true := by
  decide +kernel

private theorem partL463k15h15_94 : entry false policyL463k15h15 15 15 129201 109226 4 1068221 250000 500000 = true := by
  decide +kernel

private theorem chainL463k15h15_95 : ChainAt false policyL463k15h15 15 15 109226 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 109226) < 250000)

private theorem chainL463k15h15_3 : ChainAt false policyL463k15h15 15 15 242489 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL463k15h15_4 (ChainAt.cons partL463k15h15_5 (ChainAt.cons partL463k15h15_6 (ChainAt.cons partL463k15h15_7 (ChainAt.cons partL463k15h15_8 (chainL463k15h15_9)))))) (ChainAt.cons partL463k15h15_87 (ChainAt.cons partL463k15h15_88 (ChainAt.cons partL463k15h15_89 (ChainAt.cons partL463k15h15_90 (ChainAt.cons partL463k15h15_91 (ChainAt.cons partL463k15h15_92 (ChainAt.cons partL463k15h15_93 (ChainAt.cons partL463k15h15_94 (chainL463k15h15_95)))))))))

private theorem partL463k15h15_96 : entry false policyL463k15h15 15 15 254000 222693 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL463k15h15_97 : entry false policyL463k15h15 15 15 222693 182672 4 1755393 500000 1000000 = true := by
  decide +kernel

private theorem chainL463k15h15_98 : ChainAt false policyL463k15h15 15 15 182672 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 182672) < 500000)

private theorem chainL463k15h15_0 : ChainAt false policyL463k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL463k15h15_1 (ChainAt.cons partL463k15h15_2 (chainL463k15h15_3))) (ChainAt.cons partL463k15h15_96 (ChainAt.cons partL463k15h15_97 (chainL463k15h15_98)))

private theorem coverL463k15h15 : Covers false policyL463k15h15 15 15 :=
  chainL463k15h15_0

theorem rangeL463k15h15 : Section 463 474 15 15 :=
  section_of (N:=463) (M:=474) (k:=15) (H:=15) (p:=11822) (u:=102776) (P:=33259) coverL463k15h15 tollL463k15h15 gainL463k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
