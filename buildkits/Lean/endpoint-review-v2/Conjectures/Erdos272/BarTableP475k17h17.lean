module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 475 to 487, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP475k17h17 : Mid.Policy := ⟨475, 487, 36, 17, 12439, 100205, false⟩

private theorem gainP475k17h17 : WorstPoint.Gram.checkGain false 17 32872 475 13 = true := by
  decide +kernel

private theorem tollP475k17h17 : WorstPoint.crestToll policyP475k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP475k17h17_1 : entry false policyP475k17h17 17 17 254000 239230 4 1999 0 500000 = true := by
  decide +kernel

private theorem partP475k17h17_2 : entry false policyP475k17h17 17 17 239230 232332 4 6255967701 0 500000 = true := by
  decide +kernel

private theorem partP475k17h17_3 : entry false policyP475k17h17 17 17 232332 230108 4 6255939289 0 500000 = true := by
  decide +kernel

private theorem partP475k17h17_4 : entry false policyP475k17h17 17 17 230108 225114 4 6255930039 0 500000 = true := by
  decide +kernel

private theorem partP475k17h17_5 : entry false policyP475k17h17 17 17 225114 223483 4 6051908899 0 500000 = true := by
  decide +kernel

private theorem partP475k17h17_6 : entry false policyP475k17h17 17 17 223483 221217 4 6053902013 0 500000 = true := by
  decide +kernel

private theorem partP475k17h17_8 : entry false policyP475k17h17 17 17 221217 206166 4 5653892003 0 250000 = true := by
  decide +kernel

private theorem partP475k17h17_9 : entry false policyP475k17h17 17 17 206166 198841 4 5451826673 0 250000 = true := by
  decide +kernel

private theorem partP475k17h17_10 : entry false policyP475k17h17 17 17 198841 193634 4 5451794115 0 250000 = true := by
  decide +kernel

private theorem partP475k17h17_11 : entry false policyP475k17h17 17 17 193634 191529 4 5451770607 0 250000 = true := by
  decide +kernel

private theorem partP475k17h17_12 : entry false policyP475k17h17 17 17 191529 190032 4 5451761013 0 250000 = true := by
  decide +kernel

private theorem partP475k17h17_14 : entry false policyP475k17h17 17 17 190032 177902 4 5251753959 0 125000 = true := by
  decide +kernel

private theorem partP475k17h17_15 : entry false policyP475k17h17 17 17 177902 166401 4 5053697191 0 125000 = true := by
  decide +kernel

private theorem partP475k17h17_16 : entry false policyP475k17h17 17 17 166401 158293 4 4851641543 0 125000 = true := by
  decide +kernel

private theorem partP475k17h17_17 : entry false policyP475k17h17 17 17 158293 152773 4 4851601295 0 125000 = true := by
  decide +kernel

private theorem partP475k17h17_18 : entry false policyP475k17h17 17 17 152773 147771 4 4851573299 0 125000 = true := by
  decide +kernel

private theorem partP475k17h17_19 : entry false policyP475k17h17 17 17 147771 143891 4 4853547493 0 125000 = true := by
  decide +kernel

private theorem partP475k17h17_20 : entry false policyP475k17h17 17 17 143891 141526 4 4853527173 0 125000 = true := by
  decide +kernel

private theorem partP475k17h17_21 : entry false policyP475k17h17 17 17 141526 139522 4 4853514651 0 125000 = true := by
  decide +kernel

private theorem partP475k17h17_23 : entry false policyP475k17h17 17 17 139522 130317 4 4651503757 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_24 : entry false policyP475k17h17 17 17 130317 123484 4 4653453631 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_25 : entry false policyP475k17h17 17 17 123484 117195 5 4673415285 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_26 : entry false policyP475k17h17 17 17 117195 110394 5 4673379025 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_27 : entry false policyP475k17h17 17 17 110394 104011 5 4673338697 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_28 : entry false policyP475k17h17 17 17 104011 98812 5 4673299703 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_29 : entry false policyP475k17h17 17 17 98812 94504 5 4875267251 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_30 : entry false policyP475k17h17 17 17 94504 91133 5 4875239537 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_31 : entry false policyP475k17h17 17 17 91133 88833 5 4875217405 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_32 : entry false policyP475k17h17 17 17 88833 86692 5 618687815882 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_33 : entry false policyP475k17h17 17 17 86692 83836 5 627069809810 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_34 : entry false policyP475k17h17 17 17 83836 80153 5 638301801478 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_35 : entry false policyP475k17h17 17 17 80153 75157 5 652879790332 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_36 : entry false policyP475k17h17 17 17 75157 68744 5 672825774416 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_37 : entry false policyP475k17h17 17 17 68744 60566 5 698725752488 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_38 : entry false policyP475k17h17 17 17 60566 50424 5 732255721662 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_39 : entry false policyP475k17h17 17 17 50424 36020 5 903212 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_40 : entry false policyP475k17h17 17 17 36020 14544 4 764158 0 62500 = true := by
  decide +kernel

private theorem partP475k17h17_41 : entry false policyP475k17h17 17 17 14544 0 2 487396 0 62500 = true := by
  decide +kernel

private theorem chainP475k17h17_27 : ChainAt false policyP475k17h17 17 17 110394 0 62500 :=
  ChainAt.cons partP475k17h17_27 (ChainAt.cons partP475k17h17_28 (ChainAt.cons partP475k17h17_29 (ChainAt.cons partP475k17h17_30 (ChainAt.cons partP475k17h17_31 (ChainAt.cons partP475k17h17_32 (ChainAt.cons partP475k17h17_33 (ChainAt.cons partP475k17h17_34 (ChainAt.cons partP475k17h17_35 (ChainAt.cons partP475k17h17_36 (ChainAt.cons partP475k17h17_37 (ChainAt.cons partP475k17h17_38 (ChainAt.cons partP475k17h17_39 (ChainAt.cons partP475k17h17_40 (ChainAt.endAt partP475k17h17_41))))))))))))))

private theorem partP475k17h17_42 : entry false policyP475k17h17 17 17 139522 125500 4 4853456965 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_43 : entry false policyP475k17h17 17 17 125500 113074 5 4873369227 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_44 : entry false policyP475k17h17 17 17 113074 103150 5 4873285877 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_45 : entry false policyP475k17h17 17 17 103150 95789 5 5075214903 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_46 : entry false policyP475k17h17 17 17 95789 89843 5 5075158917 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_47 : entry false policyP475k17h17 17 17 89843 85345 5 5075111351 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_48 : entry false policyP475k17h17 17 17 85345 82382 5 5095073789 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_49 : entry false policyP475k17h17 17 17 82382 80518 5 4895047987 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_50 : entry false policyP475k17h17 17 17 80518 79218 5 5095031707 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_51 : entry false policyP475k17h17 17 17 79218 77964 5 424075439012 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_52 : entry false policyP475k17h17 17 17 77964 76462 5 428913432440 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_53 : entry false policyP475k17h17 17 17 76462 74655 5 434723424384 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_54 : entry false policyP475k17h17 17 17 74655 72150 5 972678 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_55 : entry false policyP475k17h17 17 17 72150 68553 5 948552 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_56 : entry false policyP475k17h17 17 17 68553 63431 5 912608 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_57 : entry false policyP475k17h17 17 17 63431 56047 5 858370 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_58 : entry false policyP475k17h17 17 17 56047 44852 5 772166 62500 125000 = true := by
  decide +kernel

private theorem partP475k17h17_59 : entry false policyP475k17h17 17 17 44852 24636 5 612968 62500 125000 = true := by
  decide +kernel

private theorem chainP475k17h17_60 : ChainAt false policyP475k17h17 17 17 24636 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 24636) < 62500)

private theorem chainP475k17h17_46 : ChainAt false policyP475k17h17 17 17 95789 62500 125000 :=
  ChainAt.cons partP475k17h17_46 (ChainAt.cons partP475k17h17_47 (ChainAt.cons partP475k17h17_48 (ChainAt.cons partP475k17h17_49 (ChainAt.cons partP475k17h17_50 (ChainAt.cons partP475k17h17_51 (ChainAt.cons partP475k17h17_52 (ChainAt.cons partP475k17h17_53 (ChainAt.cons partP475k17h17_54 (ChainAt.cons partP475k17h17_55 (ChainAt.cons partP475k17h17_56 (ChainAt.cons partP475k17h17_57 (ChainAt.cons partP475k17h17_58 (ChainAt.cons partP475k17h17_59 (chainP475k17h17_60))))))))))))))

private theorem chainP475k17h17_22 : ChainAt false policyP475k17h17 17 17 139522 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP475k17h17_23 (ChainAt.cons partP475k17h17_24 (ChainAt.cons partP475k17h17_25 (ChainAt.cons partP475k17h17_26 (chainP475k17h17_27))))) (ChainAt.cons partP475k17h17_42 (ChainAt.cons partP475k17h17_43 (ChainAt.cons partP475k17h17_44 (ChainAt.cons partP475k17h17_45 (chainP475k17h17_46)))))

private theorem partP475k17h17_61 : entry false policyP475k17h17 17 17 190032 172503 4 5251710429 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_62 : entry false policyP475k17h17 17 17 172503 157606 4 5053610071 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_63 : entry false policyP475k17h17 17 17 157606 146295 4 5053518703 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_64 : entry false policyP475k17h17 17 17 146295 133339 4 5053444629 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_65 : entry false policyP475k17h17 17 17 133339 123477 4 5053353637 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_66 : entry false policyP475k17h17 17 17 123477 116597 5 5055278943 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_67 : entry false policyP475k17h17 17 17 116597 110921 5 5075223431 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_68 : entry false policyP475k17h17 17 17 110921 106100 5 5275175283 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_69 : entry false policyP475k17h17 17 17 106100 101386 5 5075131913 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_70 : entry false policyP475k17h17 17 17 101386 96470 5 5275087727 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_71 : entry false policyP475k17h17 17 17 96470 91490 5 5075038549 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_72 : entry false policyP475k17h17 17 17 91490 86677 5 5074985569 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_73 : entry false policyP475k17h17 17 17 86677 81719 5 5074930399 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_74 : entry false policyP475k17h17 17 17 81719 76928 5 5094868375 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_75 : entry false policyP475k17h17 17 17 76928 72290 5 5094801713 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_76 : entry false policyP475k17h17 17 17 72290 64570 5 723124 125000 250000 = true := by
  decide +kernel

private theorem partP475k17h17_77 : entry false policyP475k17h17 17 17 64570 49300 5 253226817452 125000 250000 = true := by
  decide +kernel

private theorem chainP475k17h17_78 : ChainAt false policyP475k17h17 17 17 49300 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 49300) < 125000)

private theorem chainP475k17h17_74 : ChainAt false policyP475k17h17 17 17 81719 125000 250000 :=
  ChainAt.cons partP475k17h17_74 (ChainAt.cons partP475k17h17_75 (ChainAt.cons partP475k17h17_76 (ChainAt.cons partP475k17h17_77 (chainP475k17h17_78))))

private theorem chainP475k17h17_13 : ChainAt false policyP475k17h17 17 17 190032 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP475k17h17_14 (ChainAt.cons partP475k17h17_15 (ChainAt.cons partP475k17h17_16 (ChainAt.cons partP475k17h17_17 (ChainAt.cons partP475k17h17_18 (ChainAt.cons partP475k17h17_19 (ChainAt.cons partP475k17h17_20 (ChainAt.cons partP475k17h17_21 (chainP475k17h17_22))))))))) (ChainAt.cons partP475k17h17_61 (ChainAt.cons partP475k17h17_62 (ChainAt.cons partP475k17h17_63 (ChainAt.cons partP475k17h17_64 (ChainAt.cons partP475k17h17_65 (ChainAt.cons partP475k17h17_66 (ChainAt.cons partP475k17h17_67 (ChainAt.cons partP475k17h17_68 (ChainAt.cons partP475k17h17_69 (ChainAt.cons partP475k17h17_70 (ChainAt.cons partP475k17h17_71 (ChainAt.cons partP475k17h17_72 (ChainAt.cons partP475k17h17_73 (chainP475k17h17_74))))))))))))))

private theorem partP475k17h17_79 : entry false policyP475k17h17 17 17 221217 201308 4 1842713 250000 500000 = true := by
  decide +kernel

private theorem partP475k17h17_80 : entry false policyP475k17h17 17 17 201308 185232 4 5851723671 250000 500000 = true := by
  decide +kernel

private theorem partP475k17h17_81 : entry false policyP475k17h17 17 17 185232 174894 4 5453612139 250000 500000 = true := by
  decide +kernel

private theorem partP475k17h17_82 : entry false policyP475k17h17 17 17 174894 157000 4 5453534321 250000 500000 = true := by
  decide +kernel

private theorem partP475k17h17_83 : entry false policyP475k17h17 17 17 157000 142333 4 1377929 250000 500000 = true := by
  decide +kernel

private theorem partP475k17h17_84 : entry false policyP475k17h17 17 17 142333 127047 5 1231175 250000 500000 = true := by
  decide +kernel

private theorem partP475k17h17_85 : entry false policyP475k17h17 17 17 127047 108908 5 1036747 250000 500000 = true := by
  decide +kernel

private theorem chainP475k17h17_86 : ChainAt false policyP475k17h17 17 17 108908 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 108908) < 250000)

private theorem chainP475k17h17_84 : ChainAt false policyP475k17h17 17 17 142333 250000 500000 :=
  ChainAt.cons partP475k17h17_84 (ChainAt.cons partP475k17h17_85 (chainP475k17h17_86))

private theorem chainP475k17h17_7 : ChainAt false policyP475k17h17 17 17 221217 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP475k17h17_8 (ChainAt.cons partP475k17h17_9 (ChainAt.cons partP475k17h17_10 (ChainAt.cons partP475k17h17_11 (ChainAt.cons partP475k17h17_12 (chainP475k17h17_13)))))) (ChainAt.cons partP475k17h17_79 (ChainAt.cons partP475k17h17_80 (ChainAt.cons partP475k17h17_81 (ChainAt.cons partP475k17h17_82 (ChainAt.cons partP475k17h17_83 (chainP475k17h17_84))))))

private theorem partP475k17h17_87 : entry false policyP475k17h17 17 17 254000 218042 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP475k17h17_88 : entry false policyP475k17h17 17 17 218042 178092 4 1704053 500000 1000000 = true := by
  decide +kernel

private theorem chainP475k17h17_89 : ChainAt false policyP475k17h17 17 17 178092 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 178092) < 500000)

private theorem chainP475k17h17_0 : ChainAt false policyP475k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP475k17h17_1 (ChainAt.cons partP475k17h17_2 (ChainAt.cons partP475k17h17_3 (ChainAt.cons partP475k17h17_4 (ChainAt.cons partP475k17h17_5 (ChainAt.cons partP475k17h17_6 (chainP475k17h17_7))))))) (ChainAt.cons partP475k17h17_87 (ChainAt.cons partP475k17h17_88 (chainP475k17h17_89)))

private theorem coverP475k17h17 : Covers false policyP475k17h17 17 17 :=
  chainP475k17h17_0

theorem rangeP475k17h17 : Section false 475 487 17 17 :=
  section_of (N:=475) (M:=487) (k:=17) (H:=17) (p:=12439) (u:=100205) (P:=32872) coverP475k17h17 tollP475k17h17 gainP475k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
