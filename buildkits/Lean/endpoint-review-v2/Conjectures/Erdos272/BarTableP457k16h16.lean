module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 457 to 462, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP457k16h16 : Mid.Policy := ⟨457, 462, 36, 16, 12113, 99895, false⟩

private theorem gainP457k16h16 : WorstPoint.Gram.checkGain false 16 30879 457 6 = true := by
  decide +kernel

private theorem tollP457k16h16 : WorstPoint.crestToll policyP457k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP457k16h16_1 : entry false policyP457k16h16 16 16 254000 240461 4 6052006053 0 500000 = true := by
  decide +kernel

private theorem partP457k16h16_2 : entry false policyP457k16h16 16 16 240461 237269 3 6053972527 0 500000 = true := by
  decide +kernel

private theorem partP457k16h16_3 : entry false policyP457k16h16 16 16 237269 235853 4 6053959465 0 500000 = true := by
  decide +kernel

private theorem partP457k16h16_5 : entry false policyP457k16h16 16 16 235853 219978 4 5653953241 0 250000 = true := by
  decide +kernel

private theorem partP457k16h16_6 : entry false policyP457k16h16 16 16 219978 208208 4 5451886525 0 250000 = true := by
  decide +kernel

private theorem partP457k16h16_7 : entry false policyP457k16h16 16 16 208208 202837 4 5451835645 0 250000 = true := by
  decide +kernel

private theorem partP457k16h16_8 : entry false policyP457k16h16 16 16 202837 199013 4 5251811749 0 250000 = true := by
  decide +kernel

private theorem partP457k16h16_9 : entry false policyP457k16h16 16 16 199013 195155 4 5251794687 0 250000 = true := by
  decide +kernel

private theorem partP457k16h16_10 : entry false policyP457k16h16 16 16 195155 193767 4 5251777307 0 250000 = true := by
  decide +kernel

private theorem partP457k16h16_12 : entry false policyP457k16h16 16 16 193767 181529 4 5051770811 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_13 : entry false policyP457k16h16 16 16 181529 170348 4 4851714101 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_14 : entry false policyP457k16h16 16 16 170348 162308 4 4851660781 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_15 : entry false policyP457k16h16 16 16 162308 155733 4 4651621151 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_16 : entry false policyP457k16h16 16 16 155733 150727 4 4651588173 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_17 : entry false policyP457k16h16 16 16 150727 146220 4 4651562595 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_18 : entry false policyP457k16h16 16 16 146220 142648 4 4651539201 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_19 : entry false policyP457k16h16 16 16 142648 140188 4 4651520403 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_20 : entry false policyP457k16h16 16 16 140188 138178 4 4651507319 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_21 : entry false policyP457k16h16 16 16 138178 136376 4 4651496545 0 125000 = true := by
  decide +kernel

private theorem partP457k16h16_23 : entry false policyP457k16h16 16 16 136376 126345 4 4451486617 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_24 : entry false policyP457k16h16 16 16 126345 118658 4 4451431253 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_25 : entry false policyP457k16h16 16 16 118658 110308 4 4471387343 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_26 : entry false policyP457k16h16 16 16 110308 102696 4 4473337979 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_27 : entry false policyP457k16h16 16 16 102696 96831 5 4473291323 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_28 : entry false policyP457k16h16 16 16 96831 91726 5 4473254181 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_29 : entry false policyP457k16h16 16 16 91726 87848 5 4473220927 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_30 : entry false policyP457k16h16 16 16 87848 84513 5 4673195241 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_31 : entry false policyP457k16h16 16 16 84513 82010 5 4673172519 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_32 : entry false policyP457k16h16 16 16 82010 80118 5 4693155189 0 62500 = true := by
  decide +kernel

private theorem partP457k16h16_34 : entry false policyP457k16h16 16 16 80118 76218 5 4493141699 0 31250 = true := by
  decide +kernel

private theorem partP457k16h16_35 : entry false policyP457k16h16 16 16 76218 73137 5 4493113799 0 31250 = true := by
  decide +kernel

private theorem partP457k16h16_36 : entry false policyP457k16h16 16 16 73137 69465 4 737109823864 0 31250 = true := by
  decide +kernel

private theorem partP457k16h16_37 : entry false policyP457k16h16 16 16 69465 64156 4 752393811642 0 31250 = true := by
  decide +kernel

private theorem partP457k16h16_38 : entry false policyP457k16h16 16 16 64156 56529 4 774711792872 0 31250 = true := by
  decide +kernel

private theorem partP457k16h16_39 : entry false policyP457k16h16 16 16 56529 45902 4 807241763274 0 31250 = true := by
  decide +kernel

private theorem partP457k16h16_40 : entry false policyP457k16h16 16 16 45902 30876 4 853539715530 0 31250 = true := by
  decide +kernel

private theorem partP457k16h16_41 : entry false policyP457k16h16 16 16 30876 7759 4 707864 0 31250 = true := by
  decide +kernel

private theorem partP457k16h16_42 : entry false policyP457k16h16 16 16 7759 0 2 357342 0 31250 = true := by
  decide +kernel

private theorem chainP457k16h16_41 : ChainAt false policyP457k16h16 16 16 30876 0 31250 :=
  ChainAt.cons partP457k16h16_41 (ChainAt.endAt partP457k16h16_42)

private theorem partP457k16h16_43 : entry false policyP457k16h16 16 16 80118 74302 5 4695089935 31250 62500 = true := by
  decide +kernel

private theorem partP457k16h16_44 : entry false policyP457k16h16 16 16 74302 70154 5 4695043143 31250 62500 = true := by
  decide +kernel

private theorem partP457k16h16_45 : entry false policyP457k16h16 16 16 70154 67223 5 4695008343 31250 62500 = true := by
  decide +kernel

private theorem partP457k16h16_46 : entry false policyP457k16h16 16 16 67223 63811 4 642899621154 31250 62500 = true := by
  decide +kernel

private theorem partP457k16h16_47 : entry false policyP457k16h16 16 16 63811 59017 4 657017604790 31250 62500 = true := by
  decide +kernel

private theorem partP457k16h16_48 : entry false policyP457k16h16 16 16 59017 52466 4 677031580102 31250 62500 = true := by
  decide +kernel

private theorem partP457k16h16_49 : entry false policyP457k16h16 16 16 52466 43428 4 704725542526 31250 62500 = true := by
  decide +kernel

private theorem partP457k16h16_50 : entry false policyP457k16h16 16 16 43428 30289 4 737392 31250 62500 = true := by
  decide +kernel

private theorem partP457k16h16_51 : entry false policyP457k16h16 16 16 30289 8132 4 555896 31250 62500 = true := by
  decide +kernel

private theorem chainP457k16h16_52 : ChainAt false policyP457k16h16 16 16 8132 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 8132) < 31250)

private theorem chainP457k16h16_50 : ChainAt false policyP457k16h16 16 16 43428 31250 62500 :=
  ChainAt.cons partP457k16h16_50 (ChainAt.cons partP457k16h16_51 (chainP457k16h16_52))

private theorem chainP457k16h16_33 : ChainAt false policyP457k16h16 16 16 80118 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP457k16h16_34 (ChainAt.cons partP457k16h16_35 (ChainAt.cons partP457k16h16_36 (ChainAt.cons partP457k16h16_37 (ChainAt.cons partP457k16h16_38 (ChainAt.cons partP457k16h16_39 (ChainAt.cons partP457k16h16_40 (chainP457k16h16_41)))))))) (ChainAt.cons partP457k16h16_43 (ChainAt.cons partP457k16h16_44 (ChainAt.cons partP457k16h16_45 (ChainAt.cons partP457k16h16_46 (ChainAt.cons partP457k16h16_47 (ChainAt.cons partP457k16h16_48 (ChainAt.cons partP457k16h16_49 (chainP457k16h16_50))))))))

private theorem chainP457k16h16_27 : ChainAt false policyP457k16h16 16 16 102696 0 62500 :=
  ChainAt.cons partP457k16h16_27 (ChainAt.cons partP457k16h16_28 (ChainAt.cons partP457k16h16_29 (ChainAt.cons partP457k16h16_30 (ChainAt.cons partP457k16h16_31 (ChainAt.cons partP457k16h16_32 (chainP457k16h16_33))))))

private theorem partP457k16h16_53 : entry false policyP457k16h16 16 16 136376 120522 4 4853437789 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_54 : entry false policyP457k16h16 16 16 120522 108220 4 4673336329 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_55 : entry false policyP457k16h16 16 16 108220 99584 4 4673251431 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_56 : entry false policyP457k16h16 16 16 99584 92261 5 4673187749 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_57 : entry false policyP457k16h16 16 16 92261 86399 5 4875130769 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_58 : entry false policyP457k16h16 16 16 86399 81589 5 4875082509 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_59 : entry false policyP457k16h16 16 16 81589 77719 5 4895041013 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_60 : entry false policyP457k16h16 16 16 77719 75172 5 4895006177 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_61 : entry false policyP457k16h16 16 16 75172 73125 5 4894982467 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_62 : entry false policyP457k16h16 16 16 73125 71883 5 4894962921 62500 125000 = true := by
  decide +kernel

private theorem partP457k16h16_64 : entry false policyP457k16h16 16 16 71883 66893 5 4694950633 62500 93750 = true := by
  decide +kernel

private theorem partP457k16h16_65 : entry false policyP457k16h16 16 16 66893 63563 5 4694900145 62500 93750 = true := by
  decide +kernel

private theorem partP457k16h16_66 : entry false policyP457k16h16 16 16 63563 61359 5 491789351606 62500 93750 = true := by
  decide +kernel

private theorem partP457k16h16_67 : entry false policyP457k16h16 16 16 61359 58420 5 500589335832 62500 93750 = true := by
  decide +kernel

private theorem partP457k16h16_68 : entry false policyP457k16h16 16 16 58420 54444 5 512383313460 62500 93750 = true := by
  decide +kernel

private theorem partP457k16h16_69 : entry false policyP457k16h16 16 16 54444 49309 4 751876 62500 93750 = true := by
  decide +kernel

private theorem partP457k16h16_70 : entry false policyP457k16h16 16 16 49309 40956 4 681878 62500 93750 = true := by
  decide +kernel

private theorem partP457k16h16_71 : entry false policyP457k16h16 16 16 40956 25441 4 543426 62500 93750 = true := by
  decide +kernel

private theorem chainP457k16h16_72 : ChainAt false policyP457k16h16 16 16 25441 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 25441) < 62500)

private theorem chainP457k16h16_71 : ChainAt false policyP457k16h16 16 16 40956 62500 93750 :=
  ChainAt.cons partP457k16h16_71 (chainP457k16h16_72)

private theorem partP457k16h16_73 : entry false policyP457k16h16 16 16 71883 65392 5 4894857157 93750 125000 = true := by
  decide +kernel

private theorem partP457k16h16_74 : entry false policyP457k16h16 16 16 65392 60608 5 4894773095 93750 125000 = true := by
  decide +kernel

private theorem partP457k16h16_75 : entry false policyP457k16h16 16 16 60608 56969 5 4894702257 93750 125000 = true := by
  decide +kernel

private theorem partP457k16h16_76 : entry false policyP457k16h16 16 16 56969 51742 5 635964 93750 125000 = true := by
  decide +kernel

private theorem partP457k16h16_77 : entry false policyP457k16h16 16 16 51742 41078 5 423724952422 93750 125000 = true := by
  decide +kernel

private theorem chainP457k16h16_78 : ChainAt false policyP457k16h16 16 16 41078 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 41078) < 93750)

private theorem chainP457k16h16_63 : ChainAt false policyP457k16h16 16 16 71883 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP457k16h16_64 (ChainAt.cons partP457k16h16_65 (ChainAt.cons partP457k16h16_66 (ChainAt.cons partP457k16h16_67 (ChainAt.cons partP457k16h16_68 (ChainAt.cons partP457k16h16_69 (ChainAt.cons partP457k16h16_70 (chainP457k16h16_71)))))))) (ChainAt.cons partP457k16h16_73 (ChainAt.cons partP457k16h16_74 (ChainAt.cons partP457k16h16_75 (ChainAt.cons partP457k16h16_76 (ChainAt.cons partP457k16h16_77 (chainP457k16h16_78))))))

private theorem chainP457k16h16_57 : ChainAt false policyP457k16h16 16 16 92261 62500 125000 :=
  ChainAt.cons partP457k16h16_57 (ChainAt.cons partP457k16h16_58 (ChainAt.cons partP457k16h16_59 (ChainAt.cons partP457k16h16_60 (ChainAt.cons partP457k16h16_61 (ChainAt.cons partP457k16h16_62 (chainP457k16h16_63))))))

private theorem chainP457k16h16_22 : ChainAt false policyP457k16h16 16 16 136376 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP457k16h16_23 (ChainAt.cons partP457k16h16_24 (ChainAt.cons partP457k16h16_25 (ChainAt.cons partP457k16h16_26 (chainP457k16h16_27))))) (ChainAt.cons partP457k16h16_53 (ChainAt.cons partP457k16h16_54 (ChainAt.cons partP457k16h16_55 (ChainAt.cons partP457k16h16_56 (chainP457k16h16_57)))))

private theorem chainP457k16h16_13 : ChainAt false policyP457k16h16 16 16 181529 0 125000 :=
  ChainAt.cons partP457k16h16_13 (ChainAt.cons partP457k16h16_14 (ChainAt.cons partP457k16h16_15 (ChainAt.cons partP457k16h16_16 (ChainAt.cons partP457k16h16_17 (ChainAt.cons partP457k16h16_18 (ChainAt.cons partP457k16h16_19 (ChainAt.cons partP457k16h16_20 (ChainAt.cons partP457k16h16_21 (chainP457k16h16_22)))))))))

private theorem partP457k16h16_79 : entry false policyP457k16h16 16 16 193767 176531 4 5251730889 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_80 : entry false policyP457k16h16 16 16 176531 161347 4 5051633731 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_81 : entry false policyP457k16h16 16 16 161347 149055 4 4851542057 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_82 : entry false policyP457k16h16 16 16 149055 134986 4 4851462923 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_83 : entry false policyP457k16h16 16 16 134986 122612 4 4853365419 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_84 : entry false policyP457k16h16 16 16 122612 113990 4 5053272127 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_85 : entry false policyP457k16h16 16 16 113990 107820 4 5055201513 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_86 : entry false policyP457k16h16 16 16 107820 103225 4 5075147555 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_87 : entry false policyP457k16h16 16 16 103225 99003 5 5075105121 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_88 : entry false policyP457k16h16 16 16 99003 93881 5 5075064159 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_89 : entry false policyP457k16h16 16 16 93881 88432 5 5075011473 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_90 : entry false policyP457k16h16 16 16 88432 82122 5 5074951027 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_91 : entry false policyP457k16h16 16 16 82122 74936 5 5074873633 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_92 : entry false policyP457k16h16 16 16 74936 67093 5 4894771243 125000 250000 = true := by
  decide +kernel

private theorem partP457k16h16_93 : entry false policyP457k16h16 16 16 67093 58050 5 4894628661 125000 250000 = true := by
  decide +kernel

private theorem chainP457k16h16_94 : ChainAt false policyP457k16h16 16 16 58050 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 58050) < 125000)

private theorem chainP457k16h16_80 : ChainAt false policyP457k16h16 16 16 176531 125000 250000 :=
  ChainAt.cons partP457k16h16_80 (ChainAt.cons partP457k16h16_81 (ChainAt.cons partP457k16h16_82 (ChainAt.cons partP457k16h16_83 (ChainAt.cons partP457k16h16_84 (ChainAt.cons partP457k16h16_85 (ChainAt.cons partP457k16h16_86 (ChainAt.cons partP457k16h16_87 (ChainAt.cons partP457k16h16_88 (ChainAt.cons partP457k16h16_89 (ChainAt.cons partP457k16h16_90 (ChainAt.cons partP457k16h16_91 (ChainAt.cons partP457k16h16_92 (ChainAt.cons partP457k16h16_93 (chainP457k16h16_94))))))))))))))

private theorem chainP457k16h16_11 : ChainAt false policyP457k16h16 16 16 193767 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP457k16h16_12 (chainP457k16h16_13)) (ChainAt.cons partP457k16h16_79 (chainP457k16h16_80))

private theorem partP457k16h16_95 : entry false policyP457k16h16 16 16 235853 207161 4 1927551 250000 500000 = true := by
  decide +kernel

private theorem partP457k16h16_96 : entry false policyP457k16h16 16 16 207161 189760 4 5853761685 250000 500000 = true := by
  decide +kernel

private theorem partP457k16h16_97 : entry false policyP457k16h16 16 16 189760 180105 4 5451644541 250000 500000 = true := by
  decide +kernel

private theorem partP457k16h16_98 : entry false policyP457k16h16 16 16 180105 166931 4 5251574057 250000 500000 = true := by
  decide +kernel

private theorem partP457k16h16_99 : entry false policyP457k16h16 16 16 166931 151826 4 1464635 250000 500000 = true := by
  decide +kernel

private theorem partP457k16h16_100 : entry false policyP457k16h16 16 16 151826 136227 4 1329147 250000 500000 = true := by
  decide +kernel

private theorem partP457k16h16_101 : entry false policyP457k16h16 16 16 136227 120164 4 1160465 250000 500000 = true := by
  decide +kernel

private theorem partP457k16h16_102 : entry false policyP457k16h16 16 16 120164 100046 5 920483 250000 500000 = true := by
  decide +kernel

private theorem chainP457k16h16_103 : ChainAt false policyP457k16h16 16 16 100046 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 100046) < 250000)

private theorem chainP457k16h16_4 : ChainAt false policyP457k16h16 16 16 235853 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP457k16h16_5 (ChainAt.cons partP457k16h16_6 (ChainAt.cons partP457k16h16_7 (ChainAt.cons partP457k16h16_8 (ChainAt.cons partP457k16h16_9 (ChainAt.cons partP457k16h16_10 (chainP457k16h16_11))))))) (ChainAt.cons partP457k16h16_95 (ChainAt.cons partP457k16h16_96 (ChainAt.cons partP457k16h16_97 (ChainAt.cons partP457k16h16_98 (ChainAt.cons partP457k16h16_99 (ChainAt.cons partP457k16h16_100 (ChainAt.cons partP457k16h16_101 (ChainAt.cons partP457k16h16_102 (chainP457k16h16_103)))))))))

private theorem partP457k16h16_104 : entry false policyP457k16h16 16 16 254000 220822 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP457k16h16_105 : entry false policyP457k16h16 16 16 220822 181700 4 1735175 500000 1000000 = true := by
  decide +kernel

private theorem chainP457k16h16_106 : ChainAt false policyP457k16h16 16 16 181700 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 181700) < 500000)

private theorem chainP457k16h16_0 : ChainAt false policyP457k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP457k16h16_1 (ChainAt.cons partP457k16h16_2 (ChainAt.cons partP457k16h16_3 (chainP457k16h16_4)))) (ChainAt.cons partP457k16h16_104 (ChainAt.cons partP457k16h16_105 (chainP457k16h16_106)))

private theorem coverP457k16h16 : Covers false policyP457k16h16 16 16 :=
  chainP457k16h16_0

theorem rangeP457k16h16 : Section false 457 462 16 16 :=
  section_of (N:=457) (M:=462) (k:=16) (H:=16) (p:=12113) (u:=99895) (P:=30879) coverP457k16h16 tollP457k16h16 gainP457k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
