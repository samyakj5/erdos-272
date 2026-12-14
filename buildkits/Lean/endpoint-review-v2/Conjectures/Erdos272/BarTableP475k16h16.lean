module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 475 to 499, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP475k16h16 : Mid.Policy := ⟨475, 499, 36, 16, 12091, 98967, false⟩

private theorem gainP475k16h16 : WorstPoint.Gram.checkGain false 16 31084 475 25 = true := by
  decide +kernel

private theorem tollP475k16h16 : WorstPoint.crestToll policyP475k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP475k16h16_1 : entry false policyP475k16h16 16 16 254000 239722 3 6052006053 0 500000 = true := by
  decide +kernel

private theorem partP475k16h16_2 : entry false policyP475k16h16 16 16 239722 235209 3 6053969511 0 500000 = true := by
  decide +kernel

private theorem partP475k16h16_3 : entry false policyP475k16h16 16 16 235209 232001 3 6053950989 0 500000 = true := by
  decide +kernel

private theorem partP475k16h16_4 : entry false policyP475k16h16 16 16 232001 229512 4 6053937713 0 500000 = true := by
  decide +kernel

private theorem partP475k16h16_6 : entry false policyP475k16h16 16 16 229512 212208 4 5651926949 0 250000 = true := by
  decide +kernel

private theorem partP475k16h16_7 : entry false policyP475k16h16 16 16 212208 202989 4 5451853093 0 250000 = true := by
  decide +kernel

private theorem partP475k16h16_8 : entry false policyP475k16h16 16 16 202989 198512 4 5251812425 0 250000 = true := by
  decide +kernel

private theorem partP475k16h16_9 : entry false policyP475k16h16 16 16 198512 194419 4 5251792439 0 250000 = true := by
  decide +kernel

private theorem partP475k16h16_10 : entry false policyP475k16h16 16 16 194419 192524 4 5251773971 0 250000 = true := by
  decide +kernel

private theorem partP475k16h16_11 : entry false policyP475k16h16 16 16 192524 191091 4 5251765355 0 250000 = true := by
  decide +kernel

private theorem partP475k16h16_13 : entry false policyP475k16h16 16 16 191091 178631 4 5051758611 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_14 : entry false policyP475k16h16 16 16 178631 166415 4 4851700443 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_15 : entry false policyP475k16h16 16 16 166415 157760 4 4651641411 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_16 : entry false policyP475k16h16 16 16 157760 149549 4 4651598413 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_17 : entry false policyP475k16h16 16 16 149549 144142 4 4651556515 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_18 : entry false policyP475k16h16 16 16 144142 139262 4 4651528293 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_19 : entry false policyP475k16h16 16 16 139262 136131 4 4651502365 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_20 : entry false policyP475k16h16 16 16 136131 133459 4 4651485489 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_21 : entry false policyP475k16h16 16 16 133459 131517 4 4651470933 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_22 : entry false policyP475k16h16 16 16 131517 129724 4 4651460263 0 125000 = true := by
  decide +kernel

private theorem partP475k16h16_24 : entry false policyP475k16h16 16 16 129724 118913 4 4451450141 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_25 : entry false policyP475k16h16 16 16 118913 108004 4 4653389005 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_26 : entry false policyP475k16h16 16 16 108004 99423 4 4673324233 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_27 : entry false policyP475k16h16 16 16 99423 93165 4 4473270731 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_28 : entry false policyP475k16h16 16 16 93165 87669 5 4473230391 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_29 : entry false policyP475k16h16 16 16 87669 83130 5 4673194033 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_30 : entry false policyP475k16h16 16 16 83130 80170 5 4673162965 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_31 : entry false policyP475k16h16 16 16 80170 77539 5 4673142247 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_32 : entry false policyP475k16h16 16 16 77539 75757 5 4693123527 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_33 : entry false policyP475k16h16 16 16 75757 74131 5 4693110653 0 62500 = true := by
  decide +kernel

private theorem partP475k16h16_35 : entry false policyP475k16h16 16 16 74131 69923 5 4495098577 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_36 : entry false policyP475k16h16 16 16 69923 66613 5 4495067215 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_37 : entry false policyP475k16h16 16 16 66613 64466 5 4495041875 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_38 : entry false policyP475k16h16 16 16 64466 62693 5 4495025103 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_39 : entry false policyP475k16h16 16 16 62693 61076 4 781281787824 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_40 : entry false policyP475k16h16 16 16 61076 58705 4 788153781696 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_41 : entry false policyP475k16h16 16 16 58705 55145 4 798279772444 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_42 : entry false policyP475k16h16 16 16 55145 49953 4 813585757904 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_43 : entry false policyP475k16h16 16 16 49953 42424 4 836137735144 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_44 : entry false policyP475k16h16 16 16 42424 31415 4 869341698224 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_45 : entry false policyP475k16h16 16 16 31415 13437 4 713972 0 31250 = true := by
  decide +kernel

private theorem partP475k16h16_46 : entry false policyP475k16h16 16 16 13437 0 2 468674 0 31250 = true := by
  decide +kernel

private theorem chainP475k16h16_41 : ChainAt false policyP475k16h16 16 16 58705 0 31250 :=
  ChainAt.cons partP475k16h16_41 (ChainAt.cons partP475k16h16_42 (ChainAt.cons partP475k16h16_43 (ChainAt.cons partP475k16h16_44 (ChainAt.cons partP475k16h16_45 (ChainAt.endAt partP475k16h16_46)))))

private theorem partP475k16h16_47 : entry false policyP475k16h16 16 16 74131 68352 5 4695041733 31250 62500 = true := by
  decide +kernel

private theorem partP475k16h16_48 : entry false policyP475k16h16 16 16 68352 63998 5 4694992815 31250 62500 = true := by
  decide +kernel

private theorem partP475k16h16_49 : entry false policyP475k16h16 16 16 63998 61045 5 4694954167 31250 62500 = true := by
  decide +kernel

private theorem partP475k16h16_50 : entry false policyP475k16h16 16 16 61045 59017 5 4694926963 31250 62500 = true := by
  decide +kernel

private theorem partP475k16h16_51 : entry false policyP475k16h16 16 16 59017 57449 5 4694907767 31250 62500 = true := by
  decide +kernel

private theorem partP475k16h16_53 : entry false policyP475k16h16 16 16 57449 51411 4 683993571914 31250 46875 = true := by
  decide +kernel

private theorem partP475k16h16_54 : entry false policyP475k16h16 16 16 51411 42429 4 709599536364 31250 46875 = true := by
  decide +kernel

private theorem partP475k16h16_55 : entry false policyP475k16h16 16 16 42429 29103 4 748347473700 31250 46875 = true := by
  decide +kernel

private theorem partP475k16h16_56 : entry false policyP475k16h16 16 16 29103 8232 4 536068 31250 46875 = true := by
  decide +kernel

private theorem chainP475k16h16_57 : ChainAt false policyP475k16h16 16 16 8232 31250 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 8232) < 31250)

private theorem chainP475k16h16_53 : ChainAt false policyP475k16h16 16 16 57449 31250 46875 :=
  ChainAt.cons partP475k16h16_53 (ChainAt.cons partP475k16h16_54 (ChainAt.cons partP475k16h16_55 (ChainAt.cons partP475k16h16_56 (chainP475k16h16_57))))

private theorem partP475k16h16_58 : entry false policyP475k16h16 16 16 57449 53369 4 624839467210 46875 62500 = true := by
  decide +kernel

private theorem partP475k16h16_59 : entry false policyP475k16h16 16 16 53369 47367 4 641945439046 46875 62500 = true := by
  decide +kernel

private theorem partP475k16h16_60 : entry false policyP475k16h16 16 16 47367 38513 4 667389391968 46875 62500 = true := by
  decide +kernel

private theorem partP475k16h16_61 : entry false policyP475k16h16 16 16 38513 25367 4 705571304318 46875 62500 = true := by
  decide +kernel

private theorem partP475k16h16_62 : entry false policyP475k16h16 16 16 25367 0 4 297902 46875 62500 = true := by
  decide +kernel

private theorem chainP475k16h16_58 : ChainAt false policyP475k16h16 16 16 57449 46875 62500 :=
  ChainAt.cons partP475k16h16_58 (ChainAt.cons partP475k16h16_59 (ChainAt.cons partP475k16h16_60 (ChainAt.cons partP475k16h16_61 (ChainAt.endAt partP475k16h16_62))))

private theorem chainP475k16h16_52 : ChainAt false policyP475k16h16 16 16 57449 31250 62500 :=
  ChainAt.split (mid:=46875) (chainP475k16h16_53) (chainP475k16h16_58)

private theorem chainP475k16h16_34 : ChainAt false policyP475k16h16 16 16 74131 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP475k16h16_35 (ChainAt.cons partP475k16h16_36 (ChainAt.cons partP475k16h16_37 (ChainAt.cons partP475k16h16_38 (ChainAt.cons partP475k16h16_39 (ChainAt.cons partP475k16h16_40 (chainP475k16h16_41))))))) (ChainAt.cons partP475k16h16_47 (ChainAt.cons partP475k16h16_48 (ChainAt.cons partP475k16h16_49 (ChainAt.cons partP475k16h16_50 (ChainAt.cons partP475k16h16_51 (chainP475k16h16_52))))))

private theorem chainP475k16h16_27 : ChainAt false policyP475k16h16 16 16 99423 0 62500 :=
  ChainAt.cons partP475k16h16_27 (ChainAt.cons partP475k16h16_28 (ChainAt.cons partP475k16h16_29 (ChainAt.cons partP475k16h16_30 (ChainAt.cons partP475k16h16_31 (ChainAt.cons partP475k16h16_32 (ChainAt.cons partP475k16h16_33 (chainP475k16h16_34)))))))

private theorem partP475k16h16_63 : entry false policyP475k16h16 16 16 129724 111959 4 4853396285 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_64 : entry false policyP475k16h16 16 16 111959 99896 4 4873278101 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_65 : entry false policyP475k16h16 16 16 99896 91071 4 4673190117 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_66 : entry false policyP475k16h16 16 16 91071 84331 5 4875121163 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_67 : entry false policyP475k16h16 16 16 84331 78570 5 4875064887 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_68 : entry false policyP475k16h16 16 16 78570 74274 5 4875013935 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_69 : entry false policyP475k16h16 16 16 74274 70754 5 4894973949 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_70 : entry false policyP475k16h16 16 16 70754 68153 5 4894939687 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_71 : entry false policyP475k16h16 16 16 68153 66468 5 4894913403 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_72 : entry false policyP475k16h16 16 16 66468 65228 5 4894895891 62500 125000 = true := by
  decide +kernel

private theorem partP475k16h16_74 : entry false policyP475k16h16 16 16 65228 59828 5 4694882541 62500 93750 = true := by
  decide +kernel

private theorem partP475k16h16_75 : entry false policyP475k16h16 16 16 59828 55921 5 4694822353 62500 93750 = true := by
  decide +kernel

private theorem partP475k16h16_76 : entry false policyP475k16h16 16 16 55921 53257 5 4694775291 62500 93750 = true := by
  decide +kernel

private theorem partP475k16h16_77 : entry false policyP475k16h16 16 16 53257 51345 5 4694741109 62500 93750 = true := by
  decide +kernel

private theorem partP475k16h16_78 : entry false policyP475k16h16 16 16 51345 50036 5 710642 62500 93750 = true := by
  decide +kernel

private theorem partP475k16h16_79 : entry false policyP475k16h16 16 16 50036 47863 5 692318 62500 93750 = true := by
  decide +kernel

private theorem partP475k16h16_80 : entry false policyP475k16h16 16 16 47863 44347 4 660504 62500 93750 = true := by
  decide +kernel

private theorem partP475k16h16_81 : entry false policyP475k16h16 16 16 44347 38215 4 604530 62500 93750 = true := by
  decide +kernel

private theorem partP475k16h16_82 : entry false policyP475k16h16 16 16 38215 25038 4 486462 62500 93750 = true := by
  decide +kernel

private theorem chainP475k16h16_83 : ChainAt false policyP475k16h16 16 16 25038 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 25038) < 62500)

private theorem chainP475k16h16_80 : ChainAt false policyP475k16h16 16 16 47863 62500 93750 :=
  ChainAt.cons partP475k16h16_80 (ChainAt.cons partP475k16h16_81 (ChainAt.cons partP475k16h16_82 (chainP475k16h16_83)))

private theorem partP475k16h16_84 : entry false policyP475k16h16 16 16 65228 58267 5 4894770811 93750 125000 = true := by
  decide +kernel

private theorem partP475k16h16_85 : entry false policyP475k16h16 16 16 58267 52700 5 4894663689 93750 125000 = true := by
  decide +kernel

private theorem partP475k16h16_86 : entry false policyP475k16h16 16 16 52700 46289 5 4696555467 93750 125000 = true := by
  decide +kernel

private theorem partP475k16h16_87 : entry false policyP475k16h16 16 16 46289 33188 5 446182799246 93750 125000 = true := by
  decide +kernel

private theorem chainP475k16h16_88 : ChainAt false policyP475k16h16 16 16 33188 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 33188) < 93750)

private theorem chainP475k16h16_73 : ChainAt false policyP475k16h16 16 16 65228 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP475k16h16_74 (ChainAt.cons partP475k16h16_75 (ChainAt.cons partP475k16h16_76 (ChainAt.cons partP475k16h16_77 (ChainAt.cons partP475k16h16_78 (ChainAt.cons partP475k16h16_79 (chainP475k16h16_80))))))) (ChainAt.cons partP475k16h16_84 (ChainAt.cons partP475k16h16_85 (ChainAt.cons partP475k16h16_86 (ChainAt.cons partP475k16h16_87 (chainP475k16h16_88)))))

private theorem chainP475k16h16_66 : ChainAt false policyP475k16h16 16 16 91071 62500 125000 :=
  ChainAt.cons partP475k16h16_66 (ChainAt.cons partP475k16h16_67 (ChainAt.cons partP475k16h16_68 (ChainAt.cons partP475k16h16_69 (ChainAt.cons partP475k16h16_70 (ChainAt.cons partP475k16h16_71 (ChainAt.cons partP475k16h16_72 (chainP475k16h16_73)))))))

private theorem chainP475k16h16_23 : ChainAt false policyP475k16h16 16 16 129724 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP475k16h16_24 (ChainAt.cons partP475k16h16_25 (ChainAt.cons partP475k16h16_26 (chainP475k16h16_27)))) (ChainAt.cons partP475k16h16_63 (ChainAt.cons partP475k16h16_64 (ChainAt.cons partP475k16h16_65 (chainP475k16h16_66))))

private theorem chainP475k16h16_13 : ChainAt false policyP475k16h16 16 16 191091 0 125000 :=
  ChainAt.cons partP475k16h16_13 (ChainAt.cons partP475k16h16_14 (ChainAt.cons partP475k16h16_15 (ChainAt.cons partP475k16h16_16 (ChainAt.cons partP475k16h16_17 (ChainAt.cons partP475k16h16_18 (ChainAt.cons partP475k16h16_19 (ChainAt.cons partP475k16h16_20 (ChainAt.cons partP475k16h16_21 (ChainAt.cons partP475k16h16_22 (chainP475k16h16_23))))))))))

private theorem partP475k16h16_89 : entry false policyP475k16h16 16 16 191091 172933 4 5051716059 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_90 : entry false policyP475k16h16 16 16 172933 157249 4 4851612415 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_91 : entry false policyP475k16h16 16 16 157249 144616 4 4851516229 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_92 : entry false policyP475k16h16 16 16 144616 128976 4 4851433033 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_93 : entry false policyP475k16h16 16 16 128976 116062 4 5053321241 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_94 : entry false policyP475k16h16 16 16 116062 106761 4 5053218955 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_95 : entry false policyP475k16h16 16 16 106761 99727 4 5073137955 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_96 : entry false policyP475k16h16 16 16 99727 93749 4 5075071329 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_97 : entry false policyP475k16h16 16 16 93749 86909 5 5075010065 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_98 : entry false policyP475k16h16 16 16 86909 78622 5 5074933161 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_99 : entry false policyP475k16h16 16 16 78622 69869 5 5074826161 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_100 : entry false policyP475k16h16 16 16 69869 59372 5 4894684635 125000 250000 = true := by
  decide +kernel

private theorem partP475k16h16_101 : entry false policyP475k16h16 16 16 59372 44341 5 4696371287 125000 250000 = true := by
  decide +kernel

private theorem chainP475k16h16_102 : ChainAt false policyP475k16h16 16 16 44341 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 44341) < 125000)

private theorem chainP475k16h16_89 : ChainAt false policyP475k16h16 16 16 191091 125000 250000 :=
  ChainAt.cons partP475k16h16_89 (ChainAt.cons partP475k16h16_90 (ChainAt.cons partP475k16h16_91 (ChainAt.cons partP475k16h16_92 (ChainAt.cons partP475k16h16_93 (ChainAt.cons partP475k16h16_94 (ChainAt.cons partP475k16h16_95 (ChainAt.cons partP475k16h16_96 (ChainAt.cons partP475k16h16_97 (ChainAt.cons partP475k16h16_98 (ChainAt.cons partP475k16h16_99 (ChainAt.cons partP475k16h16_100 (ChainAt.cons partP475k16h16_101 (chainP475k16h16_102)))))))))))))

private theorem chainP475k16h16_12 : ChainAt false policyP475k16h16 16 16 191091 0 250000 :=
  ChainAt.split (mid:=125000) (chainP475k16h16_13) (chainP475k16h16_89)

private theorem partP475k16h16_103 : entry false policyP475k16h16 16 16 229512 204733 4 1891433 250000 500000 = true := by
  decide +kernel

private theorem partP475k16h16_104 : entry false policyP475k16h16 16 16 204733 187071 4 5651745855 250000 500000 = true := by
  decide +kernel

private theorem partP475k16h16_105 : entry false policyP475k16h16 16 16 187071 177296 4 5451625413 250000 500000 = true := by
  decide +kernel

private theorem partP475k16h16_106 : entry false policyP475k16h16 16 16 177296 159303 4 5253552721 250000 500000 = true := by
  decide +kernel

private theorem partP475k16h16_107 : entry false policyP475k16h16 16 16 159303 142466 4 1398785 250000 500000 = true := by
  decide +kernel

private theorem partP475k16h16_108 : entry false policyP475k16h16 16 16 142466 124891 4 1232639 250000 500000 = true := by
  decide +kernel

private theorem partP475k16h16_109 : entry false policyP475k16h16 16 16 124891 105738 4 1003255 250000 500000 = true := by
  decide +kernel

private theorem chainP475k16h16_110 : ChainAt false policyP475k16h16 16 16 105738 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 105738) < 250000)

private theorem chainP475k16h16_5 : ChainAt false policyP475k16h16 16 16 229512 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP475k16h16_6 (ChainAt.cons partP475k16h16_7 (ChainAt.cons partP475k16h16_8 (ChainAt.cons partP475k16h16_9 (ChainAt.cons partP475k16h16_10 (ChainAt.cons partP475k16h16_11 (chainP475k16h16_12))))))) (ChainAt.cons partP475k16h16_103 (ChainAt.cons partP475k16h16_104 (ChainAt.cons partP475k16h16_105 (ChainAt.cons partP475k16h16_106 (ChainAt.cons partP475k16h16_107 (ChainAt.cons partP475k16h16_108 (ChainAt.cons partP475k16h16_109 (chainP475k16h16_110))))))))

private theorem partP475k16h16_111 : entry false policyP475k16h16 16 16 254000 220249 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP475k16h16_112 : entry false policyP475k16h16 16 16 220249 180089 4 1728869 500000 1000000 = true := by
  decide +kernel

private theorem chainP475k16h16_113 : ChainAt false policyP475k16h16 16 16 180089 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 180089) < 500000)

private theorem chainP475k16h16_0 : ChainAt false policyP475k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP475k16h16_1 (ChainAt.cons partP475k16h16_2 (ChainAt.cons partP475k16h16_3 (ChainAt.cons partP475k16h16_4 (chainP475k16h16_5))))) (ChainAt.cons partP475k16h16_111 (ChainAt.cons partP475k16h16_112 (chainP475k16h16_113)))

private theorem coverP475k16h16 : Covers false policyP475k16h16 16 16 :=
  chainP475k16h16_0

theorem rangeP475k16h16 : Section false 475 499 16 16 :=
  section_of (N:=475) (M:=499) (k:=16) (H:=16) (p:=12091) (u:=98967) (P:=31084) coverP475k16h16 tollP475k16h16 gainP475k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
