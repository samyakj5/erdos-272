module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 457 to 462, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL457k16h16 : Mid.Policy := ⟨457, 462, 36, 16, 12113, 104577, false⟩

private theorem gainL457k16h16 : WorstPoint.Gram.checkGain true 15 35781 457 6 = true := by
  decide +kernel

private theorem tollL457k16h16 : WorstPoint.crestToll policyL457k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL457k16h16_1 : entry false policyL457k16h16 16 16 254000 244038 4 6052006053 0 500000 = true := by
  decide +kernel

private theorem partL457k16h16_2 : entry false policyL457k16h16 16 16 244038 242221 4 6053987063 0 500000 = true := by
  decide +kernel

private theorem partL457k16h16_4 : entry false policyL457k16h16 16 16 242221 225573 4 5653979293 0 250000 = true := by
  decide +kernel

private theorem partL457k16h16_5 : entry false policyL457k16h16 16 16 225573 214623 4 5451910233 0 250000 = true := by
  decide +kernel

private theorem partL457k16h16_6 : entry false policyL457k16h16 16 16 214623 208713 4 5453863551 0 250000 = true := by
  decide +kernel

private theorem partL457k16h16_7 : entry false policyL457k16h16 16 16 208713 205945 4 5251837657 0 250000 = true := by
  decide +kernel

private theorem partL457k16h16_8 : entry false policyL457k16h16 16 16 205945 204315 4 5251825499 0 250000 = true := by
  decide +kernel

private theorem partL457k16h16_10 : entry false policyL457k16h16 16 16 204315 192258 4 5051818101 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_11 : entry false policyL457k16h16 16 16 192258 184129 4 5051763941 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_12 : entry false policyL457k16h16 16 16 184129 176923 4 4851726263 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_13 : entry false policyL457k16h16 16 16 176923 171564 4 4851692341 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_14 : entry false policyL457k16h16 16 16 171564 166465 4 4651666463 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_15 : entry false policyL457k16h16 16 16 166465 162347 4 4651641657 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_16 : entry false policyL457k16h16 16 16 162347 159353 4 4651621345 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_17 : entry false policyL457k16h16 16 16 159353 156410 4 4651606413 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_18 : entry false policyL457k16h16 16 16 156410 154574 4 4651591601 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_19 : entry false policyL457k16h16 16 16 154574 152255 4 4651582289 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_20 : entry false policyL457k16h16 16 16 152255 150928 4 4651570447 0 125000 = true := by
  decide +kernel

private theorem partL457k16h16_22 : entry false policyL457k16h16 16 16 150928 140392 4 4451563431 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_23 : entry false policyL457k16h16 16 16 140392 132220 4 4451508209 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_24 : entry false policyL457k16h16 16 16 132220 126349 4 4451463935 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_25 : entry false policyL457k16h16 16 16 126349 122082 4 4451431277 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_26 : entry false policyL457k16h16 16 16 122082 116326 4 4473407083 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_27 : entry false policyL457k16h16 16 16 116326 110852 4 4473373737 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_28 : entry false policyL457k16h16 16 16 110852 106576 5 4473341251 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_29 : entry false policyL457k16h16 16 16 106576 103055 5 4473315313 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_30 : entry false policyL457k16h16 16 16 103055 99316 5 4473293561 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_31 : entry false policyL457k16h16 16 16 99316 96632 5 4473270051 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_32 : entry false policyL457k16h16 16 16 96632 93843 5 4473252901 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_33 : entry false policyL457k16h16 16 16 93843 91535 5 4473234827 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_34 : entry false policyL457k16h16 16 16 91535 89507 5 4473219665 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_35 : entry false policyL457k16h16 16 16 89507 87675 5 4473206183 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_36 : entry false policyL457k16h16 16 16 87675 86241 5 4473193873 0 62500 = true := by
  decide +kernel

private theorem partL457k16h16_38 : entry false policyL457k16h16 16 16 86241 82869 5 4493184167 0 31250 = true := by
  decide +kernel

private theorem partL457k16h16_39 : entry false policyL457k16h16 16 16 82869 79048 4 697173853652 0 31250 = true := by
  decide +kernel

private theorem partL457k16h16_40 : entry false policyL457k16h16 16 16 79048 73493 4 712755842374 0 31250 = true := by
  decide +kernel

private theorem partL457k16h16_41 : entry false policyL457k16h16 16 16 73493 65293 4 735633825016 0 31250 = true := by
  decide +kernel

private theorem partL457k16h16_42 : entry false policyL457k16h16 16 16 65293 53564 4 769909797008 0 31250 = true := by
  decide +kernel

private theorem partL457k16h16_43 : entry false policyL457k16h16 16 16 53564 36918 4 820041750796 0 31250 = true := by
  decide +kernel

private theorem partL457k16h16_44 : entry false policyL457k16h16 16 16 36918 13303 4 893621667184 0 31250 = true := by
  decide +kernel

private theorem partL457k16h16_45 : entry false policyL457k16h16 16 16 13303 0 2 466356 0 31250 = true := by
  decide +kernel

private theorem chainL457k16h16_41 : ChainAt false policyL457k16h16 16 16 73493 0 31250 :=
  ChainAt.cons partL457k16h16_41 (ChainAt.cons partL457k16h16_42 (ChainAt.cons partL457k16h16_43 (ChainAt.cons partL457k16h16_44 (ChainAt.endAt partL457k16h16_45))))

private theorem partL457k16h16_46 : entry false policyL457k16h16 16 16 86241 81131 5 4695136979 31250 62500 = true := by
  decide +kernel

private theorem partL457k16h16_47 : entry false policyL457k16h16 16 16 81131 77268 5 4695097867 31250 62500 = true := by
  decide +kernel

private theorem partL457k16h16_48 : entry false policyL457k16h16 16 16 77268 73115 4 601919664504 31250 62500 = true := by
  decide +kernel

private theorem partL457k16h16_49 : entry false policyL457k16h16 16 16 73115 67285 4 618759647376 31250 62500 = true := by
  decide +kernel

private theorem partL457k16h16_50 : entry false policyL457k16h16 16 16 67285 59207 4 642645621444 31250 62500 = true := by
  decide +kernel

private theorem partL457k16h16_51 : entry false policyL457k16h16 16 16 59207 48073 4 676235581122 31250 62500 = true := by
  decide +kernel

private theorem partL457k16h16_52 : entry false policyL457k16h16 16 16 48073 32675 4 723525514264 31250 62500 = true := by
  decide +kernel

private theorem partL457k16h16_53 : entry false policyL457k16h16 16 16 32675 7503 4 593530 31250 62500 = true := by
  decide +kernel

private theorem chainL457k16h16_54 : ChainAt false policyL457k16h16 16 16 7503 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 7503) < 31250)

private theorem chainL457k16h16_49 : ChainAt false policyL457k16h16 16 16 73115 31250 62500 :=
  ChainAt.cons partL457k16h16_49 (ChainAt.cons partL457k16h16_50 (ChainAt.cons partL457k16h16_51 (ChainAt.cons partL457k16h16_52 (ChainAt.cons partL457k16h16_53 (chainL457k16h16_54)))))

private theorem chainL457k16h16_37 : ChainAt false policyL457k16h16 16 16 86241 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL457k16h16_38 (ChainAt.cons partL457k16h16_39 (ChainAt.cons partL457k16h16_40 (chainL457k16h16_41)))) (ChainAt.cons partL457k16h16_46 (ChainAt.cons partL457k16h16_47 (ChainAt.cons partL457k16h16_48 (chainL457k16h16_49))))

private theorem chainL457k16h16_27 : ChainAt false policyL457k16h16 16 16 116326 0 62500 :=
  ChainAt.cons partL457k16h16_27 (ChainAt.cons partL457k16h16_28 (ChainAt.cons partL457k16h16_29 (ChainAt.cons partL457k16h16_30 (ChainAt.cons partL457k16h16_31 (ChainAt.cons partL457k16h16_32 (ChainAt.cons partL457k16h16_33 (ChainAt.cons partL457k16h16_34 (ChainAt.cons partL457k16h16_35 (ChainAt.cons partL457k16h16_36 (chainL457k16h16_37))))))))))

private theorem partL457k16h16_55 : entry false policyL457k16h16 16 16 150928 137305 4 4651524067 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_56 : entry false policyL457k16h16 16 16 137305 124216 4 4653443281 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_57 : entry false policyL457k16h16 16 16 124216 113989 4 4673360677 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_58 : entry false policyL457k16h16 16 16 113989 107016 4 4673292019 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_59 : entry false policyL457k16h16 16 16 107016 101189 5 4673242771 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_60 : entry false policyL457k16h16 16 16 101189 96019 5 4673199873 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_61 : entry false policyL457k16h16 16 16 96019 90952 5 4673160309 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_62 : entry false policyL457k16h16 16 16 90952 87259 5 4875120197 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_63 : entry false policyL457k16h16 16 16 87259 84727 5 4875089741 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_64 : entry false policyL457k16h16 16 16 84727 82684 5 4675068087 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_65 : entry false policyL457k16h16 16 16 82684 81170 5 4675050411 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_66 : entry false policyL457k16h16 16 16 81170 79641 5 4895037307 62500 125000 = true := by
  decide +kernel

private theorem partL457k16h16_68 : entry false policyL457k16h16 16 16 79641 74874 5 4695023449 62500 93750 = true := by
  decide +kernel

private theorem partL457k16h16_69 : entry false policyL457k16h16 16 16 74874 71342 5 4694979449 62500 93750 = true := by
  decide +kernel

private theorem partL457k16h16_70 : entry false policyL457k16h16 16 16 71342 67321 5 461037401652 62500 93750 = true := by
  decide +kernel

private theorem partL457k16h16_71 : entry false policyL457k16h16 16 16 67321 61806 5 476875376784 62500 93750 = true := by
  decide +kernel

private theorem partL457k16h16_72 : entry false policyL457k16h16 16 16 61806 54591 4 547825388122 62500 93750 = true := by
  decide +kernel

private theorem partL457k16h16_73 : entry false policyL457k16h16 16 16 54591 44861 4 753764 62500 93750 = true := by
  decide +kernel

private theorem partL457k16h16_74 : entry false policyL457k16h16 16 16 44861 28931 4 613116 62500 93750 = true := by
  decide +kernel

private theorem chainL457k16h16_75 : ChainAt false policyL457k16h16 16 16 28931 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 28931) < 62500)

private theorem chainL457k16h16_74 : ChainAt false policyL457k16h16 16 16 44861 62500 93750 :=
  ChainAt.cons partL457k16h16_74 (chainL457k16h16_75)

private theorem partL457k16h16_76 : entry false policyL457k16h16 16 16 79641 73318 5 4894945335 93750 125000 = true := by
  decide +kernel

private theorem partL457k16h16_77 : entry false policyL457k16h16 16 16 73318 68647 5 4694874133 93750 125000 = true := by
  decide +kernel

private theorem partL457k16h16_78 : entry false policyL457k16h16 16 16 68647 65032 5 4694816477 93750 125000 = true := by
  decide +kernel

private theorem partL457k16h16_79 : entry false policyL457k16h16 16 16 65032 60434 5 371073134246 93750 125000 = true := by
  decide +kernel

private theorem partL457k16h16_80 : entry false policyL457k16h16 16 16 60434 53229 5 694596 93750 125000 = true := by
  decide +kernel

private theorem partL457k16h16_81 : entry false policyL457k16h16 16 16 53229 39457 5 562394 93750 125000 = true := by
  decide +kernel

private theorem chainL457k16h16_82 : ChainAt false policyL457k16h16 16 16 39457 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 39457) < 93750)

private theorem chainL457k16h16_67 : ChainAt false policyL457k16h16 16 16 79641 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL457k16h16_68 (ChainAt.cons partL457k16h16_69 (ChainAt.cons partL457k16h16_70 (ChainAt.cons partL457k16h16_71 (ChainAt.cons partL457k16h16_72 (ChainAt.cons partL457k16h16_73 (chainL457k16h16_74))))))) (ChainAt.cons partL457k16h16_76 (ChainAt.cons partL457k16h16_77 (ChainAt.cons partL457k16h16_78 (ChainAt.cons partL457k16h16_79 (ChainAt.cons partL457k16h16_80 (ChainAt.cons partL457k16h16_81 (chainL457k16h16_82)))))))

private theorem chainL457k16h16_60 : ChainAt false policyL457k16h16 16 16 101189 62500 125000 :=
  ChainAt.cons partL457k16h16_60 (ChainAt.cons partL457k16h16_61 (ChainAt.cons partL457k16h16_62 (ChainAt.cons partL457k16h16_63 (ChainAt.cons partL457k16h16_64 (ChainAt.cons partL457k16h16_65 (ChainAt.cons partL457k16h16_66 (chainL457k16h16_67)))))))

private theorem chainL457k16h16_21 : ChainAt false policyL457k16h16 16 16 150928 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL457k16h16_22 (ChainAt.cons partL457k16h16_23 (ChainAt.cons partL457k16h16_24 (ChainAt.cons partL457k16h16_25 (ChainAt.cons partL457k16h16_26 (chainL457k16h16_27)))))) (ChainAt.cons partL457k16h16_55 (ChainAt.cons partL457k16h16_56 (ChainAt.cons partL457k16h16_57 (ChainAt.cons partL457k16h16_58 (ChainAt.cons partL457k16h16_59 (chainL457k16h16_60))))))

private theorem chainL457k16h16_13 : ChainAt false policyL457k16h16 16 16 176923 0 125000 :=
  ChainAt.cons partL457k16h16_13 (ChainAt.cons partL457k16h16_14 (ChainAt.cons partL457k16h16_15 (ChainAt.cons partL457k16h16_16 (ChainAt.cons partL457k16h16_17 (ChainAt.cons partL457k16h16_18 (ChainAt.cons partL457k16h16_19 (ChainAt.cons partL457k16h16_20 (chainL457k16h16_21))))))))

private theorem partL457k16h16_83 : entry false policyL457k16h16 16 16 204315 186257 4 5251787191 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_84 : entry false policyL457k16h16 16 16 186257 173645 4 5051689251 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_85 : entry false policyL457k16h16 16 16 173645 162213 4 4851616621 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_86 : entry false policyL457k16h16 16 16 162213 152989 4 4851547449 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_87 : entry false policyL457k16h16 16 16 152989 143655 4 4853488807 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_88 : entry false policyL457k16h16 16 16 143655 132833 4 4853426465 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_89 : entry false policyL457k16h16 16 16 132833 124370 4 4853349729 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_90 : entry false policyL457k16h16 16 16 124370 118003 4 4853285729 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_91 : entry false policyL457k16h16 16 16 118003 113659 4 4853234815 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_92 : entry false policyL457k16h16 16 16 113659 110827 4 4853198493 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_93 : entry false policyL457k16h16 16 16 110827 108833 4 4873174057 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_94 : entry false policyL457k16h16 16 16 108833 107114 4 4873156439 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_95 : entry false policyL457k16h16 16 16 107114 105355 5 4875140969 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_96 : entry false policyL457k16h16 16 16 105355 103321 5 5075125049 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_97 : entry false policyL457k16h16 16 16 103321 100804 5 4875105829 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_98 : entry false policyL457k16h16 16 16 100804 97291 5 4875081681 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_99 : entry false policyL457k16h16 16 16 97291 93696 5 4875046741 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_100 : entry false policyL457k16h16 16 16 93696 90011 5 4875009299 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_101 : entry false policyL457k16h16 16 16 90011 85791 5 4874968873 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_102 : entry false policyL457k16h16 16 16 85791 81040 5 4874919539 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_103 : entry false policyL457k16h16 16 16 81040 75528 5 4894859179 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_104 : entry false policyL457k16h16 16 16 75528 69638 5 4894780423 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_105 : entry false policyL457k16h16 16 16 69638 63087 5 4896680265 125000 250000 = true := by
  decide +kernel

private theorem partL457k16h16_106 : entry false policyL457k16h16 16 16 63087 51713 5 265234788362 125000 250000 = true := by
  decide +kernel

private theorem chainL457k16h16_107 : ChainAt false policyL457k16h16 16 16 51713 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 51713) < 125000)

private theorem chainL457k16h16_100 : ChainAt false policyL457k16h16 16 16 93696 125000 250000 :=
  ChainAt.cons partL457k16h16_100 (ChainAt.cons partL457k16h16_101 (ChainAt.cons partL457k16h16_102 (ChainAt.cons partL457k16h16_103 (ChainAt.cons partL457k16h16_104 (ChainAt.cons partL457k16h16_105 (ChainAt.cons partL457k16h16_106 (chainL457k16h16_107)))))))

private theorem chainL457k16h16_86 : ChainAt false policyL457k16h16 16 16 162213 125000 250000 :=
  ChainAt.cons partL457k16h16_86 (ChainAt.cons partL457k16h16_87 (ChainAt.cons partL457k16h16_88 (ChainAt.cons partL457k16h16_89 (ChainAt.cons partL457k16h16_90 (ChainAt.cons partL457k16h16_91 (ChainAt.cons partL457k16h16_92 (ChainAt.cons partL457k16h16_93 (ChainAt.cons partL457k16h16_94 (ChainAt.cons partL457k16h16_95 (ChainAt.cons partL457k16h16_96 (ChainAt.cons partL457k16h16_97 (ChainAt.cons partL457k16h16_98 (ChainAt.cons partL457k16h16_99 (chainL457k16h16_100))))))))))))))

private theorem chainL457k16h16_9 : ChainAt false policyL457k16h16 16 16 204315 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL457k16h16_10 (ChainAt.cons partL457k16h16_11 (ChainAt.cons partL457k16h16_12 (chainL457k16h16_13)))) (ChainAt.cons partL457k16h16_83 (ChainAt.cons partL457k16h16_84 (ChainAt.cons partL457k16h16_85 (chainL457k16h16_86))))

private theorem partL457k16h16_108 : entry false policyL457k16h16 16 16 242221 218259 4 1962923 250000 500000 = true := by
  decide +kernel

private theorem partL457k16h16_109 : entry false policyL457k16h16 16 16 218259 201298 4 5653830557 250000 500000 = true := by
  decide +kernel

private theorem partL457k16h16_110 : entry false policyL457k16h16 16 16 201298 189237 4 5451723205 250000 500000 = true := by
  decide +kernel

private theorem partL457k16h16_111 : entry false policyL457k16h16 16 16 189237 183567 4 5453640849 250000 500000 = true := by
  decide +kernel

private theorem partL457k16h16_112 : entry false policyL457k16h16 16 16 183567 173588 4 5253599783 250000 500000 = true := by
  decide +kernel

private theorem partL457k16h16_113 : entry false policyL457k16h16 16 16 173588 158590 4 5253523865 250000 500000 = true := by
  decide +kernel

private theorem partL457k16h16_114 : entry false policyL457k16h16 16 16 158590 140173 4 5053397433 250000 500000 = true := by
  decide +kernel

private theorem partL457k16h16_115 : entry false policyL457k16h16 16 16 140173 121127 4 5055212031 250000 500000 = true := by
  decide +kernel

private theorem partL457k16h16_116 : entry false policyL457k16h16 16 16 121127 103683 5 938629 250000 500000 = true := by
  decide +kernel

private theorem chainL457k16h16_117 : ChainAt false policyL457k16h16 16 16 103683 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 103683) < 250000)

private theorem chainL457k16h16_3 : ChainAt false policyL457k16h16 16 16 242221 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL457k16h16_4 (ChainAt.cons partL457k16h16_5 (ChainAt.cons partL457k16h16_6 (ChainAt.cons partL457k16h16_7 (ChainAt.cons partL457k16h16_8 (chainL457k16h16_9)))))) (ChainAt.cons partL457k16h16_108 (ChainAt.cons partL457k16h16_109 (ChainAt.cons partL457k16h16_110 (ChainAt.cons partL457k16h16_111 (ChainAt.cons partL457k16h16_112 (ChainAt.cons partL457k16h16_113 (ChainAt.cons partL457k16h16_114 (ChainAt.cons partL457k16h16_115 (ChainAt.cons partL457k16h16_116 (chainL457k16h16_117))))))))))

private theorem partL457k16h16_118 : entry false policyL457k16h16 16 16 254000 224398 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL457k16h16_119 : entry false policyL457k16h16 16 16 224398 187689 4 1773357 500000 1000000 = true := by
  decide +kernel

private theorem partL457k16h16_120 : entry false policyL457k16h16 16 16 187689 138802 4 1059993 500000 1000000 = true := by
  decide +kernel

private theorem chainL457k16h16_121 : ChainAt false policyL457k16h16 16 16 138802 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 138802) < 500000)

private theorem chainL457k16h16_0 : ChainAt false policyL457k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL457k16h16_1 (ChainAt.cons partL457k16h16_2 (chainL457k16h16_3))) (ChainAt.cons partL457k16h16_118 (ChainAt.cons partL457k16h16_119 (ChainAt.cons partL457k16h16_120 (chainL457k16h16_121))))

private theorem coverL457k16h16 : Covers false policyL457k16h16 16 16 :=
  chainL457k16h16_0

theorem rangeL457k16h16 : Section 457 462 16 16 :=
  section_of (N:=457) (M:=462) (k:=16) (H:=16) (p:=12113) (u:=104577) (P:=35781) coverL457k16h16 tollL457k16h16 gainL457k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
