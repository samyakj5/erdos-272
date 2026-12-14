module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 474, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k17h17 : Mid.Policy := ⟨450, 474, 36, 17, 13692, 105023, false⟩

private theorem gainS450k17h17 : WorstPoint.Gram.checkGain true 17 41268 450 25 = true := by
  decide +kernel

private theorem tollS450k17h17 : WorstPoint.crestToll policyS450k17h17 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k17h17_1 : entry true policyS450k17h17 17 17 254000 248755 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partS450k17h17_3 : entry true policyS450k17h17 17 17 248755 233729 5 6054006055 0 250000 = true := by
  decide +kernel

private theorem partS450k17h17_4 : entry true policyS450k17h17 17 17 233729 227828 5 5855944677 0 250000 = true := by
  decide +kernel

private theorem partS450k17h17_5 : entry true policyS450k17h17 17 17 227828 222816 4 5855920109 0 250000 = true := by
  decide +kernel

private theorem partS450k17h17_6 : entry true policyS450k17h17 17 17 222816 218076 5 5853898989 0 250000 = true := by
  decide +kernel

private theorem partS450k17h17_7 : entry true policyS450k17h17 17 17 218076 216386 5 5655878601 0 250000 = true := by
  decide +kernel

private theorem partS450k17h17_9 : entry true policyS450k17h17 17 17 216386 205819 5 5453871147 0 125000 = true := by
  decide +kernel

private theorem partS450k17h17_10 : entry true policyS450k17h17 17 17 205819 200061 5 5453825145 0 125000 = true := by
  decide +kernel

private theorem partS450k17h17_11 : entry true policyS450k17h17 17 17 200061 197734 5 5453799581 0 125000 = true := by
  decide +kernel

private theorem partS450k17h17_12 : entry true policyS450k17h17 17 17 197734 195507 5 5253788945 0 125000 = true := by
  decide +kernel

private theorem partS450k17h17_13 : entry true policyS450k17h17 17 17 195507 194121 5 5251778899 0 125000 = true := by
  decide +kernel

private theorem partS450k17h17_15 : entry true policyS450k17h17 17 17 194121 184306 5 5253772621 0 62500 = true := by
  decide +kernel

private theorem partS450k17h17_16 : entry true policyS450k17h17 17 17 184306 175733 5 5253727489 0 62500 = true := by
  decide +kernel

private theorem partS450k17h17_17 : entry true policyS450k17h17 17 17 175733 168877 5 5053686875 0 62500 = true := by
  decide +kernel

private theorem partS450k17h17_18 : entry true policyS450k17h17 17 17 168877 163753 5 5053653839 0 62500 = true := by
  decide +kernel

private theorem partS450k17h17_19 : entry true policyS450k17h17 17 17 163753 158967 5 5053628711 0 62500 = true := by
  decide +kernel

private theorem partS450k17h17_20 : entry true policyS450k17h17 17 17 158967 154687 5 5053604881 0 62500 = true := by
  decide +kernel

private theorem partS450k17h17_21 : entry true policyS450k17h17 17 17 154687 152511 5 5053583265 0 62500 = true := by
  decide +kernel

private theorem partS450k17h17_22 : entry true policyS450k17h17 17 17 152511 150336 5 5053572161 0 62500 = true := by
  decide +kernel

private theorem partS450k17h17_24 : entry true policyS450k17h17 17 17 150336 143941 5 4853560781 0 31250 = true := by
  decide +kernel

private theorem partS450k17h17_25 : entry true policyS450k17h17 17 17 143941 138977 5 4873527457 0 31250 = true := by
  decide +kernel

private theorem partS450k17h17_26 : entry true policyS450k17h17 17 17 138977 132574 5 409067905252 0 31250 = true := by
  decide +kernel

private theorem partS450k17h17_27 : entry true policyS450k17h17 17 17 132574 123356 5 431871893300 0 31250 = true := by
  decide +kernel

private theorem partS450k17h17_28 : entry true policyS450k17h17 17 17 123356 110380 5 465117875000 0 31250 = true := by
  decide +kernel

private theorem partS450k17h17_29 : entry true policyS450k17h17 17 17 110380 91819 5 512785846724 0 31250 = true := by
  decide +kernel

private theorem partS450k17h17_30 : entry true policyS450k17h17 17 17 91819 67564 4 636109853176 0 31250 = true := by
  decide +kernel

private theorem partS450k17h17_31 : entry true policyS450k17h17 17 17 67564 37192 4 734031778754 0 31250 = true := by
  decide +kernel

private theorem partS450k17h17_32 : entry true policyS450k17h17 17 17 37192 0 4 864133640542 0 31250 = true := by
  decide +kernel

private theorem chainS450k17h17_27 : ChainAt true policyS450k17h17 17 17 132574 0 31250 :=
  ChainAt.cons partS450k17h17_27 (ChainAt.cons partS450k17h17_28 (ChainAt.cons partS450k17h17_29 (ChainAt.cons partS450k17h17_30 (ChainAt.cons partS450k17h17_31 (ChainAt.endAt partS450k17h17_32)))))

private theorem partS450k17h17_33 : entry true policyS450k17h17 17 17 150336 141514 5 5053542003 31250 62500 = true := by
  decide +kernel

private theorem partS450k17h17_34 : entry true policyS450k17h17 17 17 141514 135180 5 5075493185 31250 62500 = true := by
  decide +kernel

private theorem partS450k17h17_35 : entry true policyS450k17h17 17 17 135180 127234 5 308971760952 31250 62500 = true := by
  decide +kernel

private theorem partS450k17h17_36 : entry true policyS450k17h17 17 17 127234 115362 5 337095742374 31250 62500 = true := by
  decide +kernel

private theorem partS450k17h17_37 : entry true policyS450k17h17 17 17 115362 98763 5 379783712074 31250 62500 = true := by
  decide +kernel

private theorem partS450k17h17_38 : entry true policyS450k17h17 17 17 98763 76890 5 440893663432 31250 62500 = true := by
  decide +kernel

private theorem partS450k17h17_39 : entry true policyS450k17h17 17 17 76890 49595 5 524187583728 31250 62500 = true := by
  decide +kernel

private theorem partS450k17h17_40 : entry true policyS450k17h17 17 17 49595 16520 5 633113440496 31250 62500 = true := by
  decide +kernel

private theorem partS450k17h17_41 : entry true policyS450k17h17 17 17 16520 0 2 202506 31250 62500 = true := by
  decide +kernel

private theorem chainS450k17h17_36 : ChainAt true policyS450k17h17 17 17 127234 31250 62500 :=
  ChainAt.cons partS450k17h17_36 (ChainAt.cons partS450k17h17_37 (ChainAt.cons partS450k17h17_38 (ChainAt.cons partS450k17h17_39 (ChainAt.cons partS450k17h17_40 (ChainAt.endAt partS450k17h17_41)))))

private theorem chainS450k17h17_23 : ChainAt true policyS450k17h17 17 17 150336 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS450k17h17_24 (ChainAt.cons partS450k17h17_25 (ChainAt.cons partS450k17h17_26 (chainS450k17h17_27)))) (ChainAt.cons partS450k17h17_33 (ChainAt.cons partS450k17h17_34 (ChainAt.cons partS450k17h17_35 (chainS450k17h17_36))))

private theorem partS450k17h17_42 : entry true policyS450k17h17 17 17 194121 181530 5 5253754377 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_43 : entry true policyS450k17h17 17 17 181530 170821 5 5253690923 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_44 : entry true policyS450k17h17 17 17 170821 161942 5 5053634641 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_45 : entry true policyS450k17h17 17 17 161942 154957 5 5053586501 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_46 : entry true policyS450k17h17 17 17 154957 149161 5 5053547477 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_47 : entry true policyS450k17h17 17 17 149161 144595 5 5053514257 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_48 : entry true policyS450k17h17 17 17 144595 141277 5 5055487515 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_49 : entry true policyS450k17h17 17 17 141277 138272 5 5053467741 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_50 : entry true policyS450k17h17 17 17 138272 134548 5 5075449601 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_51 : entry true policyS450k17h17 17 17 134548 130070 5 5075426739 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_52 : entry true policyS450k17h17 17 17 130070 124609 5 214537608160 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_53 : entry true policyS450k17h17 17 17 124609 117203 5 233733592296 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_54 : entry true policyS450k17h17 17 17 117203 107768 5 260029569382 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_55 : entry true policyS450k17h17 17 17 107768 95091 5 293983537496 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_56 : entry true policyS450k17h17 17 17 95091 79283 5 340445488816 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_57 : entry true policyS450k17h17 17 17 79283 60690 5 399823415348 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_58 : entry true policyS450k17h17 17 17 60690 36810 5 827614 62500 125000 = true := by
  decide +kernel

private theorem partS450k17h17_59 : entry true policyS450k17h17 17 17 36810 0 4 453398 62500 125000 = true := by
  decide +kernel

private theorem chainS450k17h17_54 : ChainAt true policyS450k17h17 17 17 117203 62500 125000 :=
  ChainAt.cons partS450k17h17_54 (ChainAt.cons partS450k17h17_55 (ChainAt.cons partS450k17h17_56 (ChainAt.cons partS450k17h17_57 (ChainAt.cons partS450k17h17_58 (ChainAt.endAt partS450k17h17_59)))))

private theorem chainS450k17h17_14 : ChainAt true policyS450k17h17 17 17 194121 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS450k17h17_15 (ChainAt.cons partS450k17h17_16 (ChainAt.cons partS450k17h17_17 (ChainAt.cons partS450k17h17_18 (ChainAt.cons partS450k17h17_19 (ChainAt.cons partS450k17h17_20 (ChainAt.cons partS450k17h17_21 (ChainAt.cons partS450k17h17_22 (chainS450k17h17_23))))))))) (ChainAt.cons partS450k17h17_42 (ChainAt.cons partS450k17h17_43 (ChainAt.cons partS450k17h17_44 (ChainAt.cons partS450k17h17_45 (ChainAt.cons partS450k17h17_46 (ChainAt.cons partS450k17h17_47 (ChainAt.cons partS450k17h17_48 (ChainAt.cons partS450k17h17_49 (ChainAt.cons partS450k17h17_50 (ChainAt.cons partS450k17h17_51 (ChainAt.cons partS450k17h17_52 (ChainAt.cons partS450k17h17_53 (chainS450k17h17_54)))))))))))))

private theorem chainS450k17h17_13 : ChainAt true policyS450k17h17 17 17 195507 0 125000 :=
  ChainAt.cons partS450k17h17_13 (chainS450k17h17_14)

private theorem partS450k17h17_60 : entry true policyS450k17h17 17 17 216386 202659 5 5655849579 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_61 : entry true policyS450k17h17 17 17 202659 194231 4 5453778691 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_62 : entry true policyS450k17h17 17 17 194231 185655 5 5453733613 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_63 : entry true policyS450k17h17 17 17 185655 181004 5 5453686281 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_64 : entry true policyS450k17h17 17 17 181004 175607 5 5253659741 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_65 : entry true policyS450k17h17 17 17 175607 170670 5 5255628543 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_66 : entry true policyS450k17h17 17 17 170670 167170 5 5255599367 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_67 : entry true policyS450k17h17 17 17 167170 164350 5 5255578293 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_68 : entry true policyS450k17h17 17 17 164350 162925 5 5255561063 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_69 : entry true policyS450k17h17 17 17 162925 161584 5 5255552269 125000 250000 = true := by
  decide +kernel

private theorem partS450k17h17_71 : entry true policyS450k17h17 17 17 161584 153111 5 5053543737 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_72 : entry true policyS450k17h17 17 17 153111 144969 5 5055489803 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_73 : entry true policyS450k17h17 17 17 144969 136576 5 5255435843 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_74 : entry true policyS450k17h17 17 17 136576 129758 5 5275377289 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_75 : entry true policyS450k17h17 17 17 129758 124464 5 5275327341 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_76 : entry true policyS450k17h17 17 17 124464 118250 5 12691294300 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_77 : entry true policyS450k17h17 17 17 118250 110423 5 34213266198 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_78 : entry true policyS450k17h17 17 17 110423 100457 5 61611227252 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_79 : entry true policyS450k17h17 17 17 100457 88175 5 96981170402 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_80 : entry true policyS450k17h17 17 17 88175 72461 5 942970 125000 187500 = true := by
  decide +kernel

private theorem partS450k17h17_81 : entry true policyS450k17h17 17 17 72461 47994 5 726038 125000 187500 = true := by
  decide +kernel

private theorem chainS450k17h17_82 : ChainAt true policyS450k17h17 17 17 47994 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 47994) < 125000)

private theorem chainS450k17h17_78 : ChainAt true policyS450k17h17 17 17 110423 125000 187500 :=
  ChainAt.cons partS450k17h17_78 (ChainAt.cons partS450k17h17_79 (ChainAt.cons partS450k17h17_80 (ChainAt.cons partS450k17h17_81 (chainS450k17h17_82))))

private theorem partS450k17h17_83 : entry true policyS450k17h17 17 17 161584 147708 5 5255492491 187500 250000 = true := by
  decide +kernel

private theorem partS450k17h17_84 : entry true policyS450k17h17 17 17 147708 136222 5 5255387231 187500 250000 = true := by
  decide +kernel

private theorem partS450k17h17_85 : entry true policyS450k17h17 17 17 136222 126603 5 5275290913 187500 250000 = true := by
  decide +kernel

private theorem partS450k17h17_86 : entry true policyS450k17h17 17 17 126603 118637 5 5275201531 187500 250000 = true := by
  decide +kernel

private theorem partS450k17h17_87 : entry true policyS450k17h17 17 17 118637 111000 5 1114042 187500 250000 = true := by
  decide +kernel

private theorem partS450k17h17_88 : entry true policyS450k17h17 17 17 111000 100589 5 1025466 187500 250000 = true := by
  decide +kernel

private theorem partS450k17h17_89 : entry true policyS450k17h17 17 17 100589 83763 5 880050 187500 250000 = true := by
  decide +kernel

private theorem chainS450k17h17_90 : ChainAt true policyS450k17h17 17 17 83763 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 83763) < 187500)

private theorem chainS450k17h17_70 : ChainAt true policyS450k17h17 17 17 161584 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partS450k17h17_71 (ChainAt.cons partS450k17h17_72 (ChainAt.cons partS450k17h17_73 (ChainAt.cons partS450k17h17_74 (ChainAt.cons partS450k17h17_75 (ChainAt.cons partS450k17h17_76 (ChainAt.cons partS450k17h17_77 (chainS450k17h17_78)))))))) (ChainAt.cons partS450k17h17_83 (ChainAt.cons partS450k17h17_84 (ChainAt.cons partS450k17h17_85 (ChainAt.cons partS450k17h17_86 (ChainAt.cons partS450k17h17_87 (ChainAt.cons partS450k17h17_88 (ChainAt.cons partS450k17h17_89 (chainS450k17h17_90))))))))

private theorem chainS450k17h17_64 : ChainAt true policyS450k17h17 17 17 181004 125000 250000 :=
  ChainAt.cons partS450k17h17_64 (ChainAt.cons partS450k17h17_65 (ChainAt.cons partS450k17h17_66 (ChainAt.cons partS450k17h17_67 (ChainAt.cons partS450k17h17_68 (ChainAt.cons partS450k17h17_69 (chainS450k17h17_70))))))

private theorem chainS450k17h17_8 : ChainAt true policyS450k17h17 17 17 216386 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k17h17_9 (ChainAt.cons partS450k17h17_10 (ChainAt.cons partS450k17h17_11 (ChainAt.cons partS450k17h17_12 (chainS450k17h17_13))))) (ChainAt.cons partS450k17h17_60 (ChainAt.cons partS450k17h17_61 (ChainAt.cons partS450k17h17_62 (ChainAt.cons partS450k17h17_63 (chainS450k17h17_64)))))

private theorem partS450k17h17_91 : entry true policyS450k17h17 17 17 248755 224155 5 1998347 250000 500000 = true := by
  decide +kernel

private theorem partS450k17h17_92 : entry true policyS450k17h17 17 17 224155 208877 5 6055866223 250000 500000 = true := by
  decide +kernel

private theorem partS450k17h17_93 : entry true policyS450k17h17 17 17 208877 202120 4 5855772613 250000 500000 = true := by
  decide +kernel

private theorem partS450k17h17_94 : entry true policyS450k17h17 17 17 202120 194577 5 5855729019 250000 500000 = true := by
  decide +kernel

private theorem partS450k17h17_95 : entry true policyS450k17h17 17 17 194577 190401 5 5653678229 250000 500000 = true := by
  decide +kernel

private theorem partS450k17h17_96 : entry true policyS450k17h17 17 17 190401 188089 5 5653649257 250000 500000 = true := by
  decide +kernel

private theorem partS450k17h17_98 : entry true policyS450k17h17 17 17 188089 177452 5 5453632695 250000 375000 = true := by
  decide +kernel

private theorem partS450k17h17_99 : entry true policyS450k17h17 17 17 177452 164665 5 5455554119 250000 375000 = true := by
  decide +kernel

private theorem partS450k17h17_100 : entry true policyS450k17h17 17 17 164665 152018 5 5455451009 250000 375000 = true := by
  decide +kernel

private theorem partS450k17h17_101 : entry true policyS450k17h17 17 17 152018 141472 5 5455336463 250000 375000 = true := by
  decide +kernel

private theorem partS450k17h17_102 : entry true policyS450k17h17 17 17 141472 130196 5 5455227081 250000 375000 = true := by
  decide +kernel

private theorem partS450k17h17_103 : entry true policyS450k17h17 17 17 130196 117445 5 5475087655 250000 375000 = true := by
  decide +kernel

private theorem partS450k17h17_104 : entry true policyS450k17h17 17 17 117445 99444 5 864334 250000 375000 = true := by
  decide +kernel

private theorem chainS450k17h17_105 : ChainAt true policyS450k17h17 17 17 99444 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 99444) < 250000)

private theorem chainS450k17h17_101 : ChainAt true policyS450k17h17 17 17 152018 250000 375000 :=
  ChainAt.cons partS450k17h17_101 (ChainAt.cons partS450k17h17_102 (ChainAt.cons partS450k17h17_103 (ChainAt.cons partS450k17h17_104 (chainS450k17h17_105))))

private theorem partS450k17h17_106 : entry true policyS450k17h17 17 17 188089 169051 5 1511259 375000 500000 = true := by
  decide +kernel

private theorem partS450k17h17_107 : entry true policyS450k17h17 17 17 169051 147008 5 1272029 375000 500000 = true := by
  decide +kernel

private theorem chainS450k17h17_108 : ChainAt true policyS450k17h17 17 17 147008 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 147008) < 375000)

private theorem chainS450k17h17_97 : ChainAt true policyS450k17h17 17 17 188089 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS450k17h17_98 (ChainAt.cons partS450k17h17_99 (ChainAt.cons partS450k17h17_100 (chainS450k17h17_101)))) (ChainAt.cons partS450k17h17_106 (ChainAt.cons partS450k17h17_107 (chainS450k17h17_108)))

private theorem chainS450k17h17_2 : ChainAt true policyS450k17h17 17 17 248755 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS450k17h17_3 (ChainAt.cons partS450k17h17_4 (ChainAt.cons partS450k17h17_5 (ChainAt.cons partS450k17h17_6 (ChainAt.cons partS450k17h17_7 (chainS450k17h17_8)))))) (ChainAt.cons partS450k17h17_91 (ChainAt.cons partS450k17h17_92 (ChainAt.cons partS450k17h17_93 (ChainAt.cons partS450k17h17_94 (ChainAt.cons partS450k17h17_95 (ChainAt.cons partS450k17h17_96 (chainS450k17h17_97)))))))

private theorem partS450k17h17_109 : entry true policyS450k17h17 17 17 254000 229520 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS450k17h17_110 : entry true policyS450k17h17 17 17 229520 200355 5 1824953 500000 1000000 = true := by
  decide +kernel

private theorem partS450k17h17_111 : entry true policyS450k17h17 17 17 200355 165229 5 1458521 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k17h17_112 : ChainAt true policyS450k17h17 17 17 165229 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 165229) < 500000)

private theorem chainS450k17h17_0 : ChainAt true policyS450k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k17h17_1 (chainS450k17h17_2)) (ChainAt.cons partS450k17h17_109 (ChainAt.cons partS450k17h17_110 (ChainAt.cons partS450k17h17_111 (chainS450k17h17_112))))

private theorem coverS450k17h17 : Covers true policyS450k17h17 17 17 :=
  chainS450k17h17_0

theorem rangeS450k17h17 : Section true 450 474 17 17 :=
  section_of (N:=450) (M:=474) (k:=17) (H:=17) (p:=13692) (u:=105023) (P:=41268) coverS450k17h17 tollS450k17h17 gainS450k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
