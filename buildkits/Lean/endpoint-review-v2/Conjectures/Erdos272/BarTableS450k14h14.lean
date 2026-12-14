module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 450 to 474, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS450k14h14 : Mid.Policy := ⟨450, 474, 36, 14, 12464, 100630, false⟩

private theorem gainS450k14h14 : WorstPoint.Gram.checkGain true 14 32940 450 25 = true := by
  decide +kernel

private theorem tollS450k14h14 : WorstPoint.crestToll policyS450k14h14 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS450k14h14_1 : entry true policyS450k14h14 14 14 254000 244659 3 1999 0 500000 = true := by
  decide +kernel

private theorem partS450k14h14_3 : entry true policyS450k14h14 14 14 244659 229685 3 1983523 0 250000 = true := by
  decide +kernel

private theorem partS450k14h14_4 : entry true policyS450k14h14 14 14 229685 215244 3 5451927471 0 250000 = true := by
  decide +kernel

private theorem partS450k14h14_5 : entry true policyS450k14h14 14 14 215244 206001 3 5251866027 0 250000 = true := by
  decide +kernel

private theorem partS450k14h14_6 : entry true policyS450k14h14 14 14 206001 201468 3 5251825745 0 250000 = true := by
  decide +kernel

private theorem partS450k14h14_7 : entry true policyS450k14h14 14 14 201468 199160 3 5251805659 0 250000 = true := by
  decide +kernel

private theorem partS450k14h14_9 : entry true policyS450k14h14 14 14 199160 186709 3 5051795145 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_10 : entry true policyS450k14h14 14 14 186709 178266 3 4851738245 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_11 : entry true policyS450k14h14 14 14 178266 168959 3 4651698515 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_12 : entry true policyS450k14h14 14 14 168959 162046 3 4651653837 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_13 : entry true policyS450k14h14 14 14 162046 156487 3 4449619647 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_14 : entry true policyS450k14h14 14 14 156487 152254 3 4451591789 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_15 : entry true policyS450k14h14 14 14 152254 148364 4 4449570239 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_16 : entry true policyS450k14h14 14 14 148364 145229 4 4451550173 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_17 : entry true policyS450k14h14 14 14 145229 142485 4 4451533809 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_18 : entry true policyS450k14h14 14 14 142485 140284 4 4451519339 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_19 : entry true policyS450k14h14 14 14 140284 139069 4 4451507633 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_20 : entry true policyS450k14h14 14 14 139069 137538 4 4451501131 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_21 : entry true policyS450k14h14 14 14 137538 136291 4 4451492897 0 125000 = true := by
  decide +kernel

private theorem partS450k14h14_23 : entry true policyS450k14h14 14 14 136291 124451 4 4251485957 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_24 : entry true policyS450k14h14 14 14 124451 113421 4 4451420557 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_25 : entry true policyS450k14h14 14 14 113421 100423 4 4451356573 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_26 : entry true policyS450k14h14 14 14 100423 90084 4 4471277055 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_27 : entry true policyS450k14h14 14 14 90084 82656 4 4473210033 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_28 : entry true policyS450k14h14 14 14 82656 77573 4 4473159473 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_29 : entry true policyS450k14h14 14 14 77573 74078 4 4473123551 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_30 : entry true policyS450k14h14 14 14 74078 71637 5 4473098165 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_31 : entry true policyS450k14h14 14 14 71637 69800 5 4273079877 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_32 : entry true policyS450k14h14 14 14 69800 67754 5 4473066261 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_33 : entry true policyS450k14h14 14 14 67754 66297 5 4493050677 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_34 : entry true policyS450k14h14 14 14 66297 65013 5 4493039423 0 62500 = true := by
  decide +kernel

private theorem partS450k14h14_36 : entry true policyS450k14h14 14 14 65013 60716 5 4293029199 0 31250 = true := by
  decide +kernel

private theorem partS450k14h14_37 : entry true policyS450k14h14 14 14 60716 57106 5 4292994919 0 31250 = true := by
  decide +kernel

private theorem partS450k14h14_38 : entry true policyS450k14h14 14 14 57106 54298 5 4292965169 0 31250 = true := by
  decide +kernel

private theorem partS450k14h14_39 : entry true policyS450k14h14 14 14 54298 52344 5 4292941371 0 31250 = true := by
  decide +kernel

private theorem partS450k14h14_40 : entry true policyS450k14h14 14 14 52344 50620 5 4292924447 0 31250 = true := by
  decide +kernel

private theorem partS450k14h14_41 : entry true policyS450k14h14 14 14 50620 49385 5 4292909249 0 31250 = true := by
  decide +kernel

private theorem partS450k14h14_43 : entry true policyS450k14h14 14 14 49385 44511 4 832103726012 0 15625 = true := by
  decide +kernel

private theorem partS450k14h14_44 : entry true policyS450k14h14 14 14 44511 36523 4 853481702386 0 15625 = true := by
  decide +kernel

private theorem partS450k14h14_45 : entry true policyS450k14h14 14 14 36523 23010 4 889075658514 0 15625 = true := by
  decide +kernel

private theorem partS450k14h14_46 : entry true policyS450k14h14 14 14 23010 0 4 950967562728 0 15625 = true := by
  decide +kernel

private theorem partS450k14h14_47 : entry true policyS450k14h14 14 14 49385 45704 4 771753624174 15625 31250 = true := by
  decide +kernel

private theorem partS450k14h14_48 : entry true policyS450k14h14 14 14 45704 39688 4 787713603220 15625 31250 = true := by
  decide +kernel

private theorem partS450k14h14_49 : entry true policyS450k14h14 14 14 39688 29721 4 814097565178 15625 31250 = true := by
  decide +kernel

private theorem partS450k14h14_50 : entry true policyS450k14h14 14 14 29721 12850 4 858677487812 15625 31250 = true := by
  decide +kernel

private theorem partS450k14h14_51 : entry true policyS450k14h14 14 14 12850 0 2 321868 15625 31250 = true := by
  decide +kernel

private theorem chainS450k14h14_42 : ChainAt true policyS450k14h14 14 14 49385 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partS450k14h14_43 (ChainAt.cons partS450k14h14_44 (ChainAt.cons partS450k14h14_45 (ChainAt.endAt partS450k14h14_46)))) (ChainAt.cons partS450k14h14_47 (ChainAt.cons partS450k14h14_48 (ChainAt.cons partS450k14h14_49 (ChainAt.cons partS450k14h14_50 (ChainAt.endAt partS450k14h14_51)))))

private theorem chainS450k14h14_41 : ChainAt true policyS450k14h14 14 14 50620 0 31250 :=
  ChainAt.cons partS450k14h14_41 (chainS450k14h14_42)

private theorem partS450k14h14_52 : entry true policyS450k14h14 14 14 65013 58503 5 4492963125 31250 62500 = true := by
  decide +kernel

private theorem partS450k14h14_53 : entry true policyS450k14h14 14 14 58503 53508 5 4492902629 31250 62500 = true := by
  decide +kernel

private theorem partS450k14h14_54 : entry true policyS450k14h14 14 14 53508 49486 5 4494853043 31250 62500 = true := by
  decide +kernel

private theorem partS450k14h14_55 : entry true policyS450k14h14 14 14 49486 46275 5 4494810699 31250 62500 = true := by
  decide +kernel

private theorem partS450k14h14_56 : entry true policyS450k14h14 14 14 46275 43943 5 4494775065 31250 62500 = true := by
  decide +kernel

private theorem partS450k14h14_57 : entry true policyS450k14h14 14 14 43943 41442 4 735289478802 31250 62500 = true := by
  decide +kernel

private theorem partS450k14h14_58 : entry true policyS450k14h14 14 14 41442 36702 4 713240 31250 62500 = true := by
  decide +kernel

private theorem partS450k14h14_59 : entry true policyS450k14h14 14 14 36702 27271 4 651572 31250 62500 = true := by
  decide +kernel

private theorem partS450k14h14_60 : entry true policyS450k14h14 14 14 27271 7547 4 503668 31250 62500 = true := by
  decide +kernel

private theorem chainS450k14h14_61 : ChainAt true policyS450k14h14 14 14 7547 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 7547) < 31250)

private theorem chainS450k14h14_57 : ChainAt true policyS450k14h14 14 14 43943 31250 62500 :=
  ChainAt.cons partS450k14h14_57 (ChainAt.cons partS450k14h14_58 (ChainAt.cons partS450k14h14_59 (ChainAt.cons partS450k14h14_60 (chainS450k14h14_61))))

private theorem chainS450k14h14_35 : ChainAt true policyS450k14h14 14 14 65013 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS450k14h14_36 (ChainAt.cons partS450k14h14_37 (ChainAt.cons partS450k14h14_38 (ChainAt.cons partS450k14h14_39 (ChainAt.cons partS450k14h14_40 (chainS450k14h14_41)))))) (ChainAt.cons partS450k14h14_52 (ChainAt.cons partS450k14h14_53 (ChainAt.cons partS450k14h14_54 (ChainAt.cons partS450k14h14_55 (ChainAt.cons partS450k14h14_56 (chainS450k14h14_57))))))

private theorem chainS450k14h14_27 : ChainAt true policyS450k14h14 14 14 90084 0 62500 :=
  ChainAt.cons partS450k14h14_27 (ChainAt.cons partS450k14h14_28 (ChainAt.cons partS450k14h14_29 (ChainAt.cons partS450k14h14_30 (ChainAt.cons partS450k14h14_31 (ChainAt.cons partS450k14h14_32 (ChainAt.cons partS450k14h14_33 (ChainAt.cons partS450k14h14_34 (chainS450k14h14_35))))))))

private theorem partS450k14h14_62 : entry true policyS450k14h14 14 14 136291 118416 4 4451436865 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_63 : entry true policyS450k14h14 14 14 118416 102150 4 4651322205 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_64 : entry true policyS450k14h14 14 14 102150 89257 4 4673207067 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_65 : entry true policyS450k14h14 14 14 89257 79731 4 4673106135 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_66 : entry true policyS450k14h14 14 14 79731 73313 4 4673024237 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_67 : entry true policyS450k14h14 14 14 73313 68565 5 4672964513 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_68 : entry true policyS450k14h14 14 14 68565 64714 5 4672917403 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_69 : entry true policyS450k14h14 14 14 64714 61456 5 4694877023 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_70 : entry true policyS450k14h14 14 14 61456 58711 5 4894841239 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_71 : entry true policyS450k14h14 14 14 58711 56645 5 4894809433 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_72 : entry true policyS450k14h14 14 14 56645 54437 5 4694784269 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_73 : entry true policyS450k14h14 14 14 54437 51600 5 4894756681 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_74 : entry true policyS450k14h14 14 14 51600 48401 5 4694718841 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_75 : entry true policyS450k14h14 14 14 48401 44538 5 4694673251 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_76 : entry true policyS450k14h14 14 14 44538 39849 5 4694612433 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_77 : entry true policyS450k14h14 14 14 39849 30410 4 521420 62500 125000 = true := by
  decide +kernel

private theorem partS450k14h14_78 : entry true policyS450k14h14 14 14 30410 6534 4 674864851608 62500 125000 = true := by
  decide +kernel

private theorem chainS450k14h14_79 : ChainAt true policyS450k14h14 14 14 6534 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 6534) < 62500)

private theorem chainS450k14h14_66 : ChainAt true policyS450k14h14 14 14 79731 62500 125000 :=
  ChainAt.cons partS450k14h14_66 (ChainAt.cons partS450k14h14_67 (ChainAt.cons partS450k14h14_68 (ChainAt.cons partS450k14h14_69 (ChainAt.cons partS450k14h14_70 (ChainAt.cons partS450k14h14_71 (ChainAt.cons partS450k14h14_72 (ChainAt.cons partS450k14h14_73 (ChainAt.cons partS450k14h14_74 (ChainAt.cons partS450k14h14_75 (ChainAt.cons partS450k14h14_76 (ChainAt.cons partS450k14h14_77 (ChainAt.cons partS450k14h14_78 (chainS450k14h14_79)))))))))))))

private theorem chainS450k14h14_22 : ChainAt true policyS450k14h14 14 14 136291 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS450k14h14_23 (ChainAt.cons partS450k14h14_24 (ChainAt.cons partS450k14h14_25 (ChainAt.cons partS450k14h14_26 (chainS450k14h14_27))))) (ChainAt.cons partS450k14h14_62 (ChainAt.cons partS450k14h14_63 (ChainAt.cons partS450k14h14_64 (ChainAt.cons partS450k14h14_65 (chainS450k14h14_66)))))

private theorem chainS450k14h14_13 : ChainAt true policyS450k14h14 14 14 162046 0 125000 :=
  ChainAt.cons partS450k14h14_13 (ChainAt.cons partS450k14h14_14 (ChainAt.cons partS450k14h14_15 (ChainAt.cons partS450k14h14_16 (ChainAt.cons partS450k14h14_17 (ChainAt.cons partS450k14h14_18 (ChainAt.cons partS450k14h14_19 (ChainAt.cons partS450k14h14_20 (ChainAt.cons partS450k14h14_21 (chainS450k14h14_22)))))))))

private theorem partS450k14h14_80 : entry true policyS450k14h14 14 14 199160 182291 3 5051759739 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_81 : entry true policyS450k14h14 14 14 182291 168099 3 4851666677 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_82 : entry true policyS450k14h14 14 14 168099 156964 4 4651583315 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_83 : entry true policyS450k14h14 14 14 156964 147358 4 4651514213 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_84 : entry true policyS450k14h14 14 14 147358 132879 4 4651451385 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_85 : entry true policyS450k14h14 14 14 132879 118174 4 4651349865 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_86 : entry true policyS450k14h14 14 14 118174 106753 4 4853236217 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_87 : entry true policyS450k14h14 14 14 106753 97280 4 5053137863 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_88 : entry true policyS450k14h14 14 14 97280 87780 4 5075046829 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_89 : entry true policyS450k14h14 14 14 87780 77956 4 4874943235 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_90 : entry true policyS450k14h14 14 14 77956 67352 5 4874816469 125000 250000 = true := by
  decide +kernel

private theorem partS450k14h14_91 : entry true policyS450k14h14 14 14 67352 52528 5 5094634439 125000 250000 = true := by
  decide +kernel

private theorem chainS450k14h14_92 : ChainAt true policyS450k14h14 14 14 52528 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 52528) < 125000)

private theorem chainS450k14h14_84 : ChainAt true policyS450k14h14 14 14 147358 125000 250000 :=
  ChainAt.cons partS450k14h14_84 (ChainAt.cons partS450k14h14_85 (ChainAt.cons partS450k14h14_86 (ChainAt.cons partS450k14h14_87 (ChainAt.cons partS450k14h14_88 (ChainAt.cons partS450k14h14_89 (ChainAt.cons partS450k14h14_90 (ChainAt.cons partS450k14h14_91 (chainS450k14h14_92))))))))

private theorem chainS450k14h14_8 : ChainAt true policyS450k14h14 14 14 199160 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS450k14h14_9 (ChainAt.cons partS450k14h14_10 (ChainAt.cons partS450k14h14_11 (ChainAt.cons partS450k14h14_12 (chainS450k14h14_13))))) (ChainAt.cons partS450k14h14_80 (ChainAt.cons partS450k14h14_81 (ChainAt.cons partS450k14h14_82 (ChainAt.cons partS450k14h14_83 (chainS450k14h14_84)))))

private theorem partS450k14h14_93 : entry true policyS450k14h14 14 14 244659 217279 3 1976241 250000 500000 = true := by
  decide +kernel

private theorem partS450k14h14_94 : entry true policyS450k14h14 14 14 217279 198988 3 5451824401 250000 500000 = true := by
  decide +kernel

private theorem partS450k14h14_95 : entry true policyS450k14h14 14 14 198988 187405 4 5251707669 250000 500000 = true := by
  decide +kernel

private theorem partS450k14h14_96 : entry true policyS450k14h14 14 14 187405 181288 4 5251627607 250000 500000 = true := by
  decide +kernel

private theorem partS450k14h14_97 : entry true policyS450k14h14 14 14 181288 171121 4 5051582715 250000 500000 = true := by
  decide +kernel

private theorem partS450k14h14_98 : entry true policyS450k14h14 14 14 171121 152478 4 4851503801 250000 500000 = true := by
  decide +kernel

private theorem partS450k14h14_99 : entry true policyS450k14h14 14 14 152478 136973 4 1335453 250000 500000 = true := by
  decide +kernel

private theorem partS450k14h14_100 : entry true policyS450k14h14 14 14 136973 118669 4 1169507 250000 500000 = true := by
  decide +kernel

private theorem partS450k14h14_101 : entry true policyS450k14h14 14 14 118669 95209 4 890623 250000 500000 = true := by
  decide +kernel

private theorem chainS450k14h14_102 : ChainAt true policyS450k14h14 14 14 95209 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 95209) < 250000)

private theorem chainS450k14h14_2 : ChainAt true policyS450k14h14 14 14 244659 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS450k14h14_3 (ChainAt.cons partS450k14h14_4 (ChainAt.cons partS450k14h14_5 (ChainAt.cons partS450k14h14_6 (ChainAt.cons partS450k14h14_7 (chainS450k14h14_8)))))) (ChainAt.cons partS450k14h14_93 (ChainAt.cons partS450k14h14_94 (ChainAt.cons partS450k14h14_95 (ChainAt.cons partS450k14h14_96 (ChainAt.cons partS450k14h14_97 (ChainAt.cons partS450k14h14_98 (ChainAt.cons partS450k14h14_99 (ChainAt.cons partS450k14h14_100 (ChainAt.cons partS450k14h14_101 (chainS450k14h14_102))))))))))

private theorem partS450k14h14_103 : entry true policyS450k14h14 14 14 254000 223325 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS450k14h14_104 : entry true policyS450k14h14 14 14 223325 185323 4 1762101 500000 1000000 = true := by
  decide +kernel

private theorem chainS450k14h14_105 : ChainAt true policyS450k14h14 14 14 185323 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 185323) < 500000)

private theorem chainS450k14h14_0 : ChainAt true policyS450k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS450k14h14_1 (chainS450k14h14_2)) (ChainAt.cons partS450k14h14_103 (ChainAt.cons partS450k14h14_104 (chainS450k14h14_105)))

private theorem coverS450k14h14 : Covers true policyS450k14h14 14 14 :=
  chainS450k14h14_0

theorem rangeS450k14h14 : Section true 450 474 14 14 :=
  section_of (N:=450) (M:=474) (k:=14) (H:=14) (p:=12464) (u:=100630) (P:=32940) coverS450k14h14 tollS450k14h14 gainS450k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
