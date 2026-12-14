module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 454 to 456, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP454k16h16 : Mid.Policy := ⟨454, 456, 36, 16, 12130, 100756, false⟩

private theorem gainP454k16h16 : WorstPoint.Gram.checkGain false 16 32116 454 3 = true := by
  decide +kernel

private theorem tollP454k16h16 : WorstPoint.crestToll policyP454k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP454k16h16_1 : entry false policyP454k16h16 16 16 254000 239577 4 6052006053 0 500000 = true := by
  decide +kernel

private theorem partP454k16h16_2 : entry false policyP454k16h16 16 16 239577 235288 4 6053968919 0 500000 = true := by
  decide +kernel

private theorem partP454k16h16_3 : entry false policyP454k16h16 16 16 235288 232629 3 5851951111 0 500000 = true := by
  decide +kernel

private theorem partP454k16h16_5 : entry false policyP454k16h16 16 16 232629 217276 4 5653939919 0 250000 = true := by
  decide +kernel

private theorem partP454k16h16_6 : entry false policyP454k16h16 16 16 217276 206274 4 5453874969 0 250000 = true := by
  decide +kernel

private theorem partP454k16h16_7 : entry false policyP454k16h16 16 16 206274 199823 4 5251826947 0 250000 = true := by
  decide +kernel

private theorem partP454k16h16_8 : entry false policyP454k16h16 16 16 199823 197435 4 5251798315 0 250000 = true := by
  decide +kernel

private theorem partP454k16h16_9 : entry false policyP454k16h16 16 16 197435 193831 4 5251787599 0 250000 = true := by
  decide +kernel

private theorem partP454k16h16_10 : entry false policyP454k16h16 16 16 193831 192494 4 5251771301 0 250000 = true := by
  decide +kernel

private theorem partP454k16h16_12 : entry false policyP454k16h16 16 16 192494 179782 4 5051765017 0 125000 = true := by
  decide +kernel

private theorem partP454k16h16_13 : entry false policyP454k16h16 16 16 179782 168765 4 4851705881 0 125000 = true := by
  decide +kernel

private theorem partP454k16h16_14 : entry false policyP454k16h16 16 16 168765 160571 4 4651652893 0 125000 = true := by
  decide +kernel

private theorem partP454k16h16_15 : entry false policyP454k16h16 16 16 160571 153168 4 4651612505 0 125000 = true := by
  decide +kernel

private theorem partP454k16h16_16 : entry false policyP454k16h16 16 16 153168 146946 4 4651575119 0 125000 = true := by
  decide +kernel

private theorem partP454k16h16_17 : entry false policyP454k16h16 16 16 146946 142227 4 4651542993 0 125000 = true := by
  decide +kernel

private theorem partP454k16h16_18 : entry false policyP454k16h16 16 16 142227 139287 4 4651518171 0 125000 = true := by
  decide +kernel

private theorem partP454k16h16_19 : entry false policyP454k16h16 16 16 139287 136937 4 4651502499 0 125000 = true := by
  decide +kernel

private theorem partP454k16h16_20 : entry false policyP454k16h16 16 16 136937 135300 4 4651489851 0 125000 = true := by
  decide +kernel

private theorem partP454k16h16_22 : entry false policyP454k16h16 16 16 135300 125196 4 4451480777 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_23 : entry false policyP454k16h16 16 16 125196 117479 4 4451424773 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_24 : entry false policyP454k16h16 16 16 117479 109112 4 4473380483 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_25 : entry false policyP454k16h16 16 16 109112 101683 4 4473330759 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_26 : entry false policyP454k16h16 16 16 101683 95209 5 4473284985 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_27 : entry false policyP454k16h16 16 16 95209 89934 5 4473243713 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_28 : entry false policyP454k16h16 16 16 89934 85414 5 4673209233 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_29 : entry false policyP454k16h16 16 16 85414 82154 5 4673178701 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_30 : entry false policyP454k16h16 16 16 82154 79583 5 4693156195 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_31 : entry false policyP454k16h16 16 16 79583 77877 5 4695138115 0 62500 = true := by
  decide +kernel

private theorem partP454k16h16_33 : entry false policyP454k16h16 16 16 77877 74551 4 717277838536 0 31250 = true := by
  decide +kernel

private theorem partP454k16h16_34 : entry false policyP454k16h16 16 16 74551 69585 4 730975828136 0 31250 = true := by
  decide +kernel

private theorem partP454k16h16_35 : entry false policyP454k16h16 16 16 69585 62434 4 751607811766 0 31250 = true := by
  decide +kernel

private theorem partP454k16h16_36 : entry false policyP454k16h16 16 16 62434 52306 4 781717786188 0 31250 = true := by
  decide +kernel

private theorem partP454k16h16_37 : entry false policyP454k16h16 16 16 52306 38032 4 825203745024 0 31250 = true := by
  decide +kernel

private theorem partP454k16h16_38 : entry false policyP454k16h16 16 16 38032 17896 4 888295673366 0 31250 = true := by
  decide +kernel

private theorem partP454k16h16_39 : entry false policyP454k16h16 16 16 17896 1014 2 540104 0 31250 = true := by
  decide +kernel

private theorem partP454k16h16_40 : entry false policyP454k16h16 16 16 1014 0 2 132374 0 31250 = true := by
  decide +kernel

private theorem partP454k16h16_41 : entry false policyP454k16h16 16 16 77877 71894 5 4695072165 31250 62500 = true := by
  decide +kernel

private theorem partP454k16h16_42 : entry false policyP454k16h16 16 16 71894 68282 4 623459641858 31250 62500 = true := by
  decide +kernel

private theorem partP454k16h16_43 : entry false policyP454k16h16 16 16 68282 63313 4 638259625768 31250 62500 = true := by
  decide +kernel

private theorem partP454k16h16_44 : entry false policyP454k16h16 16 16 63313 56461 4 658805602042 31250 62500 = true := by
  decide +kernel

private theorem partP454k16h16_45 : entry false policyP454k16h16 16 16 56461 47087 4 687501565730 31250 62500 = true := by
  decide +kernel

private theorem partP454k16h16_46 : entry false policyP454k16h16 16 16 47087 34241 4 727479507228 31250 62500 = true := by
  decide +kernel

private theorem partP454k16h16_47 : entry false policyP454k16h16 16 16 34241 13151 4 616830 31250 62500 = true := by
  decide +kernel

private theorem chainP454k16h16_48 : ChainAt false policyP454k16h16 16 16 13151 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 13151) < 31250)

private theorem chainP454k16h16_32 : ChainAt false policyP454k16h16 16 16 77877 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP454k16h16_33 (ChainAt.cons partP454k16h16_34 (ChainAt.cons partP454k16h16_35 (ChainAt.cons partP454k16h16_36 (ChainAt.cons partP454k16h16_37 (ChainAt.cons partP454k16h16_38 (ChainAt.cons partP454k16h16_39 (ChainAt.endAt partP454k16h16_40)))))))) (ChainAt.cons partP454k16h16_41 (ChainAt.cons partP454k16h16_42 (ChainAt.cons partP454k16h16_43 (ChainAt.cons partP454k16h16_44 (ChainAt.cons partP454k16h16_45 (ChainAt.cons partP454k16h16_46 (ChainAt.cons partP454k16h16_47 (chainP454k16h16_48))))))))

private theorem chainP454k16h16_27 : ChainAt false policyP454k16h16 16 16 95209 0 62500 :=
  ChainAt.cons partP454k16h16_27 (ChainAt.cons partP454k16h16_28 (ChainAt.cons partP454k16h16_29 (ChainAt.cons partP454k16h16_30 (ChainAt.cons partP454k16h16_31 (chainP454k16h16_32)))))

private theorem partP454k16h16_49 : entry false policyP454k16h16 16 16 135300 118676 4 4653430967 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_50 : entry false policyP454k16h16 16 16 118676 106574 4 4673323977 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_51 : entry false policyP454k16h16 16 16 106574 97910 5 4673239577 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_52 : entry false policyP454k16h16 16 16 97910 90651 5 4673174955 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_53 : entry false policyP454k16h16 16 16 90651 84166 5 4875117749 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_54 : entry false policyP454k16h16 16 16 84166 79538 5 4875063467 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_55 : entry false policyP454k16h16 16 16 79538 75803 5 4895022721 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_56 : entry false policyP454k16h16 16 16 75803 73032 5 4894988403 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_57 : entry false policyP454k16h16 16 16 73032 71258 5 4894962021 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_58 : entry false policyP454k16h16 16 16 71258 69880 5 4894944681 62500 125000 = true := by
  decide +kernel

private theorem partP454k16h16_60 : entry false policyP454k16h16 16 16 69880 65114 5 4694930751 62500 93750 = true := by
  decide +kernel

private theorem partP454k16h16_61 : entry false policyP454k16h16 16 16 65114 61628 5 485283361908 62500 93750 = true := by
  decide +kernel

private theorem partP454k16h16_62 : entry false policyP454k16h16 16 16 61628 56885 5 499173337462 62500 93750 = true := by
  decide +kernel

private theorem partP454k16h16_63 : entry false policyP454k16h16 16 16 56885 50529 5 518229300752 62500 93750 = true := by
  decide +kernel

private theorem partP454k16h16_64 : entry false policyP454k16h16 16 16 50529 41183 4 699290 62500 93750 = true := by
  decide +kernel

private theorem partP454k16h16_65 : entry false policyP454k16h16 16 16 41183 24200 4 547796 62500 93750 = true := by
  decide +kernel

private theorem chainP454k16h16_66 : ChainAt false policyP454k16h16 16 16 24200 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 24200) < 62500)

private theorem partP454k16h16_67 : entry false policyP454k16h16 16 16 69880 63545 5 4894832405 93750 125000 = true := by
  decide +kernel

private theorem partP454k16h16_68 : entry false policyP454k16h16 16 16 63545 58820 5 4894746829 93750 125000 = true := by
  decide +kernel

private theorem partP454k16h16_69 : entry false policyP454k16h16 16 16 58820 53346 5 668186 93750 125000 = true := by
  decide +kernel

private theorem partP454k16h16_70 : entry false policyP454k16h16 16 16 53346 42564 5 564916 93750 125000 = true := by
  decide +kernel

private theorem chainP454k16h16_71 : ChainAt false policyP454k16h16 16 16 42564 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 42564) < 93750)

private theorem chainP454k16h16_59 : ChainAt false policyP454k16h16 16 16 69880 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP454k16h16_60 (ChainAt.cons partP454k16h16_61 (ChainAt.cons partP454k16h16_62 (ChainAt.cons partP454k16h16_63 (ChainAt.cons partP454k16h16_64 (ChainAt.cons partP454k16h16_65 (chainP454k16h16_66))))))) (ChainAt.cons partP454k16h16_67 (ChainAt.cons partP454k16h16_68 (ChainAt.cons partP454k16h16_69 (ChainAt.cons partP454k16h16_70 (chainP454k16h16_71)))))

private theorem chainP454k16h16_54 : ChainAt false policyP454k16h16 16 16 84166 62500 125000 :=
  ChainAt.cons partP454k16h16_54 (ChainAt.cons partP454k16h16_55 (ChainAt.cons partP454k16h16_56 (ChainAt.cons partP454k16h16_57 (ChainAt.cons partP454k16h16_58 (chainP454k16h16_59)))))

private theorem chainP454k16h16_21 : ChainAt false policyP454k16h16 16 16 135300 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP454k16h16_22 (ChainAt.cons partP454k16h16_23 (ChainAt.cons partP454k16h16_24 (ChainAt.cons partP454k16h16_25 (ChainAt.cons partP454k16h16_26 (chainP454k16h16_27)))))) (ChainAt.cons partP454k16h16_49 (ChainAt.cons partP454k16h16_50 (ChainAt.cons partP454k16h16_51 (ChainAt.cons partP454k16h16_52 (ChainAt.cons partP454k16h16_53 (chainP454k16h16_54))))))

private theorem chainP454k16h16_13 : ChainAt false policyP454k16h16 16 16 179782 0 125000 :=
  ChainAt.cons partP454k16h16_13 (ChainAt.cons partP454k16h16_14 (ChainAt.cons partP454k16h16_15 (ChainAt.cons partP454k16h16_16 (ChainAt.cons partP454k16h16_17 (ChainAt.cons partP454k16h16_18 (ChainAt.cons partP454k16h16_19 (ChainAt.cons partP454k16h16_20 (chainP454k16h16_21))))))))

private theorem partP454k16h16_72 : entry false policyP454k16h16 16 16 192494 174656 4 5051723747 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_73 : entry false policyP454k16h16 16 16 174656 159030 4 4851622569 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_74 : entry false policyP454k16h16 16 16 159030 146426 4 4851527519 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_75 : entry false policyP454k16h16 16 16 146426 131440 4 4853445315 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_76 : entry false policyP454k16h16 16 16 131440 119643 4 4853339455 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_77 : entry false policyP454k16h16 16 16 119643 111397 4 5055248381 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_78 : entry false policyP454k16h16 16 16 111397 105517 4 5075179235 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_79 : entry false policyP454k16h16 16 16 105517 100609 4 5075126547 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_80 : entry false policyP454k16h16 16 16 100609 94864 5 5075079981 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_81 : entry false policyP454k16h16 16 16 94864 88717 5 5075021865 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_82 : entry false policyP454k16h16 16 16 88717 81582 5 5074954319 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_83 : entry false policyP454k16h16 16 16 81582 73841 5 5074866551 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_84 : entry false policyP454k16h16 16 16 73841 65419 5 4894753815 125000 250000 = true := by
  decide +kernel

private theorem partP454k16h16_85 : entry false policyP454k16h16 16 16 65419 55327 5 4894590357 125000 250000 = true := by
  decide +kernel

private theorem chainP454k16h16_86 : ChainAt false policyP454k16h16 16 16 55327 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55327) < 125000)

private theorem chainP454k16h16_73 : ChainAt false policyP454k16h16 16 16 174656 125000 250000 :=
  ChainAt.cons partP454k16h16_73 (ChainAt.cons partP454k16h16_74 (ChainAt.cons partP454k16h16_75 (ChainAt.cons partP454k16h16_76 (ChainAt.cons partP454k16h16_77 (ChainAt.cons partP454k16h16_78 (ChainAt.cons partP454k16h16_79 (ChainAt.cons partP454k16h16_80 (ChainAt.cons partP454k16h16_81 (ChainAt.cons partP454k16h16_82 (ChainAt.cons partP454k16h16_83 (ChainAt.cons partP454k16h16_84 (ChainAt.cons partP454k16h16_85 (chainP454k16h16_86)))))))))))))

private theorem chainP454k16h16_11 : ChainAt false policyP454k16h16 16 16 192494 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP454k16h16_12 (chainP454k16h16_13)) (ChainAt.cons partP454k16h16_72 (chainP454k16h16_73))

private theorem partP454k16h16_87 : entry false policyP454k16h16 16 16 232629 205422 4 1909303 250000 500000 = true := by
  decide +kernel

private theorem partP454k16h16_88 : entry false policyP454k16h16 16 16 205422 187359 4 5653750313 250000 500000 = true := by
  decide +kernel

private theorem partP454k16h16_89 : entry false policyP454k16h16 16 16 187359 176970 4 5251627277 250000 500000 = true := by
  decide +kernel

private theorem partP454k16h16_90 : entry false policyP454k16h16 16 16 176970 159203 4 5253550215 250000 500000 = true := by
  decide +kernel

private theorem partP454k16h16_91 : entry false policyP454k16h16 16 16 159203 143169 4 1397889 250000 500000 = true := by
  decide +kernel

private theorem partP454k16h16_92 : entry false policyP454k16h16 16 16 143169 126816 4 1240327 250000 500000 = true := by
  decide +kernel

private theorem partP454k16h16_93 : entry false policyP454k16h16 16 16 126816 109675 4 1033259 250000 500000 = true := by
  decide +kernel

private theorem partP454k16h16_94 : entry false policyP454k16h16 16 16 109675 79668 5 574285 250000 500000 = true := by
  decide +kernel

private theorem chainP454k16h16_95 : ChainAt false policyP454k16h16 16 16 79668 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 79668) < 250000)

private theorem chainP454k16h16_4 : ChainAt false policyP454k16h16 16 16 232629 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP454k16h16_5 (ChainAt.cons partP454k16h16_6 (ChainAt.cons partP454k16h16_7 (ChainAt.cons partP454k16h16_8 (ChainAt.cons partP454k16h16_9 (ChainAt.cons partP454k16h16_10 (chainP454k16h16_11))))))) (ChainAt.cons partP454k16h16_87 (ChainAt.cons partP454k16h16_88 (ChainAt.cons partP454k16h16_89 (ChainAt.cons partP454k16h16_90 (ChainAt.cons partP454k16h16_91 (ChainAt.cons partP454k16h16_92 (ChainAt.cons partP454k16h16_93 (ChainAt.cons partP454k16h16_94 (chainP454k16h16_95)))))))))

private theorem partP454k16h16_96 : entry false policyP454k16h16 16 16 254000 220151 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP454k16h16_97 : entry false policyP454k16h16 16 16 220151 180552 4 1727785 500000 1000000 = true := by
  decide +kernel

private theorem chainP454k16h16_98 : ChainAt false policyP454k16h16 16 16 180552 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 180552) < 500000)

private theorem chainP454k16h16_0 : ChainAt false policyP454k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP454k16h16_1 (ChainAt.cons partP454k16h16_2 (ChainAt.cons partP454k16h16_3 (chainP454k16h16_4)))) (ChainAt.cons partP454k16h16_96 (ChainAt.cons partP454k16h16_97 (chainP454k16h16_98)))

private theorem coverP454k16h16 : Covers false policyP454k16h16 16 16 :=
  chainP454k16h16_0

theorem rangeP454k16h16 : Section false 454 456 16 16 :=
  section_of (N:=454) (M:=456) (k:=16) (H:=16) (p:=12130) (u:=100756) (P:=32116) coverP454k16h16 tollP454k16h16 gainP454k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
