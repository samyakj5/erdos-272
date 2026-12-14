module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 450 to 453, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL450k16h16 : Mid.Policy := ⟨450, 453, 36, 16, 12316, 104924, false⟩

private theorem gainL450k16h16 : WorstPoint.Gram.checkGain true 15 35742 450 4 = true := by
  decide +kernel

private theorem tollL450k16h16 : WorstPoint.crestToll policyL450k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL450k16h16_1 : entry false policyL450k16h16 16 16 254000 243004 4 6054006055 0 500000 = true := by
  decide +kernel

private theorem partL450k16h16_2 : entry false policyL450k16h16 16 16 243004 241044 4 6055982873 0 500000 = true := by
  decide +kernel

private theorem partL450k16h16_4 : entry false policyL450k16h16 16 16 241044 224531 4 5653974503 0 250000 = true := by
  decide +kernel

private theorem partL450k16h16_5 : entry false policyL450k16h16 16 16 224531 213445 4 5451905841 0 250000 = true := by
  decide +kernel

private theorem partL450k16h16_6 : entry false policyL450k16h16 16 16 213445 207385 4 5453858459 0 250000 = true := by
  decide +kernel

private theorem partL450k16h16_7 : entry false policyL450k16h16 16 16 207385 204593 4 5251831833 0 250000 = true := by
  decide +kernel

private theorem partL450k16h16_8 : entry false policyL450k16h16 16 16 204593 202980 4 5251819531 0 250000 = true := by
  decide +kernel

private theorem partL450k16h16_10 : entry false policyL450k16h16 16 16 202980 191206 4 5051812185 0 125000 = true := by
  decide +kernel

private theorem partL450k16h16_11 : entry false policyL450k16h16 16 16 191206 183441 4 5051759137 0 125000 = true := by
  decide +kernel

private theorem partL450k16h16_12 : entry false policyL450k16h16 16 16 183441 176268 4 4851723053 0 125000 = true := by
  decide +kernel

private theorem partL450k16h16_13 : entry false policyL450k16h16 16 16 176268 170852 4 4851689223 0 125000 = true := by
  decide +kernel

private theorem partL450k16h16_14 : entry false policyL450k16h16 16 16 170852 166042 4 4651663021 0 125000 = true := by
  decide +kernel

private theorem partL450k16h16_15 : entry false policyL450k16h16 16 16 166042 161899 4 4651639583 0 125000 = true := by
  decide +kernel

private theorem partL450k16h16_16 : entry false policyL450k16h16 16 16 161899 159148 4 4651619119 0 125000 = true := by
  decide +kernel

private theorem partL450k16h16_17 : entry false policyL450k16h16 16 16 159148 156622 4 4651605387 0 125000 = true := by
  decide +kernel

private theorem partL450k16h16_18 : entry false policyL450k16h16 16 16 156622 154601 4 4651592671 0 125000 = true := by
  decide +kernel

private theorem partL450k16h16_20 : entry false policyL450k16h16 16 16 154601 144687 4 4651582425 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_21 : entry false policyL450k16h16 16 16 144687 136641 4 4651531161 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_22 : entry false policyL450k16h16 16 16 136641 130148 4 4451488051 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_23 : entry false policyL450k16h16 16 16 130148 125414 4 4451452493 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_24 : entry false policyL450k16h16 16 16 125414 122097 4 4451426005 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_25 : entry false policyL450k16h16 16 16 122097 117535 4 4473407169 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_26 : entry false policyL450k16h16 16 16 117535 113224 4 4473380809 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_27 : entry false policyL450k16h16 16 16 113224 109476 4 4473355425 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_28 : entry false policyL450k16h16 16 16 109476 106256 5 4473332961 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_29 : entry false policyL450k16h16 16 16 106256 103512 5 4473313351 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_30 : entry false policyL450k16h16 16 16 103512 101416 5 4473296405 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_31 : entry false policyL450k16h16 16 16 101416 98869 5 4473283309 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_32 : entry false policyL450k16h16 16 16 98869 97210 5 4473267211 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_33 : entry false policyL450k16h16 16 16 97210 95274 5 4473256615 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_34 : entry false policyL450k16h16 16 16 95274 93444 5 4473244133 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_35 : entry false policyL450k16h16 16 16 93444 92040 5 4473232219 0 62500 = true := by
  decide +kernel

private theorem partL450k16h16_37 : entry false policyL450k16h16 16 16 92040 88523 5 4473222997 0 31250 = true := by
  decide +kernel

private theorem partL450k16h16_38 : entry false policyL450k16h16 16 16 88523 85599 4 671081866194 0 31250 = true := by
  decide +kernel

private theorem partL450k16h16_39 : entry false policyL450k16h16 16 16 85599 81238 4 682837858130 0 31250 = true := by
  decide +kernel

private theorem partL450k16h16_40 : entry false policyL450k16h16 16 16 81238 74699 4 700503845594 0 31250 = true := by
  decide +kernel

private theorem partL450k16h16_41 : entry false policyL450k16h16 16 16 74699 65332 4 727291825536 0 31250 = true := by
  decide +kernel

private theorem partL450k16h16_42 : entry false policyL450k16h16 16 16 65332 52056 4 766323793728 0 31250 = true := by
  decide +kernel

private theorem partL450k16h16_43 : entry false policyL450k16h16 16 16 52056 33412 4 823059740690 0 31250 = true := by
  decide +kernel

private theorem partL450k16h16_44 : entry false policyL450k16h16 16 16 33412 6439 4 736158 0 31250 = true := by
  decide +kernel

private theorem partL450k16h16_45 : entry false policyL450k16h16 16 16 6439 0 2 325974 0 31250 = true := by
  decide +kernel

private theorem chainL450k16h16_41 : ChainAt false policyL450k16h16 16 16 74699 0 31250 :=
  ChainAt.cons partL450k16h16_41 (ChainAt.cons partL450k16h16_42 (ChainAt.cons partL450k16h16_43 (ChainAt.cons partL450k16h16_44 (ChainAt.endAt partL450k16h16_45))))

private theorem partL450k16h16_46 : entry false policyL450k16h16 16 16 92040 86642 5 4675179671 31250 62500 = true := by
  decide +kernel

private theorem partL450k16h16_47 : entry false policyL450k16h16 16 16 86642 82498 5 4695139987 31250 62500 = true := by
  decide +kernel

private theorem partL450k16h16_48 : entry false policyL450k16h16 16 16 82498 78662 4 577673681452 31250 62500 = true := by
  decide +kernel

private theorem partL450k16h16_49 : entry false policyL450k16h16 16 16 78662 73252 4 593033666762 31250 62500 = true := by
  decide +kernel

private theorem partL450k16h16_50 : entry false policyL450k16h16 16 16 73252 65777 4 614897644654 31250 62500 = true := by
  decide +kernel

private theorem partL450k16h16_51 : entry false policyL450k16h16 16 16 65777 55603 4 645515610978 31250 62500 = true := by
  decide +kernel

private theorem partL450k16h16_52 : entry false policyL450k16h16 16 16 55603 41682 4 687983557702 31250 62500 = true := by
  decide +kernel

private theorem partL450k16h16_53 : entry false policyL450k16h16 16 16 41682 21635 4 716206 31250 62500 = true := by
  decide +kernel

private theorem partL450k16h16_54 : entry false policyL450k16h16 16 16 21635 0 3 383834 31250 62500 = true := by
  decide +kernel

private theorem chainL450k16h16_50 : ChainAt false policyL450k16h16 16 16 73252 31250 62500 :=
  ChainAt.cons partL450k16h16_50 (ChainAt.cons partL450k16h16_51 (ChainAt.cons partL450k16h16_52 (ChainAt.cons partL450k16h16_53 (ChainAt.endAt partL450k16h16_54))))

private theorem chainL450k16h16_36 : ChainAt false policyL450k16h16 16 16 92040 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL450k16h16_37 (ChainAt.cons partL450k16h16_38 (ChainAt.cons partL450k16h16_39 (ChainAt.cons partL450k16h16_40 (chainL450k16h16_41))))) (ChainAt.cons partL450k16h16_46 (ChainAt.cons partL450k16h16_47 (ChainAt.cons partL450k16h16_48 (ChainAt.cons partL450k16h16_49 (chainL450k16h16_50)))))

private theorem chainL450k16h16_27 : ChainAt false policyL450k16h16 16 16 113224 0 62500 :=
  ChainAt.cons partL450k16h16_27 (ChainAt.cons partL450k16h16_28 (ChainAt.cons partL450k16h16_29 (ChainAt.cons partL450k16h16_30 (ChainAt.cons partL450k16h16_31 (ChainAt.cons partL450k16h16_32 (ChainAt.cons partL450k16h16_33 (ChainAt.cons partL450k16h16_34 (ChainAt.cons partL450k16h16_35 (chainL450k16h16_36)))))))))

private theorem partL450k16h16_55 : entry false policyL450k16h16 16 16 154601 140815 4 4651545057 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_56 : entry false policyL450k16h16 16 16 140815 129814 4 4651464563 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_57 : entry false policyL450k16h16 16 16 129814 118713 4 4653396655 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_58 : entry false policyL450k16h16 16 16 118713 111257 4 4673324225 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_59 : entry false policyL450k16h16 16 16 111257 106113 5 4673272979 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_60 : entry false policyL450k16h16 16 16 106113 101308 5 4673236233 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_61 : entry false policyL450k16h16 16 16 101308 96750 5 4673200767 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_62 : entry false policyL450k16h16 16 16 96750 93170 5 4673165995 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_63 : entry false policyL450k16h16 16 16 93170 90318 5 4875138043 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_64 : entry false policyL450k16h16 16 16 90318 87895 5 4875115035 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_65 : entry false policyL450k16h16 16 16 87895 86334 5 4875095055 62500 125000 = true := by
  decide +kernel

private theorem partL450k16h16_67 : entry false policyL450k16h16 16 16 86334 81442 5 4695081781 62500 93750 = true := by
  decide +kernel

private theorem partL450k16h16_68 : entry false policyL450k16h16 16 16 81442 77680 5 4695039515 62500 93750 = true := by
  decide +kernel

private theorem partL450k16h16_69 : entry false policyL450k16h16 16 16 77680 74673 4 480603481524 62500 93750 = true := by
  decide +kernel

private theorem partL450k16h16_70 : entry false policyL450k16h16 16 16 74673 70702 4 492551465400 62500 93750 = true := by
  decide +kernel

private theorem partL450k16h16_71 : entry false policyL450k16h16 16 16 70702 65283 4 508439442714 62500 93750 = true := by
  decide +kernel

private theorem partL450k16h16_72 : entry false policyL450k16h16 16 16 65283 58013 4 530327408760 62500 93750 = true := by
  decide +kernel

private theorem partL450k16h16_73 : entry false policyL450k16h16 16 16 58013 48332 4 560079356286 62500 93750 = true := by
  decide +kernel

private theorem partL450k16h16_74 : entry false policyL450k16h16 16 16 48332 33675 4 667530 62500 93750 = true := by
  decide +kernel

private theorem partL450k16h16_75 : entry false policyL450k16h16 16 16 33675 4497 4 363292 62500 93750 = true := by
  decide +kernel

private theorem chainL450k16h16_76 : ChainAt false policyL450k16h16 16 16 4497 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 4497) < 62500)

private theorem partL450k16h16_77 : entry false policyL450k16h16 16 16 86334 79932 5 4895013791 93750 125000 = true := by
  decide +kernel

private theorem partL450k16h16_78 : entry false policyL450k16h16 16 16 79932 75016 5 4894948441 93750 125000 = true := by
  decide +kernel

private theorem partL450k16h16_79 : entry false policyL450k16h16 16 16 75016 71406 5 4694893911 93750 125000 = true := by
  decide +kernel

private theorem partL450k16h16_80 : entry false policyL450k16h16 16 16 71406 68181 5 342377188828 93750 125000 = true := by
  decide +kernel

private theorem partL450k16h16_81 : entry false policyL450k16h16 16 16 68181 63802 5 354853160584 93750 125000 = true := by
  decide +kernel

private theorem partL450k16h16_82 : entry false policyL450k16h16 16 16 63802 57691 5 745664 93750 125000 = true := by
  decide +kernel

private theorem partL450k16h16_83 : entry false policyL450k16h16 16 16 57691 47476 5 648804 93750 125000 = true := by
  decide +kernel

private theorem partL450k16h16_84 : entry false policyL450k16h16 16 16 47476 25143 5 436818840914 93750 125000 = true := by
  decide +kernel

private theorem chainL450k16h16_85 : ChainAt false policyL450k16h16 16 16 25143 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 25143) < 93750)

private theorem chainL450k16h16_66 : ChainAt false policyL450k16h16 16 16 86334 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL450k16h16_67 (ChainAt.cons partL450k16h16_68 (ChainAt.cons partL450k16h16_69 (ChainAt.cons partL450k16h16_70 (ChainAt.cons partL450k16h16_71 (ChainAt.cons partL450k16h16_72 (ChainAt.cons partL450k16h16_73 (ChainAt.cons partL450k16h16_74 (ChainAt.cons partL450k16h16_75 (chainL450k16h16_76)))))))))) (ChainAt.cons partL450k16h16_77 (ChainAt.cons partL450k16h16_78 (ChainAt.cons partL450k16h16_79 (ChainAt.cons partL450k16h16_80 (ChainAt.cons partL450k16h16_81 (ChainAt.cons partL450k16h16_82 (ChainAt.cons partL450k16h16_83 (ChainAt.cons partL450k16h16_84 (chainL450k16h16_85)))))))))

private theorem chainL450k16h16_62 : ChainAt false policyL450k16h16 16 16 96750 62500 125000 :=
  ChainAt.cons partL450k16h16_62 (ChainAt.cons partL450k16h16_63 (ChainAt.cons partL450k16h16_64 (ChainAt.cons partL450k16h16_65 (chainL450k16h16_66))))

private theorem chainL450k16h16_19 : ChainAt false policyL450k16h16 16 16 154601 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL450k16h16_20 (ChainAt.cons partL450k16h16_21 (ChainAt.cons partL450k16h16_22 (ChainAt.cons partL450k16h16_23 (ChainAt.cons partL450k16h16_24 (ChainAt.cons partL450k16h16_25 (ChainAt.cons partL450k16h16_26 (chainL450k16h16_27)))))))) (ChainAt.cons partL450k16h16_55 (ChainAt.cons partL450k16h16_56 (ChainAt.cons partL450k16h16_57 (ChainAt.cons partL450k16h16_58 (ChainAt.cons partL450k16h16_59 (ChainAt.cons partL450k16h16_60 (ChainAt.cons partL450k16h16_61 (chainL450k16h16_62))))))))

private theorem chainL450k16h16_13 : ChainAt false policyL450k16h16 16 16 176268 0 125000 :=
  ChainAt.cons partL450k16h16_13 (ChainAt.cons partL450k16h16_14 (ChainAt.cons partL450k16h16_15 (ChainAt.cons partL450k16h16_16 (ChainAt.cons partL450k16h16_17 (ChainAt.cons partL450k16h16_18 (chainL450k16h16_19))))))

private theorem partL450k16h16_86 : entry false policyL450k16h16 16 16 202980 185306 4 5251780179 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_87 : entry false policyL450k16h16 16 16 185306 172792 4 5051683919 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_88 : entry false policyL450k16h16 16 16 172792 161552 4 4853611583 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_89 : entry false policyL450k16h16 16 16 161552 153356 4 4851543337 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_90 : entry false policyL450k16h16 16 16 153356 144298 4 4853491193 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_91 : entry false policyL450k16h16 16 16 144298 133520 4 4853430865 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_92 : entry false policyL450k16h16 16 16 133520 125260 4 4853354761 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_93 : entry false policyL450k16h16 16 16 125260 119419 4 4853292647 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_94 : entry false policyL450k16h16 16 16 119419 115420 4 4853246365 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_95 : entry false policyL450k16h16 16 16 115420 113075 4 4873213405 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_96 : entry false policyL450k16h16 16 16 113075 111138 4 4873193523 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_97 : entry false policyL450k16h16 16 16 111138 109797 4 4873176775 125000 250000 = true := by
  decide +kernel

private theorem partL450k16h16_99 : entry false policyL450k16h16 16 16 109797 103247 5 4875165001 125000 187500 = true := by
  decide +kernel

private theorem partL450k16h16_100 : entry false policyL450k16h16 16 16 103247 96657 5 4875105129 125000 187500 = true := by
  decide +kernel

private theorem partL450k16h16_101 : entry false policyL450k16h16 16 16 96657 91178 5 4875040269 125000 187500 = true := by
  decide +kernel

private theorem partL450k16h16_102 : entry false policyL450k16h16 16 16 91178 86338 5 4874981921 125000 187500 = true := by
  decide +kernel

private theorem partL450k16h16_103 : entry false policyL450k16h16 16 16 86338 82444 5 4874926141 125000 187500 = true := by
  decide +kernel

private theorem partL450k16h16_104 : entry false policyL450k16h16 16 16 82444 78185 5 4874877617 125000 187500 = true := by
  decide +kernel

private theorem partL450k16h16_105 : entry false policyL450k16h16 16 16 78185 73619 5 4894819771 125000 187500 = true := by
  decide +kernel

private theorem partL450k16h16_106 : entry false policyL450k16h16 16 16 73619 69034 5 4894750207 125000 187500 = true := by
  decide +kernel

private theorem partL450k16h16_107 : entry false policyL450k16h16 16 16 69034 64197 5 238476902188 125000 187500 = true := by
  decide +kernel

private theorem partL450k16h16_108 : entry false policyL450k16h16 16 16 64197 53345 5 257030811450 125000 187500 = true := by
  decide +kernel

private theorem chainL450k16h16_109 : ChainAt false policyL450k16h16 16 16 53345 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 53345) < 125000)

private theorem chainL450k16h16_103 : ChainAt false policyL450k16h16 16 16 86338 125000 187500 :=
  ChainAt.cons partL450k16h16_103 (ChainAt.cons partL450k16h16_104 (ChainAt.cons partL450k16h16_105 (ChainAt.cons partL450k16h16_106 (ChainAt.cons partL450k16h16_107 (ChainAt.cons partL450k16h16_108 (chainL450k16h16_109))))))

private theorem partL450k16h16_110 : entry false policyL450k16h16 16 16 109797 97845 5 5075015455 187500 250000 = true := by
  decide +kernel

private theorem partL450k16h16_111 : entry false policyL450k16h16 16 16 97845 82838 5 5074839107 187500 250000 = true := by
  decide +kernel

private theorem chainL450k16h16_112 : ChainAt false policyL450k16h16 16 16 82838 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 82838) < 187500)

private theorem chainL450k16h16_98 : ChainAt false policyL450k16h16 16 16 109797 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL450k16h16_99 (ChainAt.cons partL450k16h16_100 (ChainAt.cons partL450k16h16_101 (ChainAt.cons partL450k16h16_102 (chainL450k16h16_103))))) (ChainAt.cons partL450k16h16_110 (ChainAt.cons partL450k16h16_111 (chainL450k16h16_112)))

private theorem chainL450k16h16_89 : ChainAt false policyL450k16h16 16 16 161552 125000 250000 :=
  ChainAt.cons partL450k16h16_89 (ChainAt.cons partL450k16h16_90 (ChainAt.cons partL450k16h16_91 (ChainAt.cons partL450k16h16_92 (ChainAt.cons partL450k16h16_93 (ChainAt.cons partL450k16h16_94 (ChainAt.cons partL450k16h16_95 (ChainAt.cons partL450k16h16_96 (ChainAt.cons partL450k16h16_97 (chainL450k16h16_98)))))))))

private theorem chainL450k16h16_9 : ChainAt false policyL450k16h16 16 16 202980 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL450k16h16_10 (ChainAt.cons partL450k16h16_11 (ChainAt.cons partL450k16h16_12 (chainL450k16h16_13)))) (ChainAt.cons partL450k16h16_86 (ChainAt.cons partL450k16h16_87 (ChainAt.cons partL450k16h16_88 (chainL450k16h16_89))))

private theorem partL450k16h16_113 : entry false policyL450k16h16 16 16 241044 217128 4 1956451 250000 500000 = true := by
  decide +kernel

private theorem partL450k16h16_114 : entry false policyL450k16h16 16 16 217128 199936 4 5655823687 250000 500000 = true := by
  decide +kernel

private theorem partL450k16h16_115 : entry false policyL450k16h16 16 16 199936 187982 4 5451714187 250000 500000 = true := by
  decide +kernel

private theorem partL450k16h16_116 : entry false policyL450k16h16 16 16 187982 180823 4 5253631731 250000 500000 = true := by
  decide +kernel

private theorem partL450k16h16_117 : entry false policyL450k16h16 16 16 180823 171187 4 5253579445 250000 500000 = true := by
  decide +kernel

private theorem partL450k16h16_118 : entry false policyL450k16h16 16 16 171187 155025 4 5253504735 250000 500000 = true := by
  decide +kernel

private theorem partL450k16h16_119 : entry false policyL450k16h16 16 16 155025 136907 4 5053364689 250000 500000 = true := by
  decide +kernel

private theorem partL450k16h16_120 : entry false policyL450k16h16 16 16 136907 118565 4 5055173767 250000 500000 = true := by
  decide +kernel

private theorem partL450k16h16_121 : entry false policyL450k16h16 16 16 118565 100329 5 888459 250000 500000 = true := by
  decide +kernel

private theorem chainL450k16h16_122 : ChainAt false policyL450k16h16 16 16 100329 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 100329) < 250000)

private theorem chainL450k16h16_3 : ChainAt false policyL450k16h16 16 16 241044 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL450k16h16_4 (ChainAt.cons partL450k16h16_5 (ChainAt.cons partL450k16h16_6 (ChainAt.cons partL450k16h16_7 (ChainAt.cons partL450k16h16_8 (chainL450k16h16_9)))))) (ChainAt.cons partL450k16h16_113 (ChainAt.cons partL450k16h16_114 (ChainAt.cons partL450k16h16_115 (ChainAt.cons partL450k16h16_116 (ChainAt.cons partL450k16h16_117 (ChainAt.cons partL450k16h16_118 (ChainAt.cons partL450k16h16_119 (ChainAt.cons partL450k16h16_120 (ChainAt.cons partL450k16h16_121 (chainL450k16h16_122))))))))))

private theorem partL450k16h16_123 : entry false policyL450k16h16 16 16 254000 223462 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL450k16h16_124 : entry false policyL450k16h16 16 16 223462 186559 4 1763547 500000 1000000 = true := by
  decide +kernel

private theorem chainL450k16h16_125 : ChainAt false policyL450k16h16 16 16 186559 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 186559) < 500000)

private theorem chainL450k16h16_0 : ChainAt false policyL450k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL450k16h16_1 (ChainAt.cons partL450k16h16_2 (chainL450k16h16_3))) (ChainAt.cons partL450k16h16_123 (ChainAt.cons partL450k16h16_124 (chainL450k16h16_125)))

private theorem coverL450k16h16 : Covers false policyL450k16h16 16 16 :=
  chainL450k16h16_0

theorem rangeL450k16h16 : Section 450 453 16 16 :=
  section_of (N:=450) (M:=453) (k:=16) (H:=16) (p:=12316) (u:=104924) (P:=35742) coverL450k16h16 tollL450k16h16 gainL450k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
