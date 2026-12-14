module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 457 to 462, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL457k17h17 : Mid.Policy := ⟨457, 462, 36, 17, 12678, 106069, false⟩

private theorem gainL457k17h17 : WorstPoint.Gram.checkGain true 16 38538 457 6 = true := by
  decide +kernel

private theorem tollL457k17h17 : WorstPoint.crestToll policyL457k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL457k17h17_1 : entry false policyL457k17h17 17 17 254000 244494 4 6054006055 0 500000 = true := by
  decide +kernel

private theorem partL457k17h17_3 : entry false policyL457k17h17 17 17 244494 229404 4 5855988709 0 250000 = true := by
  decide +kernel

private theorem partL457k17h17_4 : entry false policyL457k17h17 17 17 229404 218774 4 5855926701 0 250000 = true := by
  decide +kernel

private theorem partL457k17h17_5 : entry false policyL457k17h17 17 17 218774 212990 4 5453881385 0 250000 = true := by
  decide +kernel

private theorem partL457k17h17_6 : entry false policyL457k17h17 17 17 212990 210399 4 5453856487 0 250000 = true := by
  decide +kernel

private theorem partL457k17h17_7 : entry false policyL457k17h17 17 17 210399 208872 4 5453845225 0 250000 = true := by
  decide +kernel

private theorem partL457k17h17_9 : entry false policyL457k17h17 17 17 208872 198372 4 5253838355 0 125000 = true := by
  decide +kernel

private theorem partL457k17h17_10 : entry false policyL457k17h17 17 17 198372 190609 4 5253791813 0 125000 = true := by
  decide +kernel

private theorem partL457k17h17_11 : entry false policyL457k17h17 17 17 190609 185394 4 5051756403 0 125000 = true := by
  decide +kernel

private theorem partL457k17h17_12 : entry false policyL457k17h17 17 17 185394 182634 4 5051732349 0 125000 = true := by
  decide +kernel

private theorem partL457k17h17_13 : entry false policyL457k17h17 17 17 182634 178754 4 5051719479 0 125000 = true := by
  decide +kernel

private theorem partL457k17h17_14 : entry false policyL457k17h17 17 17 178754 176110 4 5051701225 0 125000 = true := by
  decide +kernel

private theorem partL457k17h17_15 : entry false policyL457k17h17 17 17 176110 172824 4 4853688473 0 125000 = true := by
  decide +kernel

private theorem partL457k17h17_16 : entry false policyL457k17h17 17 17 172824 171505 4 4853672739 0 125000 = true := by
  decide +kernel

private theorem partL457k17h17_18 : entry false policyL457k17h17 17 17 171505 162236 4 4853666381 0 62500 = true := by
  decide +kernel

private theorem partL457k17h17_19 : entry false policyL457k17h17 17 17 162236 155059 4 4653620795 0 62500 = true := by
  decide +kernel

private theorem partL457k17h17_20 : entry false policyL457k17h17 17 17 155059 150183 4 4653584755 0 62500 = true := by
  decide +kernel

private theorem partL457k17h17_21 : entry false policyL457k17h17 17 17 150183 145674 5 4653559793 0 62500 = true := by
  decide +kernel

private theorem partL457k17h17_22 : entry false policyL457k17h17 17 17 145674 142318 5 4653536345 0 62500 = true := by
  decide +kernel

private theorem partL457k17h17_23 : entry false policyL457k17h17 17 17 142318 139439 5 4653518657 0 62500 = true := by
  decide +kernel

private theorem partL457k17h17_24 : entry false policyL457k17h17 17 17 139439 137036 5 4653503315 0 62500 = true := by
  decide +kernel

private theorem partL457k17h17_25 : entry false policyL457k17h17 17 17 137036 135538 5 4653490389 0 62500 = true := by
  decide +kernel

private theorem partL457k17h17_27 : entry false policyL457k17h17 17 17 135538 129145 5 4653482273 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_28 : entry false policyL457k17h17 17 17 129145 123989 5 4673447143 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_29 : entry false policyL457k17h17 17 17 123989 119167 5 4673418157 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_30 : entry false policyL457k17h17 17 17 119167 114225 5 4673390497 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_31 : entry false policyL457k17h17 17 17 114225 107863 4 565057921944 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_32 : entry false policyL457k17h17 17 17 107863 98060 5 541151859852 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_33 : entry false policyL457k17h17 17 17 98060 84373 4 627519885100 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_34 : entry false policyL457k17h17 17 17 84373 65607 4 681943848824 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_35 : entry false policyL457k17h17 17 17 65607 40807 4 759083788638 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_36 : entry false policyL457k17h17 17 17 40807 8486 4 866091679120 0 31250 = true := by
  decide +kernel

private theorem partL457k17h17_37 : entry false policyL457k17h17 17 17 8486 0 2 373478 0 31250 = true := by
  decide +kernel

private theorem chainL457k17h17_27 : ChainAt false policyL457k17h17 17 17 135538 0 31250 :=
  ChainAt.cons partL457k17h17_27 (ChainAt.cons partL457k17h17_28 (ChainAt.cons partL457k17h17_29 (ChainAt.cons partL457k17h17_30 (ChainAt.cons partL457k17h17_31 (ChainAt.cons partL457k17h17_32 (ChainAt.cons partL457k17h17_33 (ChainAt.cons partL457k17h17_34 (ChainAt.cons partL457k17h17_35 (ChainAt.cons partL457k17h17_36 (ChainAt.endAt partL457k17h17_37))))))))))

private theorem partL457k17h17_38 : entry false policyL457k17h17 17 17 135538 127094 5 4853458901 31250 62500 = true := by
  decide +kernel

private theorem partL457k17h17_39 : entry false policyL457k17h17 17 17 127094 118813 5 4875409317 31250 62500 = true := by
  decide +kernel

private theorem partL457k17h17_40 : entry false policyL457k17h17 17 17 118813 112158 5 4875358811 31250 62500 = true := by
  decide +kernel

private theorem partL457k17h17_41 : entry false policyL457k17h17 17 17 112158 104598 5 410029721890 31250 62500 = true := by
  decide +kernel

private theorem partL457k17h17_42 : entry false policyL457k17h17 17 17 104598 93722 5 438039700308 31250 62500 = true := by
  decide +kernel

private theorem partL457k17h17_43 : entry false policyL457k17h17 17 17 93722 78881 5 478987666066 31250 62500 = true := by
  decide +kernel

private theorem partL457k17h17_44 : entry false policyL457k17h17 17 17 78881 59142 5 536185611654 31250 62500 = true := by
  decide +kernel

private theorem partL457k17h17_45 : entry false policyL457k17h17 17 17 59142 34017 5 614833519100 31250 62500 = true := by
  decide +kernel

private theorem partL457k17h17_46 : entry false policyL457k17h17 17 17 34017 471 4 613558 31250 62500 = true := by
  decide +kernel

private theorem chainL457k17h17_47 : ChainAt false policyL457k17h17 17 17 471 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 471) < 31250)

private theorem chainL457k17h17_38 : ChainAt false policyL457k17h17 17 17 135538 31250 62500 :=
  ChainAt.cons partL457k17h17_38 (ChainAt.cons partL457k17h17_39 (ChainAt.cons partL457k17h17_40 (ChainAt.cons partL457k17h17_41 (ChainAt.cons partL457k17h17_42 (ChainAt.cons partL457k17h17_43 (ChainAt.cons partL457k17h17_44 (ChainAt.cons partL457k17h17_45 (ChainAt.cons partL457k17h17_46 (chainL457k17h17_47)))))))))

private theorem chainL457k17h17_26 : ChainAt false policyL457k17h17 17 17 135538 0 62500 :=
  ChainAt.split (mid:=31250) (chainL457k17h17_27) (chainL457k17h17_38)

private theorem partL457k17h17_48 : entry false policyL457k17h17 17 17 171505 158854 4 4853638085 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_49 : entry false policyL457k17h17 17 17 158854 149049 4 4853569179 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_50 : entry false policyL457k17h17 17 17 149049 141657 4 4853513407 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_51 : entry false policyL457k17h17 17 17 141657 135817 5 4653469621 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_52 : entry false policyL457k17h17 17 17 135817 128142 5 4853434353 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_53 : entry false policyL457k17h17 17 17 128142 121401 5 4873386233 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_54 : entry false policyL457k17h17 17 17 121401 116348 5 4873342367 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_55 : entry false policyL457k17h17 17 17 116348 112677 5 4875308415 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_56 : entry false policyL457k17h17 17 17 112677 109285 5 4875283117 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_57 : entry false policyL457k17h17 17 17 109285 106219 5 4875259235 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_58 : entry false policyL457k17h17 17 17 106219 103867 5 318119550448 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_59 : entry false policyL457k17h17 17 17 103867 100691 5 326761541886 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_60 : entry false policyL457k17h17 17 17 100691 96305 5 338483529936 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_61 : entry false policyL457k17h17 17 17 96305 90427 5 354777512642 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_62 : entry false policyL457k17h17 17 17 90427 82808 5 376811487860 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_63 : entry false policyL457k17h17 17 17 82808 73437 5 405715452532 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_64 : entry false policyL457k17h17 17 17 73437 61639 5 961034 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_65 : entry false policyL457k17h17 17 17 61639 44911 5 838414 62500 125000 = true := by
  decide +kernel

private theorem partL457k17h17_66 : entry false policyL457k17h17 17 17 44911 16303 5 613944 62500 125000 = true := by
  decide +kernel

private theorem chainL457k17h17_67 : ChainAt false policyL457k17h17 17 17 16303 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 16303) < 62500)

private theorem chainL457k17h17_57 : ChainAt false policyL457k17h17 17 17 109285 62500 125000 :=
  ChainAt.cons partL457k17h17_57 (ChainAt.cons partL457k17h17_58 (ChainAt.cons partL457k17h17_59 (ChainAt.cons partL457k17h17_60 (ChainAt.cons partL457k17h17_61 (ChainAt.cons partL457k17h17_62 (ChainAt.cons partL457k17h17_63 (ChainAt.cons partL457k17h17_64 (ChainAt.cons partL457k17h17_65 (ChainAt.cons partL457k17h17_66 (chainL457k17h17_67))))))))))

private theorem chainL457k17h17_17 : ChainAt false policyL457k17h17 17 17 171505 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL457k17h17_18 (ChainAt.cons partL457k17h17_19 (ChainAt.cons partL457k17h17_20 (ChainAt.cons partL457k17h17_21 (ChainAt.cons partL457k17h17_22 (ChainAt.cons partL457k17h17_23 (ChainAt.cons partL457k17h17_24 (ChainAt.cons partL457k17h17_25 (chainL457k17h17_26))))))))) (ChainAt.cons partL457k17h17_48 (ChainAt.cons partL457k17h17_49 (ChainAt.cons partL457k17h17_50 (ChainAt.cons partL457k17h17_51 (ChainAt.cons partL457k17h17_52 (ChainAt.cons partL457k17h17_53 (ChainAt.cons partL457k17h17_54 (ChainAt.cons partL457k17h17_55 (ChainAt.cons partL457k17h17_56 (chainL457k17h17_57))))))))))

private theorem chainL457k17h17_13 : ChainAt false policyL457k17h17 17 17 182634 0 125000 :=
  ChainAt.cons partL457k17h17_13 (ChainAt.cons partL457k17h17_14 (ChainAt.cons partL457k17h17_15 (ChainAt.cons partL457k17h17_16 (chainL457k17h17_17))))

private theorem partL457k17h17_68 : entry false policyL457k17h17 17 17 208872 194946 4 5253810883 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_69 : entry false policyL457k17h17 17 17 194946 183619 4 5253737291 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_70 : entry false policyL457k17h17 17 17 183619 174008 4 5053674411 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_71 : entry false policyL457k17h17 17 17 174008 166683 4 5053618961 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_72 : entry false policyL457k17h17 17 17 166683 161338 4 5053575131 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_73 : entry false policyL457k17h17 17 17 161338 157370 4 4853542003 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_74 : entry false policyL457k17h17 17 17 157370 154430 4 4853517001 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_75 : entry false policyL457k17h17 17 17 154430 151915 4 4853498151 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_76 : entry false policyL457k17h17 17 17 151915 147211 4 4853481795 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_77 : entry false policyL457k17h17 17 17 147211 141695 5 5055450801 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_78 : entry false policyL457k17h17 17 17 141695 137213 5 5055413147 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_79 : entry false policyL457k17h17 17 17 137213 132976 5 5055381621 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_80 : entry false policyL457k17h17 17 17 132976 130103 5 5055350981 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_81 : entry false policyL457k17h17 17 17 130103 127362 5 5055329705 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_82 : entry false policyL457k17h17 17 17 127362 125343 5 5055309005 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_83 : entry false policyL457k17h17 17 17 125343 123449 5 5055293491 125000 250000 = true := by
  decide +kernel

private theorem partL457k17h17_85 : entry false policyL457k17h17 17 17 123449 116555 5 5075278743 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_86 : entry false policyL457k17h17 17 17 116555 110622 5 5075223081 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_87 : entry false policyL457k17h17 17 17 110622 105346 5 5075172465 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_88 : entry false policyL457k17h17 17 17 105346 101122 5 5075124967 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_89 : entry false policyL457k17h17 17 17 101122 97981 5 5075084971 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_90 : entry false policyL457k17h17 17 17 97981 95789 5 124141172990 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_91 : entry false policyL457k17h17 17 17 95789 92905 5 1026444 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_92 : entry false policyL457k17h17 17 17 92905 88625 5 995932 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_93 : entry false policyL457k17h17 17 17 88625 82460 5 948182 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_94 : entry false policyL457k17h17 17 17 82460 73063 5 872950 125000 187500 = true := by
  decide +kernel

private theorem partL457k17h17_95 : entry false policyL457k17h17 17 17 73063 57047 5 736154 125000 187500 = true := by
  decide +kernel

private theorem chainL457k17h17_96 : ChainAt false policyL457k17h17 17 17 57047 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 57047) < 125000)

private theorem chainL457k17h17_86 : ChainAt false policyL457k17h17 17 17 116555 125000 187500 :=
  ChainAt.cons partL457k17h17_86 (ChainAt.cons partL457k17h17_87 (ChainAt.cons partL457k17h17_88 (ChainAt.cons partL457k17h17_89 (ChainAt.cons partL457k17h17_90 (ChainAt.cons partL457k17h17_91 (ChainAt.cons partL457k17h17_92 (ChainAt.cons partL457k17h17_93 (ChainAt.cons partL457k17h17_94 (ChainAt.cons partL457k17h17_95 (chainL457k17h17_96))))))))))

private theorem partL457k17h17_97 : entry false policyL457k17h17 17 17 123449 112358 5 5075169811 187500 250000 = true := by
  decide +kernel

private theorem partL457k17h17_98 : entry false policyL457k17h17 17 17 112358 103123 5 5275047359 187500 250000 = true := by
  decide +kernel

private theorem partL457k17h17_99 : entry false policyL457k17h17 17 17 103123 93516 5 5274924343 187500 250000 = true := by
  decide +kernel

private theorem partL457k17h17_100 : entry false policyL457k17h17 17 17 93516 79920 5 749976 187500 250000 = true := by
  decide +kernel

private theorem chainL457k17h17_101 : ChainAt false policyL457k17h17 17 17 79920 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 79920) < 187500)

private theorem chainL457k17h17_98 : ChainAt false policyL457k17h17 17 17 112358 187500 250000 :=
  ChainAt.cons partL457k17h17_98 (ChainAt.cons partL457k17h17_99 (ChainAt.cons partL457k17h17_100 (chainL457k17h17_101)))

private theorem chainL457k17h17_84 : ChainAt false policyL457k17h17 17 17 123449 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL457k17h17_85 (chainL457k17h17_86)) (ChainAt.cons partL457k17h17_97 (chainL457k17h17_98))

private theorem chainL457k17h17_72 : ChainAt false policyL457k17h17 17 17 166683 125000 250000 :=
  ChainAt.cons partL457k17h17_72 (ChainAt.cons partL457k17h17_73 (ChainAt.cons partL457k17h17_74 (ChainAt.cons partL457k17h17_75 (ChainAt.cons partL457k17h17_76 (ChainAt.cons partL457k17h17_77 (ChainAt.cons partL457k17h17_78 (ChainAt.cons partL457k17h17_79 (ChainAt.cons partL457k17h17_80 (ChainAt.cons partL457k17h17_81 (ChainAt.cons partL457k17h17_82 (ChainAt.cons partL457k17h17_83 (chainL457k17h17_84))))))))))))

private theorem chainL457k17h17_8 : ChainAt false policyL457k17h17 17 17 208872 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL457k17h17_9 (ChainAt.cons partL457k17h17_10 (ChainAt.cons partL457k17h17_11 (ChainAt.cons partL457k17h17_12 (chainL457k17h17_13))))) (ChainAt.cons partL457k17h17_68 (ChainAt.cons partL457k17h17_69 (ChainAt.cons partL457k17h17_70 (ChainAt.cons partL457k17h17_71 (chainL457k17h17_72)))))

private theorem partL457k17h17_102 : entry false policyL457k17h17 17 17 244494 221416 4 1975343 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_103 : entry false policyL457k17h17 17 17 221416 205672 4 5655849557 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_104 : entry false policyL457k17h17 17 17 205672 194877 4 5655751927 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_105 : entry false policyL457k17h17 17 17 194877 189069 4 5453680083 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_106 : entry false policyL457k17h17 17 17 189069 186080 4 5453639659 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_107 : entry false policyL457k17h17 17 17 186080 183472 4 5453618281 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_108 : entry false policyL457k17h17 17 17 183472 177103 4 5255599087 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_109 : entry false policyL457k17h17 17 17 177103 167826 4 5255551241 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_110 : entry false policyL457k17h17 17 17 167826 155111 4 5255477321 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_111 : entry false policyL457k17h17 17 17 155111 142285 5 5255365695 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_112 : entry false policyL457k17h17 17 17 142285 128193 5 5255235901 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_113 : entry false policyL457k17h17 17 17 128193 111027 5 5275058991 250000 500000 = true := by
  decide +kernel

private theorem partL457k17h17_114 : entry false policyL457k17h17 17 17 111027 91740 5 667581 250000 500000 = true := by
  decide +kernel

private theorem chainL457k17h17_115 : ChainAt false policyL457k17h17 17 17 91740 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 91740) < 250000)

private theorem chainL457k17h17_112 : ChainAt false policyL457k17h17 17 17 142285 250000 500000 :=
  ChainAt.cons partL457k17h17_112 (ChainAt.cons partL457k17h17_113 (ChainAt.cons partL457k17h17_114 (chainL457k17h17_115)))

private theorem chainL457k17h17_2 : ChainAt false policyL457k17h17 17 17 244494 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL457k17h17_3 (ChainAt.cons partL457k17h17_4 (ChainAt.cons partL457k17h17_5 (ChainAt.cons partL457k17h17_6 (ChainAt.cons partL457k17h17_7 (chainL457k17h17_8)))))) (ChainAt.cons partL457k17h17_102 (ChainAt.cons partL457k17h17_103 (ChainAt.cons partL457k17h17_104 (ChainAt.cons partL457k17h17_105 (ChainAt.cons partL457k17h17_106 (ChainAt.cons partL457k17h17_107 (ChainAt.cons partL457k17h17_108 (ChainAt.cons partL457k17h17_109 (ChainAt.cons partL457k17h17_110 (ChainAt.cons partL457k17h17_111 (chainL457k17h17_112)))))))))))

private theorem partL457k17h17_116 : entry false policyL457k17h17 17 17 254000 226550 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL457k17h17_117 : entry false policyL457k17h17 17 17 226550 197891 4 1795445 500000 1000000 = true := by
  decide +kernel

private theorem partL457k17h17_118 : entry false policyL457k17h17 17 17 197891 160027 5 1412747 500000 1000000 = true := by
  decide +kernel

private theorem chainL457k17h17_119 : ChainAt false policyL457k17h17 17 17 160027 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 160027) < 500000)

private theorem chainL457k17h17_0 : ChainAt false policyL457k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL457k17h17_1 (chainL457k17h17_2)) (ChainAt.cons partL457k17h17_116 (ChainAt.cons partL457k17h17_117 (ChainAt.cons partL457k17h17_118 (chainL457k17h17_119))))

private theorem coverL457k17h17 : Covers false policyL457k17h17 17 17 :=
  chainL457k17h17_0

theorem rangeL457k17h17 : Section 457 462 17 17 :=
  section_of (N:=457) (M:=462) (k:=17) (H:=17) (p:=12678) (u:=106069) (P:=38538) coverL457k17h17 tollL457k17h17 gainL457k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
