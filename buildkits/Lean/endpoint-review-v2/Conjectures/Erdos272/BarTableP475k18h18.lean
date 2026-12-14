module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 475 to 499, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP475k18h18 : Mid.Policy := ⟨475, 499, 36, 18, 12953, 100680, false⟩

private theorem gainP475k18h18 : WorstPoint.Gram.checkGain false 18 34502 475 25 = true := by
  decide +kernel

private theorem tollP475k18h18 : WorstPoint.crestToll policyP475k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP475k18h18_1 : entry false policyP475k18h18 18 18 254000 245328 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partP475k18h18_3 : entry false policyP475k18h18 18 18 245328 230244 4 5855992079 0 250000 = true := by
  decide +kernel

private theorem partP475k18h18_4 : entry false policyP475k18h18 18 18 230244 220873 4 5855930205 0 250000 = true := by
  decide +kernel

private theorem partP475k18h18_5 : entry false policyP475k18h18 18 18 220873 215871 4 5653890539 0 250000 = true := by
  decide +kernel

private theorem partP475k18h18_6 : entry false policyP475k18h18 18 18 215871 213045 4 5653869131 0 250000 = true := by
  decide +kernel

private theorem partP475k18h18_8 : entry false policyP475k18h18 18 18 213045 202663 5 5455856727 0 125000 = true := by
  decide +kernel

private theorem partP475k18h18_9 : entry false policyP475k18h18 18 18 202663 196848 4 5253810979 0 125000 = true := by
  decide +kernel

private theorem partP475k18h18_10 : entry false policyP475k18h18 18 18 196848 191420 4 5253784957 0 125000 = true := by
  decide +kernel

private theorem partP475k18h18_11 : entry false policyP475k18h18 18 18 191420 188111 4 5253760317 0 125000 = true := by
  decide +kernel

private theorem partP475k18h18_12 : entry false policyP475k18h18 18 18 188111 185423 5 5253745125 0 125000 = true := by
  decide +kernel

private theorem partP475k18h18_13 : entry false policyP475k18h18 18 18 185423 183723 5 5253732685 0 125000 = true := by
  decide +kernel

private theorem partP475k18h18_14 : entry false policyP475k18h18 18 18 183723 181076 5 5253724771 0 125000 = true := by
  decide +kernel

private theorem partP475k18h18_15 : entry false policyP475k18h18 18 18 181076 179419 5 5253712375 0 125000 = true := by
  decide +kernel

private theorem partP475k18h18_17 : entry false policyP475k18h18 18 18 179419 169046 5 5051704367 0 62500 = true := by
  decide +kernel

private theorem partP475k18h18_18 : entry false policyP475k18h18 18 18 169046 160745 5 5053654663 0 62500 = true := by
  decide +kernel

private theorem partP475k18h18_19 : entry false policyP475k18h18 18 18 160745 154007 5 5053613775 0 62500 = true := by
  decide +kernel

private theorem partP475k18h18_20 : entry false policyP475k18h18 18 18 154007 148688 5 5053579803 0 62500 = true := by
  decide +kernel

private theorem partP475k18h18_21 : entry false policyP475k18h18 18 18 148688 145102 5 5053552457 0 62500 = true := by
  decide +kernel

private theorem partP475k18h18_22 : entry false policyP475k18h18 18 18 145102 141931 5 4853533545 0 62500 = true := by
  decide +kernel

private theorem partP475k18h18_23 : entry false policyP475k18h18 18 18 141931 139598 5 4853516803 0 62500 = true := by
  decide +kernel

private theorem partP475k18h18_24 : entry false policyP475k18h18 18 18 139598 137994 5 4853504367 0 62500 = true := by
  decide +kernel

private theorem partP475k18h18_25 : entry false policyP475k18h18 18 18 137994 135664 5 4853495755 0 62500 = true := by
  decide +kernel

private theorem partP475k18h18_27 : entry false policyP475k18h18 18 18 135664 129317 5 4873483177 0 31250 = true := by
  decide +kernel

private theorem partP475k18h18_28 : entry false policyP475k18h18 18 18 129317 124508 5 4873448301 0 31250 = true := by
  decide +kernel

private theorem partP475k18h18_29 : entry false policyP475k18h18 18 18 124508 118767 5 474377890804 0 31250 = true := by
  decide +kernel

private theorem partP475k18h18_30 : entry false policyP475k18h18 18 18 118767 109945 5 495427878930 0 31250 = true := by
  decide +kernel

private theorem partP475k18h18_31 : entry false policyP475k18h18 18 18 109945 97141 5 528179859498 0 31250 = true := by
  decide +kernel

private theorem partP475k18h18_32 : entry false policyP475k18h18 18 18 97141 79460 5 576627828326 0 31250 = true := by
  decide +kernel

private theorem partP475k18h18_33 : entry false policyP475k18h18 18 18 79460 56524 5 645437777984 0 31250 = true := by
  decide +kernel

private theorem partP475k18h18_34 : entry false policyP475k18h18 18 18 56524 27903 5 738353694344 0 31250 = true := by
  decide +kernel

private theorem partP475k18h18_35 : entry false policyP475k18h18 18 18 27903 0 3 673168 0 31250 = true := by
  decide +kernel

private theorem chainP475k18h18_27 : ChainAt false policyP475k18h18 18 18 135664 0 31250 :=
  ChainAt.cons partP475k18h18_27 (ChainAt.cons partP475k18h18_28 (ChainAt.cons partP475k18h18_29 (ChainAt.cons partP475k18h18_30 (ChainAt.cons partP475k18h18_31 (ChainAt.cons partP475k18h18_32 (ChainAt.cons partP475k18h18_33 (ChainAt.cons partP475k18h18_34 (ChainAt.endAt partP475k18h18_35))))))))

private theorem partP475k18h18_36 : entry false policyP475k18h18 18 18 135664 128474 5 5075459851 31250 62500 = true := by
  decide +kernel

private theorem partP475k18h18_37 : entry false policyP475k18h18 18 18 128474 121921 5 5075417749 31250 62500 = true := by
  decide +kernel

private theorem partP475k18h18_38 : entry false policyP475k18h18 18 18 121921 114565 5 369409742528 31250 62500 = true := by
  decide +kernel

private theorem partP475k18h18_39 : entry false policyP475k18h18 18 18 114565 104273 5 396153723394 31250 62500 = true := by
  decide +kernel

private theorem partP475k18h18_40 : entry false policyP475k18h18 18 18 104273 90037 5 434127694218 31250 62500 = true := by
  decide +kernel

private theorem partP475k18h18_41 : entry false policyP475k18h18 18 18 90037 71633 5 487787648218 31250 62500 = true := by
  decide +kernel

private theorem partP475k18h18_42 : entry false policyP475k18h18 18 18 71633 48749 5 559265575466 31250 62500 = true := by
  decide +kernel

private theorem partP475k18h18_43 : entry false policyP475k18h18 18 18 48749 20883 5 651829450006 31250 62500 = true := by
  decide +kernel

private theorem partP475k18h18_44 : entry false policyP475k18h18 18 18 20883 0 3 364206 31250 62500 = true := by
  decide +kernel

private theorem chainP475k18h18_36 : ChainAt false policyP475k18h18 18 18 135664 31250 62500 :=
  ChainAt.cons partP475k18h18_36 (ChainAt.cons partP475k18h18_37 (ChainAt.cons partP475k18h18_38 (ChainAt.cons partP475k18h18_39 (ChainAt.cons partP475k18h18_40 (ChainAt.cons partP475k18h18_41 (ChainAt.cons partP475k18h18_42 (ChainAt.cons partP475k18h18_43 (ChainAt.endAt partP475k18h18_44))))))))

private theorem chainP475k18h18_26 : ChainAt false policyP475k18h18 18 18 135664 0 62500 :=
  ChainAt.split (mid:=31250) (chainP475k18h18_27) (chainP475k18h18_36)

private theorem partP475k18h18_45 : entry false policyP475k18h18 18 18 179419 166426 5 5053679829 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_46 : entry false policyP475k18h18 18 18 166426 155748 5 5053611009 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_47 : entry false policyP475k18h18 18 18 155748 147570 5 5053551949 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_48 : entry false policyP475k18h18 18 18 147570 141309 5 5053504997 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_49 : entry false policyP475k18h18 18 18 141309 136341 5 5053467933 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_50 : entry false policyP475k18h18 18 18 136341 129495 5 5073437795 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_51 : entry false policyP475k18h18 18 18 129495 123240 5 5075395055 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_52 : entry false policyP475k18h18 18 18 123240 118802 5 5075354693 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_53 : entry false policyP475k18h18 18 18 118802 115252 5 5075325225 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_54 : entry false policyP475k18h18 18 18 115252 111738 5 280285576328 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_55 : entry false policyP475k18h18 18 18 111738 106845 5 292987564666 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_56 : entry false policyP475k18h18 18 18 106845 100334 5 310795547658 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_57 : entry false policyP475k18h18 18 18 100334 92030 5 334719523478 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_58 : entry false policyP475k18h18 18 18 92030 81754 5 365619489654 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_59 : entry false policyP475k18h18 18 18 81754 69540 5 404489442062 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_60 : entry false policyP475k18h18 18 18 69540 54361 5 922632 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_61 : entry false policyP475k18h18 18 18 54361 32911 5 750808 62500 125000 = true := by
  decide +kernel

private theorem partP475k18h18_62 : entry false policyP475k18h18 18 18 32911 0 4 655432990862 62500 125000 = true := by
  decide +kernel

private theorem chainP475k18h18_55 : ChainAt false policyP475k18h18 18 18 111738 62500 125000 :=
  ChainAt.cons partP475k18h18_55 (ChainAt.cons partP475k18h18_56 (ChainAt.cons partP475k18h18_57 (ChainAt.cons partP475k18h18_58 (ChainAt.cons partP475k18h18_59 (ChainAt.cons partP475k18h18_60 (ChainAt.cons partP475k18h18_61 (ChainAt.endAt partP475k18h18_62)))))))

private theorem chainP475k18h18_16 : ChainAt false policyP475k18h18 18 18 179419 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP475k18h18_17 (ChainAt.cons partP475k18h18_18 (ChainAt.cons partP475k18h18_19 (ChainAt.cons partP475k18h18_20 (ChainAt.cons partP475k18h18_21 (ChainAt.cons partP475k18h18_22 (ChainAt.cons partP475k18h18_23 (ChainAt.cons partP475k18h18_24 (ChainAt.cons partP475k18h18_25 (chainP475k18h18_26)))))))))) (ChainAt.cons partP475k18h18_45 (ChainAt.cons partP475k18h18_46 (ChainAt.cons partP475k18h18_47 (ChainAt.cons partP475k18h18_48 (ChainAt.cons partP475k18h18_49 (ChainAt.cons partP475k18h18_50 (ChainAt.cons partP475k18h18_51 (ChainAt.cons partP475k18h18_52 (ChainAt.cons partP475k18h18_53 (ChainAt.cons partP475k18h18_54 (chainP475k18h18_55)))))))))))

private theorem chainP475k18h18_13 : ChainAt false policyP475k18h18 18 18 185423 0 125000 :=
  ChainAt.cons partP475k18h18_13 (ChainAt.cons partP475k18h18_14 (ChainAt.cons partP475k18h18_15 (chainP475k18h18_16)))

private theorem partP475k18h18_63 : entry false policyP475k18h18 18 18 213045 199241 5 5653832665 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_64 : entry false policyP475k18h18 18 18 199241 188462 4 5455760575 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_65 : entry false policyP475k18h18 18 18 188462 179300 5 5253701743 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_66 : entry false policyP475k18h18 18 18 179300 171326 5 5253649967 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_67 : entry false policyP475k18h18 18 18 171326 166198 5 5253603279 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_68 : entry false policyP475k18h18 18 18 166198 162083 5 5255572379 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_69 : entry false policyP475k18h18 18 18 162083 158891 5 5255547045 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_70 : entry false policyP475k18h18 18 18 158891 156310 5 5255527045 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_71 : entry false policyP475k18h18 18 18 156310 154283 5 5053510437 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_72 : entry false policyP475k18h18 18 18 154283 151726 5 5053497401 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_73 : entry false policyP475k18h18 18 18 151726 147220 5 5255480959 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_74 : entry false policyP475k18h18 18 18 147220 141901 5 5255451063 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_75 : entry false policyP475k18h18 18 18 141901 137036 5 5255414775 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_76 : entry false policyP475k18h18 18 18 137036 133400 5 5255380557 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_77 : entry false policyP475k18h18 18 18 133400 130390 5 5255354285 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_78 : entry false policyP475k18h18 18 18 130390 128557 5 5255332049 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_79 : entry false policyP475k18h18 18 18 128557 126428 5 5275318299 125000 250000 = true := by
  decide +kernel

private theorem partP475k18h18_81 : entry false policyP475k18h18 18 18 126428 119775 5 5275302077 125000 187500 = true := by
  decide +kernel

private theorem partP475k18h18_82 : entry false policyP475k18h18 18 18 119775 114310 5 5275249669 125000 187500 = true := by
  decide +kernel

private theorem partP475k18h18_83 : entry false policyP475k18h18 18 18 114310 109861 5 5275204447 125000 187500 = true := by
  decide +kernel

private theorem partP475k18h18_84 : entry false policyP475k18h18 18 18 109861 106345 5 76651237342 125000 187500 = true := by
  decide +kernel

private theorem partP475k18h18_85 : entry false policyP475k18h18 18 18 106345 102040 5 89151218234 125000 187500 = true := by
  decide +kernel

private theorem partP475k18h18_86 : entry false policyP475k18h18 18 18 102040 96708 5 104549193300 125000 187500 = true := by
  decide +kernel

private theorem partP475k18h18_87 : entry false policyP475k18h18 18 18 96708 90126 5 123771159686 125000 187500 = true := by
  decide +kernel

private theorem partP475k18h18_88 : entry false policyP475k18h18 18 18 90126 81283 5 965294 125000 187500 = true := by
  decide +kernel

private theorem partP475k18h18_89 : entry false policyP475k18h18 18 18 81283 68512 5 857520 125000 187500 = true := by
  decide +kernel

private theorem partP475k18h18_90 : entry false policyP475k18h18 18 18 68512 47164 5 228330881692 125000 187500 = true := by
  decide +kernel

private theorem chainP475k18h18_91 : ChainAt false policyP475k18h18 18 18 47164 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 47164) < 125000)

private theorem chainP475k18h18_82 : ChainAt false policyP475k18h18 18 18 119775 125000 187500 :=
  ChainAt.cons partP475k18h18_82 (ChainAt.cons partP475k18h18_83 (ChainAt.cons partP475k18h18_84 (ChainAt.cons partP475k18h18_85 (ChainAt.cons partP475k18h18_86 (ChainAt.cons partP475k18h18_87 (ChainAt.cons partP475k18h18_88 (ChainAt.cons partP475k18h18_89 (ChainAt.cons partP475k18h18_90 (chainP475k18h18_91)))))))))

private theorem partP475k18h18_92 : entry false policyP475k18h18 18 18 126428 116393 5 5275199815 187500 250000 = true := by
  decide +kernel

private theorem partP475k18h18_93 : entry false policyP475k18h18 18 18 116393 108298 5 5275094439 187500 250000 = true := by
  decide +kernel

private theorem partP475k18h18_94 : entry false policyP475k18h18 18 18 108298 102048 5 5274996335 187500 250000 = true := by
  decide +kernel

private theorem partP475k18h18_95 : entry false policyP475k18h18 18 18 102048 93176 5 902870 187500 250000 = true := by
  decide +kernel

private theorem partP475k18h18_96 : entry false policyP475k18h18 18 18 93176 76629 5 742548 187500 250000 = true := by
  decide +kernel

private theorem chainP475k18h18_97 : ChainAt false policyP475k18h18 18 18 76629 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 76629) < 187500)

private theorem chainP475k18h18_93 : ChainAt false policyP475k18h18 18 18 116393 187500 250000 :=
  ChainAt.cons partP475k18h18_93 (ChainAt.cons partP475k18h18_94 (ChainAt.cons partP475k18h18_95 (ChainAt.cons partP475k18h18_96 (chainP475k18h18_97))))

private theorem chainP475k18h18_80 : ChainAt false policyP475k18h18 18 18 126428 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP475k18h18_81 (chainP475k18h18_82)) (ChainAt.cons partP475k18h18_92 (chainP475k18h18_93))

private theorem chainP475k18h18_68 : ChainAt false policyP475k18h18 18 18 166198 125000 250000 :=
  ChainAt.cons partP475k18h18_68 (ChainAt.cons partP475k18h18_69 (ChainAt.cons partP475k18h18_70 (ChainAt.cons partP475k18h18_71 (ChainAt.cons partP475k18h18_72 (ChainAt.cons partP475k18h18_73 (ChainAt.cons partP475k18h18_74 (ChainAt.cons partP475k18h18_75 (ChainAt.cons partP475k18h18_76 (ChainAt.cons partP475k18h18_77 (ChainAt.cons partP475k18h18_78 (ChainAt.cons partP475k18h18_79 (chainP475k18h18_80))))))))))))

private theorem chainP475k18h18_7 : ChainAt false policyP475k18h18 18 18 213045 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP475k18h18_8 (ChainAt.cons partP475k18h18_9 (ChainAt.cons partP475k18h18_10 (ChainAt.cons partP475k18h18_11 (ChainAt.cons partP475k18h18_12 (chainP475k18h18_13)))))) (ChainAt.cons partP475k18h18_63 (ChainAt.cons partP475k18h18_64 (ChainAt.cons partP475k18h18_65 (ChainAt.cons partP475k18h18_66 (ChainAt.cons partP475k18h18_67 (chainP475k18h18_68))))))

private theorem partP475k18h18_98 : entry false policyP475k18h18 18 18 245328 221843 5 1979875 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_99 : entry false policyP475k18h18 18 18 221843 206116 5 5855852305 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_100 : entry false policyP475k18h18 18 18 206116 197632 4 5855754985 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_101 : entry false policyP475k18h18 18 18 197632 190410 5 5653698977 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_102 : entry false policyP475k18h18 18 18 190410 186823 5 5655649321 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_103 : entry false policyP475k18h18 18 18 186823 184840 5 5655623835 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_104 : entry false policyP475k18h18 18 18 184840 179213 5 5455609291 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_105 : entry false policyP475k18h18 18 18 179213 171568 5 5455567531 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_106 : entry false policyP475k18h18 18 18 171568 160108 5 5455507997 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_107 : entry false policyP475k18h18 18 18 160108 147277 5 5455411415 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_108 : entry false policyP475k18h18 18 18 147277 133790 5 5455289193 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_109 : entry false policyP475k18h18 18 18 133790 118987 5 5475135487 250000 500000 = true := by
  decide +kernel

private theorem partP475k18h18_110 : entry false policyP475k18h18 18 18 118987 101551 5 5476902641 250000 500000 = true := by
  decide +kernel

private theorem chainP475k18h18_111 : ChainAt false policyP475k18h18 18 18 101551 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 101551) < 250000)

private theorem chainP475k18h18_108 : ChainAt false policyP475k18h18 18 18 147277 250000 500000 :=
  ChainAt.cons partP475k18h18_108 (ChainAt.cons partP475k18h18_109 (ChainAt.cons partP475k18h18_110 (chainP475k18h18_111)))

private theorem chainP475k18h18_2 : ChainAt false policyP475k18h18 18 18 245328 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP475k18h18_3 (ChainAt.cons partP475k18h18_4 (ChainAt.cons partP475k18h18_5 (ChainAt.cons partP475k18h18_6 (chainP475k18h18_7))))) (ChainAt.cons partP475k18h18_98 (ChainAt.cons partP475k18h18_99 (ChainAt.cons partP475k18h18_100 (ChainAt.cons partP475k18h18_101 (ChainAt.cons partP475k18h18_102 (ChainAt.cons partP475k18h18_103 (ChainAt.cons partP475k18h18_104 (ChainAt.cons partP475k18h18_105 (ChainAt.cons partP475k18h18_106 (ChainAt.cons partP475k18h18_107 (chainP475k18h18_108)))))))))))

private theorem partP475k18h18_112 : entry false policyP475k18h18 18 18 254000 228529 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP475k18h18_113 : entry false policyP475k18h18 18 18 228529 198344 5 1815227 500000 1000000 = true := by
  decide +kernel

private theorem partP475k18h18_114 : entry false policyP475k18h18 18 18 198344 160632 5 1421541 500000 1000000 = true := by
  decide +kernel

private theorem chainP475k18h18_115 : ChainAt false policyP475k18h18 18 18 160632 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 160632) < 500000)

private theorem chainP475k18h18_0 : ChainAt false policyP475k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP475k18h18_1 (chainP475k18h18_2)) (ChainAt.cons partP475k18h18_112 (ChainAt.cons partP475k18h18_113 (ChainAt.cons partP475k18h18_114 (chainP475k18h18_115))))

private theorem coverP475k18h18 : Covers false policyP475k18h18 18 18 :=
  chainP475k18h18_0

theorem rangeP475k18h18 : Section false 475 499 18 18 :=
  section_of (N:=475) (M:=499) (k:=18) (H:=18) (p:=12953) (u:=100680) (P:=34502) coverP475k18h18 tollP475k18h18 gainP475k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
