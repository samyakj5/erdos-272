module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 454 to 456, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL454k16h16 : Mid.Policy := ⟨454, 456, 36, 16, 12130, 105517, false⟩

private theorem gainL454k16h16 : WorstPoint.Gram.checkGain true 15 37050 454 3 = true := by
  decide +kernel

private theorem tollL454k16h16 : WorstPoint.crestToll policyL454k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL454k16h16_1 : entry false policyL454k16h16 16 16 254000 243144 4 6054006055 0 500000 = true := by
  decide +kernel

private theorem partL454k16h16_2 : entry false policyL454k16h16 16 16 243144 241207 4 6055983441 0 500000 = true := by
  decide +kernel

private theorem partL454k16h16_4 : entry false policyL454k16h16 16 16 241207 224568 4 5653975167 0 250000 = true := by
  decide +kernel

private theorem partL454k16h16_5 : entry false policyL454k16h16 16 16 224568 213535 4 5451905997 0 250000 = true := by
  decide +kernel

private theorem partL454k16h16_6 : entry false policyL454k16h16 16 16 213535 206951 4 5251858645 0 250000 = true := by
  decide +kernel

private theorem partL454k16h16_7 : entry false policyL454k16h16 16 16 206951 204630 4 5251829927 0 250000 = true := by
  decide +kernel

private theorem partL454k16h16_8 : entry false policyL454k16h16 16 16 204630 202543 4 5251819693 0 250000 = true := by
  decide +kernel

private theorem partL454k16h16_10 : entry false policyL454k16h16 16 16 202543 190377 4 5051810243 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_11 : entry false policyL454k16h16 16 16 190377 181018 4 4851755141 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_12 : entry false policyL454k16h16 16 16 181018 172882 4 4851711701 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_13 : entry false policyL454k16h16 16 16 172882 166554 4 4651672815 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_14 : entry false policyL454k16h16 16 16 166554 161627 4 4651642093 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_15 : entry false policyL454k16h16 16 16 161627 158355 4 4651617767 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_16 : entry false policyL454k16h16 16 16 158355 154983 4 4651601405 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_17 : entry false policyL454k16h16 16 16 154983 152843 4 4651584367 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_18 : entry false policyL454k16h16 16 16 152843 150396 4 4651573457 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_19 : entry false policyL454k16h16 16 16 150396 148952 4 4651560889 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_20 : entry false policyL454k16h16 16 16 148952 147570 4 4651553425 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_21 : entry false policyL454k16h16 16 16 147570 146037 4 4651546245 0 125000 = true := by
  decide +kernel

private theorem partL454k16h16_23 : entry false policyL454k16h16 16 16 146037 135801 4 4451538043 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_24 : entry false policyL454k16h16 16 16 135801 128720 4 4451483499 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_25 : entry false policyL454k16h16 16 16 128720 123434 4 4453444557 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_26 : entry false policyL454k16h16 16 16 123434 117646 4 4473414801 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_27 : entry false policyL454k16h16 16 16 117646 112216 4 4473381457 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_28 : entry false policyL454k16h16 16 16 112216 107512 5 4473349421 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_29 : entry false policyL454k16h16 16 16 107512 102814 5 4473321035 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_30 : entry false policyL454k16h16 16 16 102814 98304 5 4473292059 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_31 : entry false policyL454k16h16 16 16 98304 94724 5 4473263613 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_32 : entry false policyL454k16h16 16 16 94724 91391 5 4473240565 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_33 : entry false policyL454k16h16 16 16 91391 88643 5 4473218711 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_34 : entry false policyL454k16h16 16 16 88643 86373 5 4473200393 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_35 : entry false policyL454k16h16 16 16 86373 84670 5 4473185045 0 62500 = true := by
  decide +kernel

private theorem partL454k16h16_37 : entry false policyL454k16h16 16 16 84670 79708 4 689595858520 0 31250 = true := by
  decide +kernel

private theorem partL454k16h16_38 : entry false policyL454k16h16 16 16 79708 72395 4 709777844082 0 31250 = true := by
  decide +kernel

private theorem partL454k16h16_39 : entry false policyL454k16h16 16 16 72395 61633 4 739905821158 0 31250 = true := by
  decide +kernel

private theorem partL454k16h16_40 : entry false policyL454k16h16 16 16 61633 46449 4 785119783158 0 31250 = true := by
  decide +kernel

private theorem partL454k16h16_41 : entry false policyL454k16h16 16 16 46449 25140 4 850827717908 0 31250 = true := by
  decide +kernel

private theorem partL454k16h16_42 : entry false policyL454k16h16 16 16 25140 0 3 639224 0 31250 = true := by
  decide +kernel

private theorem chainL454k16h16_41 : ChainAt false policyL454k16h16 16 16 46449 0 31250 :=
  ChainAt.cons partL454k16h16_41 (ChainAt.endAt partL454k16h16_42)

private theorem partL454k16h16_43 : entry false policyL454k16h16 16 16 84670 79419 5 4695125109 31250 62500 = true := by
  decide +kernel

private theorem partL454k16h16_44 : entry false policyL454k16h16 16 16 79419 73959 4 592979672710 31250 62500 = true := by
  decide +kernel

private theorem partL454k16h16_45 : entry false policyL454k16h16 16 16 73959 66322 4 615049650666 31250 62500 = true := by
  decide +kernel

private theorem partL454k16h16_46 : entry false policyL454k16h16 16 16 66322 55803 4 646337616642 31250 62500 = true := by
  decide +kernel

private theorem partL454k16h16_47 : entry false policyL454k16h16 16 16 55803 41288 4 690279561990 31250 62500 = true := by
  decide +kernel

private theorem partL454k16h16_48 : entry false policyL454k16h16 16 16 41288 20274 4 711328 31250 62500 = true := by
  decide +kernel

private theorem partL454k16h16_49 : entry false policyL454k16h16 16 16 20274 0 3 347304 31250 62500 = true := by
  decide +kernel

private theorem chainL454k16h16_47 : ChainAt false policyL454k16h16 16 16 55803 31250 62500 :=
  ChainAt.cons partL454k16h16_47 (ChainAt.cons partL454k16h16_48 (ChainAt.endAt partL454k16h16_49))

private theorem chainL454k16h16_36 : ChainAt false policyL454k16h16 16 16 84670 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL454k16h16_37 (ChainAt.cons partL454k16h16_38 (ChainAt.cons partL454k16h16_39 (ChainAt.cons partL454k16h16_40 (chainL454k16h16_41))))) (ChainAt.cons partL454k16h16_43 (ChainAt.cons partL454k16h16_44 (ChainAt.cons partL454k16h16_45 (ChainAt.cons partL454k16h16_46 (chainL454k16h16_47)))))

private theorem chainL454k16h16_27 : ChainAt false policyL454k16h16 16 16 117646 0 62500 :=
  ChainAt.cons partL454k16h16_27 (ChainAt.cons partL454k16h16_28 (ChainAt.cons partL454k16h16_29 (ChainAt.cons partL454k16h16_30 (ChainAt.cons partL454k16h16_31 (ChainAt.cons partL454k16h16_32 (ChainAt.cons partL454k16h16_33 (ChainAt.cons partL454k16h16_34 (ChainAt.cons partL454k16h16_35 (chainL454k16h16_36)))))))))

private theorem partL454k16h16_50 : entry false policyL454k16h16 16 16 146037 132925 4 4651495613 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_51 : entry false policyL454k16h16 16 16 132925 120084 4 4653416225 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_52 : entry false policyL454k16h16 16 16 120084 110767 4 4673333411 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_53 : entry false policyL454k16h16 16 16 110767 104050 5 4673269529 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_54 : entry false policyL454k16h16 16 16 104050 97699 5 4673221147 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_55 : entry false policyL454k16h16 16 16 97699 92468 5 4673173331 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_56 : entry false policyL454k16h16 16 16 92468 87916 5 4675132229 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_57 : entry false policyL454k16h16 16 16 87916 84596 5 4875095231 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_58 : entry false policyL454k16h16 16 16 84596 81980 5 4875067165 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_59 : entry false policyL454k16h16 16 16 81980 79850 5 4895044459 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_60 : entry false policyL454k16h16 16 16 79850 78152 5 4895025527 62500 125000 = true := by
  decide +kernel

private theorem partL454k16h16_62 : entry false policyL454k16h16 16 16 78152 73207 5 4695009943 62500 93750 = true := by
  decide +kernel

private theorem partL454k16h16_63 : entry false policyL454k16h16 16 16 73207 68024 4 501377460194 62500 93750 = true := by
  decide +kernel

private theorem partL454k16h16_64 : entry false policyL454k16h16 16 16 68024 61036 4 522233429414 62500 93750 = true := by
  decide +kernel

private theorem partL454k16h16_65 : entry false policyL454k16h16 16 16 61036 51623 4 550703382274 62500 93750 = true := by
  decide +kernel

private theorem partL454k16h16_66 : entry false policyL454k16h16 16 16 51623 38178 4 714460 62500 93750 = true := by
  decide +kernel

private theorem partL454k16h16_67 : entry false policyL454k16h16 16 16 38178 13310 4 485632 62500 93750 = true := by
  decide +kernel

private theorem chainL454k16h16_68 : ChainAt false policyL454k16h16 16 16 13310 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 13310) < 62500)

private theorem partL454k16h16_69 : entry false policyL454k16h16 16 16 78152 71794 5 4894929235 93750 125000 = true := by
  decide +kernel

private theorem partL454k16h16_70 : entry false policyL454k16h16 16 16 71794 67034 5 4894856077 93750 125000 = true := by
  decide +kernel

private theorem partL454k16h16_71 : entry false policyL454k16h16 16 16 67034 61155 5 362927153508 93750 125000 = true := by
  decide +kernel

private theorem partL454k16h16_72 : entry false policyL454k16h16 16 16 61155 52428 5 705956 93750 125000 = true := by
  decide +kernel

private theorem partL454k16h16_73 : entry false policyL454k16h16 16 16 52428 35979 5 544644 93750 125000 = true := by
  decide +kernel

private theorem chainL454k16h16_74 : ChainAt false policyL454k16h16 16 16 35979 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 35979) < 93750)

private theorem chainL454k16h16_61 : ChainAt false policyL454k16h16 16 16 78152 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL454k16h16_62 (ChainAt.cons partL454k16h16_63 (ChainAt.cons partL454k16h16_64 (ChainAt.cons partL454k16h16_65 (ChainAt.cons partL454k16h16_66 (ChainAt.cons partL454k16h16_67 (chainL454k16h16_68))))))) (ChainAt.cons partL454k16h16_69 (ChainAt.cons partL454k16h16_70 (ChainAt.cons partL454k16h16_71 (ChainAt.cons partL454k16h16_72 (ChainAt.cons partL454k16h16_73 (chainL454k16h16_74))))))

private theorem chainL454k16h16_54 : ChainAt false policyL454k16h16 16 16 104050 62500 125000 :=
  ChainAt.cons partL454k16h16_54 (ChainAt.cons partL454k16h16_55 (ChainAt.cons partL454k16h16_56 (ChainAt.cons partL454k16h16_57 (ChainAt.cons partL454k16h16_58 (ChainAt.cons partL454k16h16_59 (ChainAt.cons partL454k16h16_60 (chainL454k16h16_61)))))))

private theorem chainL454k16h16_22 : ChainAt false policyL454k16h16 16 16 146037 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL454k16h16_23 (ChainAt.cons partL454k16h16_24 (ChainAt.cons partL454k16h16_25 (ChainAt.cons partL454k16h16_26 (chainL454k16h16_27))))) (ChainAt.cons partL454k16h16_50 (ChainAt.cons partL454k16h16_51 (ChainAt.cons partL454k16h16_52 (ChainAt.cons partL454k16h16_53 (chainL454k16h16_54)))))

private theorem chainL454k16h16_13 : ChainAt false policyL454k16h16 16 16 172882 0 125000 :=
  ChainAt.cons partL454k16h16_13 (ChainAt.cons partL454k16h16_14 (ChainAt.cons partL454k16h16_15 (ChainAt.cons partL454k16h16_16 (ChainAt.cons partL454k16h16_17 (ChainAt.cons partL454k16h16_18 (ChainAt.cons partL454k16h16_19 (ChainAt.cons partL454k16h16_20 (ChainAt.cons partL454k16h16_21 (chainL454k16h16_22)))))))))

private theorem partL454k16h16_75 : entry false policyL454k16h16 16 16 202543 184859 4 5251777877 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_76 : entry false policyL454k16h16 16 16 184859 170225 4 5051681405 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_77 : entry false policyL454k16h16 16 16 170225 158955 4 4851596303 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_78 : entry false policyL454k16h16 16 16 158955 149980 4 4853527047 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_79 : entry false policyL454k16h16 16 16 149980 138459 4 4853469061 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_80 : entry false policyL454k16h16 16 16 138459 127987 4 4853390271 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_81 : entry false policyL454k16h16 16 16 127987 119998 4 4853313557 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_82 : entry false policyL454k16h16 16 16 119998 114555 4 4853251049 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_83 : entry false policyL454k16h16 16 16 114555 110754 4 4873206119 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_84 : entry false policyL454k16h16 16 16 110754 108151 4 4873173419 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_85 : entry false policyL454k16h16 16 16 108151 105575 5 4875150335 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_86 : entry false policyL454k16h16 16 16 105575 102598 5 4875126883 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_87 : entry false policyL454k16h16 16 16 102598 98678 5 4875098963 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_88 : entry false policyL454k16h16 16 16 98678 94196 5 4875060719 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_89 : entry false policyL454k16h16 16 16 94196 89663 5 4875014619 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_90 : entry false policyL454k16h16 16 16 89663 84598 5 4874964935 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_91 : entry false policyL454k16h16 16 16 84598 79240 5 4874904909 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_92 : entry false policyL454k16h16 16 16 79240 73085 5 4894834649 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_93 : entry false policyL454k16h16 16 16 73085 66667 5 4894741415 125000 250000 = true := by
  decide +kernel

private theorem partL454k16h16_94 : entry false policyL454k16h16 16 16 66667 57863 5 251104865510 125000 250000 = true := by
  decide +kernel

private theorem chainL454k16h16_95 : ChainAt false policyL454k16h16 16 16 57863 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 57863) < 125000)

private theorem chainL454k16h16_92 : ChainAt false policyL454k16h16 16 16 79240 125000 250000 :=
  ChainAt.cons partL454k16h16_92 (ChainAt.cons partL454k16h16_93 (ChainAt.cons partL454k16h16_94 (chainL454k16h16_95)))

private theorem chainL454k16h16_78 : ChainAt false policyL454k16h16 16 16 158955 125000 250000 :=
  ChainAt.cons partL454k16h16_78 (ChainAt.cons partL454k16h16_79 (ChainAt.cons partL454k16h16_80 (ChainAt.cons partL454k16h16_81 (ChainAt.cons partL454k16h16_82 (ChainAt.cons partL454k16h16_83 (ChainAt.cons partL454k16h16_84 (ChainAt.cons partL454k16h16_85 (ChainAt.cons partL454k16h16_86 (ChainAt.cons partL454k16h16_87 (ChainAt.cons partL454k16h16_88 (ChainAt.cons partL454k16h16_89 (ChainAt.cons partL454k16h16_90 (ChainAt.cons partL454k16h16_91 (chainL454k16h16_92))))))))))))))

private theorem chainL454k16h16_9 : ChainAt false policyL454k16h16 16 16 202543 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL454k16h16_10 (ChainAt.cons partL454k16h16_11 (ChainAt.cons partL454k16h16_12 (chainL454k16h16_13)))) (ChainAt.cons partL454k16h16_75 (ChainAt.cons partL454k16h16_76 (ChainAt.cons partL454k16h16_77 (chainL454k16h16_78))))

private theorem partL454k16h16_96 : entry false policyL454k16h16 16 16 241207 217211 4 1957349 250000 500000 = true := by
  decide +kernel

private theorem partL454k16h16_97 : entry false policyL454k16h16 16 16 217211 199616 4 5453823989 250000 500000 = true := by
  decide +kernel

private theorem partL454k16h16_98 : entry false policyL454k16h16 16 16 199616 187398 4 5451712057 250000 500000 = true := by
  decide +kernel

private theorem partL454k16h16_99 : entry false policyL454k16h16 16 16 187398 180566 4 5253627557 250000 500000 = true := by
  decide +kernel

private theorem partL454k16h16_100 : entry false policyL454k16h16 16 16 180566 169576 4 5253577519 250000 500000 = true := by
  decide +kernel

private theorem partL454k16h16_101 : entry false policyL454k16h16 16 16 169576 151654 4 5053491489 250000 500000 = true := by
  decide +kernel

private theorem partL454k16h16_102 : entry false policyL454k16h16 16 16 151654 132678 4 5053332529 250000 500000 = true := by
  decide +kernel

private theorem partL454k16h16_103 : entry false policyL454k16h16 16 16 132678 119084 4 1115615 250000 500000 = true := by
  decide +kernel

private theorem partL454k16h16_104 : entry false policyL454k16h16 16 16 119084 99837 5 899139 250000 500000 = true := by
  decide +kernel

private theorem chainL454k16h16_105 : ChainAt false policyL454k16h16 16 16 99837 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 99837) < 250000)

private theorem chainL454k16h16_3 : ChainAt false policyL454k16h16 16 16 241207 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL454k16h16_4 (ChainAt.cons partL454k16h16_5 (ChainAt.cons partL454k16h16_6 (ChainAt.cons partL454k16h16_7 (ChainAt.cons partL454k16h16_8 (chainL454k16h16_9)))))) (ChainAt.cons partL454k16h16_96 (ChainAt.cons partL454k16h16_97 (ChainAt.cons partL454k16h16_98 (ChainAt.cons partL454k16h16_99 (ChainAt.cons partL454k16h16_100 (ChainAt.cons partL454k16h16_101 (ChainAt.cons partL454k16h16_102 (ChainAt.cons partL454k16h16_103 (ChainAt.cons partL454k16h16_104 (chainL454k16h16_105))))))))))

private theorem partL454k16h16_106 : entry false policyL454k16h16 16 16 254000 223703 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL454k16h16_107 : entry false policyL454k16h16 16 16 223703 186495 4 1766085 500000 1000000 = true := by
  decide +kernel

private theorem chainL454k16h16_108 : ChainAt false policyL454k16h16 16 16 186495 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 186495) < 500000)

private theorem chainL454k16h16_0 : ChainAt false policyL454k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL454k16h16_1 (ChainAt.cons partL454k16h16_2 (chainL454k16h16_3))) (ChainAt.cons partL454k16h16_106 (ChainAt.cons partL454k16h16_107 (chainL454k16h16_108)))

private theorem coverL454k16h16 : Covers false policyL454k16h16 16 16 :=
  chainL454k16h16_0

theorem rangeL454k16h16 : Section 454 456 16 16 :=
  section_of (N:=454) (M:=456) (k:=16) (H:=16) (p:=12130) (u:=105517) (P:=37050) coverL454k16h16 tollL454k16h16 gainL454k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
