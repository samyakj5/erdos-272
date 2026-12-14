module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 457 to 462, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL457k15h15 : Mid.Policy := ⟨457, 462, 36, 15, 11816, 103070, false⟩

private theorem gainL457k15h15 : WorstPoint.Gram.checkGain true 14 32997 457 6 = true := by
  decide +kernel

private theorem tollL457k15h15 : WorstPoint.crestToll policyL457k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL457k15h15_1 : entry false policyL457k15h15 15 15 254000 245183 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL457k15h15_3 : entry false policyL457k15h15 15 15 245183 230845 3 1985641 0 250000 = true := by
  decide +kernel

private theorem partL457k15h15_4 : entry false policyL457k15h15 15 15 230845 216017 3 5451932305 0 250000 = true := by
  decide +kernel

private theorem partL457k15h15_5 : entry false policyL457k15h15 15 15 216017 207570 3 5251869357 0 250000 = true := by
  decide +kernel

private theorem partL457k15h15_6 : entry false policyL457k15h15 15 15 207570 203912 3 5251832647 0 250000 = true := by
  decide +kernel

private theorem partL457k15h15_7 : entry false policyL457k15h15 15 15 203912 201073 3 5051816317 0 250000 = true := by
  decide +kernel

private theorem partL457k15h15_8 : entry false policyL457k15h15 15 15 201073 199806 3 5051803699 0 250000 = true := by
  decide +kernel

private theorem partL457k15h15_10 : entry false policyL457k15h15 15 15 199806 187998 3 4851797839 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_11 : entry false policyL457k15h15 15 15 187998 179480 4 4651744001 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_12 : entry false policyL457k15h15 15 15 179480 171010 4 4651704255 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_13 : entry false policyL457k15h15 15 15 171010 164195 4 4451663587 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_14 : entry false policyL457k15h15 15 15 164195 158033 4 4451630291 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_15 : entry false policyL457k15h15 15 15 158033 153031 4 4451599587 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_16 : entry false policyL457k15h15 15 15 153031 148625 4 4451574219 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_17 : entry false policyL457k15h15 15 15 148625 145281 4 4451551529 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_18 : entry false policyL457k15h15 15 15 145281 142899 4 4451534081 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_19 : entry false policyL457k15h15 15 15 142899 140662 4 4451521531 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_20 : entry false policyL457k15h15 15 15 140662 138699 4 4451509649 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_21 : entry false policyL457k15h15 15 15 138699 136891 4 4451499145 0 125000 = true := by
  decide +kernel

private theorem partL457k15h15_23 : entry false policyL457k15h15 15 15 136891 125149 4 4251489203 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_24 : entry false policyL457k15h15 15 15 125149 115368 4 4251424309 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_25 : entry false policyL457k15h15 15 15 115368 103699 4 4451368087 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_26 : entry false policyL457k15h15 15 15 103699 94425 4 4473297567 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_27 : entry false policyL457k15h15 15 15 94425 87715 4 4273238421 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_28 : entry false policyL457k15h15 15 15 87715 82405 4 4273193943 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_29 : entry false policyL457k15h15 15 15 82405 78852 5 4273157525 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_30 : entry false policyL457k15h15 15 15 78852 76064 5 4273132497 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_31 : entry false policyL457k15h15 15 15 76064 73725 5 4273112463 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_32 : entry false policyL457k15h15 15 15 73725 71924 5 4273095367 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_33 : entry false policyL457k15h15 15 15 71924 70146 5 4273082021 0 62500 = true := by
  decide +kernel

private theorem partL457k15h15_35 : entry false policyL457k15h15 15 15 70146 65825 5 4293068697 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_36 : entry false policyL457k15h15 15 15 65825 62304 5 4293035549 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_37 : entry false policyL457k15h15 15 15 62304 59663 5 4295007727 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_38 : entry false policyL457k15h15 15 15 59663 57553 5 4292986335 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_39 : entry false policyL457k15h15 15 15 57553 55552 4 807947772556 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_40 : entry false policyL457k15h15 15 15 55552 52414 4 816579764358 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_41 : entry false policyL457k15h15 15 15 52414 47564 4 830197750962 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_42 : entry false policyL457k15h15 15 15 47564 39917 4 851449728816 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_43 : entry false policyL457k15h15 15 15 39917 27749 4 885469689638 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_44 : entry false policyL457k15h15 15 15 27749 5236 4 671322 0 31250 = true := by
  decide +kernel

private theorem partL457k15h15_45 : entry false policyL457k15h15 15 15 5236 0 2 294442 0 31250 = true := by
  decide +kernel

private theorem chainL457k15h15_41 : ChainAt false policyL457k15h15 15 15 52414 0 31250 :=
  ChainAt.cons partL457k15h15_41 (ChainAt.cons partL457k15h15_42 (ChainAt.cons partL457k15h15_43 (ChainAt.cons partL457k15h15_44 (ChainAt.endAt partL457k15h15_45))))

private theorem partL457k15h15_46 : entry false policyL457k15h15 15 15 70146 64147 5 4495008075 31250 62500 = true := by
  decide +kernel

private theorem partL457k15h15_47 : entry false policyL457k15h15 15 15 64147 59517 5 4494955319 31250 62500 = true := by
  decide +kernel

private theorem partL457k15h15_48 : entry false policyL457k15h15 15 15 59517 55860 5 4494912341 31250 62500 = true := by
  decide +kernel

private theorem partL457k15h15_49 : entry false policyL457k15h15 15 15 55860 53090 5 4494876773 31250 62500 = true := by
  decide +kernel

private theorem partL457k15h15_50 : entry false policyL457k15h15 15 15 53090 49832 4 707127551380 31250 62500 = true := by
  decide +kernel

private theorem partL457k15h15_51 : entry false policyL457k15h15 15 15 49832 44681 4 721071531012 31250 62500 = true := by
  decide +kernel

private theorem partL457k15h15_52 : entry false policyL457k15h15 15 15 44681 36652 4 743333495524 31250 62500 = true := by
  decide +kernel

private theorem partL457k15h15_53 : entry false policyL457k15h15 15 15 36652 21200 4 650886 31250 62500 = true := by
  decide +kernel

private theorem partL457k15h15_54 : entry false policyL457k15h15 15 15 21200 0 3 372634 31250 62500 = true := by
  decide +kernel

private theorem chainL457k15h15_52 : ChainAt false policyL457k15h15 15 15 44681 31250 62500 :=
  ChainAt.cons partL457k15h15_52 (ChainAt.cons partL457k15h15_53 (ChainAt.endAt partL457k15h15_54))

private theorem chainL457k15h15_34 : ChainAt false policyL457k15h15 15 15 70146 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL457k15h15_35 (ChainAt.cons partL457k15h15_36 (ChainAt.cons partL457k15h15_37 (ChainAt.cons partL457k15h15_38 (ChainAt.cons partL457k15h15_39 (ChainAt.cons partL457k15h15_40 (chainL457k15h15_41))))))) (ChainAt.cons partL457k15h15_46 (ChainAt.cons partL457k15h15_47 (ChainAt.cons partL457k15h15_48 (ChainAt.cons partL457k15h15_49 (ChainAt.cons partL457k15h15_50 (ChainAt.cons partL457k15h15_51 (chainL457k15h15_52)))))))

private theorem chainL457k15h15_27 : ChainAt false policyL457k15h15 15 15 94425 0 62500 :=
  ChainAt.cons partL457k15h15_27 (ChainAt.cons partL457k15h15_28 (ChainAt.cons partL457k15h15_29 (ChainAt.cons partL457k15h15_30 (ChainAt.cons partL457k15h15_31 (ChainAt.cons partL457k15h15_32 (ChainAt.cons partL457k15h15_33 (chainL457k15h15_34)))))))

private theorem partL457k15h15_55 : entry false policyL457k15h15 15 15 136891 118853 4 4451440545 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_56 : entry false policyL457k15h15 15 15 118853 104212 4 4653325147 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_57 : entry false policyL457k15h15 15 15 104212 92928 4 4673222339 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_58 : entry false policyL457k15h15 15 15 92928 84756 4 4673135909 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_59 : entry false policyL457k15h15 15 15 84756 79066 4 4473068135 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_60 : entry false policyL457k15h15 15 15 79066 74299 5 4673018235 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_61 : entry false policyL457k15h15 15 15 74299 70580 5 4672973965 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_62 : entry false policyL457k15h15 15 15 70580 67562 5 4674937735 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_63 : entry false policyL457k15h15 15 15 67562 64583 5 4694907105 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_64 : entry false policyL457k15h15 15 15 64583 62391 5 4694875609 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_65 : entry false policyL457k15h15 15 15 62391 60527 5 4694851551 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_66 : entry false policyL457k15h15 15 15 60527 59128 5 4694830439 62500 125000 = true := by
  decide +kernel

private theorem partL457k15h15_68 : entry false policyL457k15h15 15 15 59128 53300 5 4494813961 62500 93750 = true := by
  decide +kernel

private theorem partL457k15h15_69 : entry false policyL457k15h15 15 15 53300 48799 5 4494741477 62500 93750 = true := by
  decide +kernel

private theorem partL457k15h15_70 : entry false policyL457k15h15 15 15 48799 43217 4 674436 62500 93750 = true := by
  decide +kernel

private theorem partL457k15h15_71 : entry false policyL457k15h15 15 15 43217 31852 4 585080 62500 93750 = true := by
  decide +kernel

private theorem partL457k15h15_72 : entry false policyL457k15h15 15 15 31852 5682 4 679912968838 62500 93750 = true := by
  decide +kernel

private theorem chainL457k15h15_73 : ChainAt false policyL457k15h15 15 15 5682 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 5682) < 62500)

private theorem partL457k15h15_74 : entry false policyL457k15h15 15 15 59128 51164 5 4694678033 93750 125000 = true := by
  decide +kernel

private theorem partL457k15h15_75 : entry false policyL457k15h15 15 15 51164 41112 5 4694519345 93750 125000 = true := by
  decide +kernel

private theorem chainL457k15h15_76 : ChainAt false policyL457k15h15 15 15 41112 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 41112) < 93750)

private theorem chainL457k15h15_67 : ChainAt false policyL457k15h15 15 15 59128 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL457k15h15_68 (ChainAt.cons partL457k15h15_69 (ChainAt.cons partL457k15h15_70 (ChainAt.cons partL457k15h15_71 (ChainAt.cons partL457k15h15_72 (chainL457k15h15_73)))))) (ChainAt.cons partL457k15h15_74 (ChainAt.cons partL457k15h15_75 (chainL457k15h15_76)))

private theorem chainL457k15h15_59 : ChainAt false policyL457k15h15 15 15 84756 62500 125000 :=
  ChainAt.cons partL457k15h15_59 (ChainAt.cons partL457k15h15_60 (ChainAt.cons partL457k15h15_61 (ChainAt.cons partL457k15h15_62 (ChainAt.cons partL457k15h15_63 (ChainAt.cons partL457k15h15_64 (ChainAt.cons partL457k15h15_65 (ChainAt.cons partL457k15h15_66 (chainL457k15h15_67))))))))

private theorem chainL457k15h15_22 : ChainAt false policyL457k15h15 15 15 136891 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL457k15h15_23 (ChainAt.cons partL457k15h15_24 (ChainAt.cons partL457k15h15_25 (ChainAt.cons partL457k15h15_26 (chainL457k15h15_27))))) (ChainAt.cons partL457k15h15_55 (ChainAt.cons partL457k15h15_56 (ChainAt.cons partL457k15h15_57 (ChainAt.cons partL457k15h15_58 (chainL457k15h15_59)))))

private theorem chainL457k15h15_13 : ChainAt false policyL457k15h15 15 15 171010 0 125000 :=
  ChainAt.cons partL457k15h15_13 (ChainAt.cons partL457k15h15_14 (ChainAt.cons partL457k15h15_15 (ChainAt.cons partL457k15h15_16 (ChainAt.cons partL457k15h15_17 (ChainAt.cons partL457k15h15_18 (ChainAt.cons partL457k15h15_19 (ChainAt.cons partL457k15h15_20 (ChainAt.cons partL457k15h15_21 (chainL457k15h15_22)))))))))

private theorem partL457k15h15_77 : entry false policyL457k15h15 15 15 199806 182381 4 5051763181 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_78 : entry false policyL457k15h15 15 15 182381 167566 4 4651666989 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_79 : entry false policyL457k15h15 15 15 167566 154840 4 4651580089 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_80 : entry false policyL457k15h15 15 15 154840 144402 4 4451500395 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_81 : entry false policyL457k15h15 15 15 144402 129788 4 4651431373 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_82 : entry false policyL457k15h15 15 15 129788 116813 4 4653326945 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_83 : entry false policyL457k15h15 15 15 116813 106600 4 4853225001 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_84 : entry false policyL457k15h15 15 15 106600 98473 4 4853136267 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_85 : entry false policyL457k15h15 15 15 98473 90242 4 4875058667 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_86 : entry false policyL457k15h15 15 15 90242 82642 4 4672971273 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_87 : entry false policyL457k15h15 15 15 82642 73880 5 4674879975 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_88 : entry false policyL457k15h15 15 15 73880 62630 5 4874754427 125000 250000 = true := by
  decide +kernel

private theorem partL457k15h15_89 : entry false policyL457k15h15 15 15 62630 46826 5 4896514023 125000 250000 = true := by
  decide +kernel

private theorem chainL457k15h15_90 : ChainAt false policyL457k15h15 15 15 46826 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 46826) < 125000)

private theorem chainL457k15h15_80 : ChainAt false policyL457k15h15 15 15 154840 125000 250000 :=
  ChainAt.cons partL457k15h15_80 (ChainAt.cons partL457k15h15_81 (ChainAt.cons partL457k15h15_82 (ChainAt.cons partL457k15h15_83 (ChainAt.cons partL457k15h15_84 (ChainAt.cons partL457k15h15_85 (ChainAt.cons partL457k15h15_86 (ChainAt.cons partL457k15h15_87 (ChainAt.cons partL457k15h15_88 (ChainAt.cons partL457k15h15_89 (chainL457k15h15_90))))))))))

private theorem chainL457k15h15_9 : ChainAt false policyL457k15h15 15 15 199806 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL457k15h15_10 (ChainAt.cons partL457k15h15_11 (ChainAt.cons partL457k15h15_12 (chainL457k15h15_13)))) (ChainAt.cons partL457k15h15_77 (ChainAt.cons partL457k15h15_78 (ChainAt.cons partL457k15h15_79 (chainL457k15h15_80))))

private theorem partL457k15h15_91 : entry false policyL457k15h15 15 15 245183 218608 3 1979087 250000 500000 = true := by
  decide +kernel

private theorem partL457k15h15_92 : entry false policyL457k15h15 15 15 218608 199197 3 5451832469 250000 500000 = true := by
  decide +kernel

private theorem partL457k15h15_93 : entry false policyL457k15h15 15 15 199197 186511 4 5251709065 250000 500000 = true := by
  decide +kernel

private theorem partL457k15h15_94 : entry false policyL457k15h15 15 15 186511 179844 4 5251621187 250000 500000 = true := by
  decide +kernel

private theorem partL457k15h15_95 : entry false policyL457k15h15 15 15 179844 168363 4 5051571891 250000 500000 = true := by
  decide +kernel

private theorem partL457k15h15_96 : entry false policyL457k15h15 15 15 168363 148432 4 4851481349 250000 500000 = true := by
  decide +kernel

private theorem partL457k15h15_97 : entry false policyL457k15h15 15 15 148432 132511 4 1295515 250000 500000 = true := by
  decide +kernel

private theorem partL457k15h15_98 : entry false policyL457k15h15 15 15 132511 113912 4 1113423 250000 500000 = true := by
  decide +kernel

private theorem partL457k15h15_99 : entry false policyL457k15h15 15 15 113912 91108 4 774431 250000 500000 = true := by
  decide +kernel

private theorem chainL457k15h15_100 : ChainAt false policyL457k15h15 15 15 91108 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 91108) < 250000)

private theorem chainL457k15h15_2 : ChainAt false policyL457k15h15 15 15 245183 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL457k15h15_3 (ChainAt.cons partL457k15h15_4 (ChainAt.cons partL457k15h15_5 (ChainAt.cons partL457k15h15_6 (ChainAt.cons partL457k15h15_7 (ChainAt.cons partL457k15h15_8 (chainL457k15h15_9))))))) (ChainAt.cons partL457k15h15_91 (ChainAt.cons partL457k15h15_92 (ChainAt.cons partL457k15h15_93 (ChainAt.cons partL457k15h15_94 (ChainAt.cons partL457k15h15_95 (ChainAt.cons partL457k15h15_96 (ChainAt.cons partL457k15h15_97 (ChainAt.cons partL457k15h15_98 (ChainAt.cons partL457k15h15_99 (chainL457k15h15_100))))))))))

private theorem partL457k15h15_101 : entry false policyL457k15h15 15 15 254000 223700 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL457k15h15_102 : entry false policyL457k15h15 15 15 223700 184479 4 1766053 500000 1000000 = true := by
  decide +kernel

private theorem chainL457k15h15_103 : ChainAt false policyL457k15h15 15 15 184479 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 184479) < 500000)

private theorem chainL457k15h15_0 : ChainAt false policyL457k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL457k15h15_1 (chainL457k15h15_2)) (ChainAt.cons partL457k15h15_101 (ChainAt.cons partL457k15h15_102 (chainL457k15h15_103)))

private theorem coverL457k15h15 : Covers false policyL457k15h15 15 15 :=
  chainL457k15h15_0

theorem rangeL457k15h15 : Section 457 462 15 15 :=
  section_of (N:=457) (M:=462) (k:=15) (H:=15) (p:=11816) (u:=103070) (P:=32997) coverL457k15h15 tollL457k15h15 gainL457k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
