module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 463 to 474, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL463k16h16 : Mid.Policy := ⟨463, 474, 36, 16, 12128, 104258, false⟩

private theorem gainL463k16h16 : WorstPoint.Gram.checkGain true 15 36069 463 12 = true := by
  decide +kernel

private theorem tollL463k16h16 : WorstPoint.crestToll policyL463k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL463k16h16_1 : entry false policyL463k16h16 16 16 254000 242338 4 6052006053 0 500000 = true := by
  decide +kernel

private theorem partL463k16h16_2 : entry false policyL463k16h16 16 16 242338 240111 4 5853979967 0 500000 = true := by
  decide +kernel

private theorem partL463k16h16_3 : entry false policyL463k16h16 16 16 240111 237591 4 5853970899 0 500000 = true := by
  decide +kernel

private theorem partL463k16h16_5 : entry false policyL463k16h16 16 16 237591 222083 4 5653960387 0 250000 = true := by
  decide +kernel

private theorem partL463k16h16_6 : entry false policyL463k16h16 16 16 222083 210571 4 5451895479 0 250000 = true := by
  decide +kernel

private theorem partL463k16h16_7 : entry false policyL463k16h16 16 16 210571 204780 4 5251845773 0 250000 = true := by
  decide +kernel

private theorem partL463k16h16_8 : entry false policyL463k16h16 16 16 204780 202063 4 5251820357 0 250000 = true := by
  decide +kernel

private theorem partL463k16h16_10 : entry false policyL463k16h16 16 16 202063 189955 4 5051808109 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_11 : entry false policyL463k16h16 16 16 189955 180694 4 4851753205 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_12 : entry false policyL463k16h16 16 16 180694 172091 4 4851710177 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_13 : entry false policyL463k16h16 16 16 172091 165756 4 4651669007 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_14 : entry false policyL463k16h16 16 16 165756 160244 4 4651638177 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_15 : entry false policyL463k16h16 16 16 160244 155850 4 4651610871 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_16 : entry false policyL463k16h16 16 16 155850 151978 4 4651588765 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_17 : entry false policyL463k16h16 16 16 151978 149756 4 4651569027 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_18 : entry false policyL463k16h16 16 16 149756 147877 4 4651557585 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_19 : entry false policyL463k16h16 16 16 147877 146162 4 4651547843 0 125000 = true := by
  decide +kernel

private theorem partL463k16h16_21 : entry false policyL463k16h16 16 16 146162 135768 4 4451538697 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_22 : entry false policyL463k16h16 16 16 135768 126978 4 4451483321 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_23 : entry false policyL463k16h16 16 16 126978 121458 4 4451434811 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_24 : entry false policyL463k16h16 16 16 121458 114935 4 4473403507 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_25 : entry false policyL463k16h16 16 16 114935 108841 4 4473365557 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_26 : entry false policyL463k16h16 16 16 108841 104158 4 4473329117 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_27 : entry false policyL463k16h16 16 16 104158 99905 5 4473300415 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_28 : entry false policyL463k16h16 16 16 99905 96245 5 4473273785 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_29 : entry false policyL463k16h16 16 16 96245 92869 5 4473250409 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_30 : entry false policyL463k16h16 16 16 92869 89964 5 4473228451 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_31 : entry false policyL463k16h16 16 16 89964 87040 5 4473209233 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_32 : entry false policyL463k16h16 16 16 87040 85107 5 4473189575 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_33 : entry false policyL463k16h16 16 16 85107 83501 5 4473176399 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_34 : entry false policyL463k16h16 16 16 83501 82077 5 4473165335 0 62500 = true := by
  decide +kernel

private theorem partL463k16h16_36 : entry false policyL463k16h16 16 16 82077 78912 5 4493155457 0 31250 = true := by
  decide +kernel

private theorem partL463k16h16_37 : entry false policyL463k16h16 16 16 78912 75516 4 713067841718 0 31250 = true := by
  decide +kernel

private theorem partL463k16h16_38 : entry false policyL463k16h16 16 16 75516 70595 4 727023831230 0 31250 = true := by
  decide +kernel

private theorem partL463k16h16_39 : entry false policyL463k16h16 16 16 70595 63281 4 747427815216 0 31250 = true := by
  decide +kernel

private theorem partL463k16h16_40 : entry false policyL463k16h16 16 16 63281 52719 4 778159789388 0 31250 = true := by
  decide +kernel

private theorem partL463k16h16_41 : entry false policyL463k16h16 16 16 52719 37623 4 823445746870 0 31250 = true := by
  decide +kernel

private theorem partL463k16h16_42 : entry false policyL463k16h16 16 16 37623 15992 4 890173671038 0 31250 = true := by
  decide +kernel

private theorem partL463k16h16_43 : entry false policyL463k16h16 16 16 15992 0 2 510838 0 31250 = true := by
  decide +kernel

private theorem chainL463k16h16_41 : ChainAt false policyL463k16h16 16 16 52719 0 31250 :=
  ChainAt.cons partL463k16h16_41 (ChainAt.cons partL463k16h16_42 (ChainAt.endAt partL463k16h16_43))

private theorem partL463k16h16_44 : entry false policyL463k16h16 16 16 82077 77038 5 4695105219 31250 62500 = true := by
  decide +kernel

private theorem partL463k16h16_45 : entry false policyL463k16h16 16 16 77038 73175 5 4695065431 31250 62500 = true := by
  decide +kernel

private theorem partL463k16h16_46 : entry false policyL463k16h16 16 16 73175 69382 4 618269647386 31250 62500 = true := by
  decide +kernel

private theorem partL463k16h16_47 : entry false policyL463k16h16 16 16 69382 64138 4 633773630798 31250 62500 = true := by
  decide +kernel

private theorem partL463k16h16_48 : entry false policyL463k16h16 16 16 64138 56839 4 655411606152 31250 62500 = true := by
  decide +kernel

private theorem partL463k16h16_49 : entry false policyL463k16h16 16 16 56839 46691 4 685941567892 31250 62500 = true := by
  decide +kernel

private theorem partL463k16h16_50 : entry false policyL463k16h16 16 16 46691 32539 4 729221504508 31250 62500 = true := by
  decide +kernel

private theorem partL463k16h16_51 : entry false policyL463k16h16 16 16 32539 8824 4 591458 31250 62500 = true := by
  decide +kernel

private theorem chainL463k16h16_52 : ChainAt false policyL463k16h16 16 16 8824 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 8824) < 31250)

private theorem chainL463k16h16_49 : ChainAt false policyL463k16h16 16 16 56839 31250 62500 :=
  ChainAt.cons partL463k16h16_49 (ChainAt.cons partL463k16h16_50 (ChainAt.cons partL463k16h16_51 (chainL463k16h16_52)))

private theorem chainL463k16h16_35 : ChainAt false policyL463k16h16 16 16 82077 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL463k16h16_36 (ChainAt.cons partL463k16h16_37 (ChainAt.cons partL463k16h16_38 (ChainAt.cons partL463k16h16_39 (ChainAt.cons partL463k16h16_40 (chainL463k16h16_41)))))) (ChainAt.cons partL463k16h16_44 (ChainAt.cons partL463k16h16_45 (ChainAt.cons partL463k16h16_46 (ChainAt.cons partL463k16h16_47 (ChainAt.cons partL463k16h16_48 (chainL463k16h16_49))))))

private theorem chainL463k16h16_27 : ChainAt false policyL463k16h16 16 16 104158 0 62500 :=
  ChainAt.cons partL463k16h16_27 (ChainAt.cons partL463k16h16_28 (ChainAt.cons partL463k16h16_29 (ChainAt.cons partL463k16h16_30 (ChainAt.cons partL463k16h16_31 (ChainAt.cons partL463k16h16_32 (ChainAt.cons partL463k16h16_33 (ChainAt.cons partL463k16h16_34 (chainL463k16h16_35))))))))

private theorem partL463k16h16_53 : entry false policyL463k16h16 16 16 146162 132562 4 4651496349 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_54 : entry false policyL463k16h16 16 16 132562 118631 4 4653413957 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_55 : entry false policyL463k16h16 16 16 118631 108960 4 4673323675 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_56 : entry false policyL463k16h16 16 16 108960 102255 5 4673256719 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_57 : entry false policyL463k16h16 16 16 102255 95950 5 4673207849 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_58 : entry false policyL463k16h16 16 16 95950 90584 5 4673159771 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_59 : entry false policyL463k16h16 16 16 90584 86006 5 4675117005 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_60 : entry false policyL463k16h16 16 16 86006 82510 5 4675078985 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_61 : entry false policyL463k16h16 16 16 82510 79984 5 4675048889 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_62 : entry false policyL463k16h16 16 16 79984 77843 5 4895026731 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_63 : entry false policyL463k16h16 16 16 77843 76191 5 4895007313 62500 125000 = true := by
  decide +kernel

private theorem partL463k16h16_65 : entry false policyL463k16h16 16 16 76191 71223 5 4694991831 62500 93750 = true := by
  decide +kernel

private theorem partL463k16h16_66 : entry false policyL463k16h16 16 16 71223 67764 5 4694944135 62500 93750 = true := by
  decide +kernel

private theorem partL463k16h16_67 : entry false policyL463k16h16 16 16 67764 64544 5 474827379326 62500 93750 = true := by
  decide +kernel

private theorem partL463k16h16_68 : entry false policyL463k16h16 16 16 64544 60068 5 487587358080 62500 93750 = true := by
  decide +kernel

private theorem partL463k16h16_69 : entry false policyL463k16h16 16 16 60068 53920 5 505461325906 62500 93750 = true := by
  decide +kernel

private theorem partL463k16h16_70 : entry false policyL463k16h16 16 16 53920 45613 4 745098 62500 93750 = true := by
  decide +kernel

private theorem partL463k16h16_71 : entry false policyL463k16h16 16 16 45613 31877 4 625412 62500 93750 = true := by
  decide +kernel

private theorem partL463k16h16_72 : entry false policyL463k16h16 16 16 31877 2322 4 674326964506 62500 93750 = true := by
  decide +kernel

private theorem chainL463k16h16_73 : ChainAt false policyL463k16h16 16 16 2322 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 2322) < 62500)

private theorem partL463k16h16_74 : entry false policyL463k16h16 16 16 76191 69795 5 4694907275 93750 125000 = true := by
  decide +kernel

private theorem partL463k16h16_75 : entry false policyL463k16h16 16 16 69795 64738 5 4694831133 93750 125000 = true := by
  decide +kernel

private theorem partL463k16h16_76 : entry false policyL463k16h16 16 16 64738 60734 5 4694763733 93750 125000 = true := by
  decide +kernel

private theorem partL463k16h16_77 : entry false policyL463k16h16 16 16 60734 55629 5 699354 93750 125000 = true := by
  decide +kernel

private theorem partL463k16h16_78 : entry false policyL463k16h16 16 16 55629 46386 5 611094 93750 125000 = true := by
  decide +kernel

private theorem partL463k16h16_79 : entry false policyL463k16h16 16 16 46386 24706 5 445038802864 93750 125000 = true := by
  decide +kernel

private theorem chainL463k16h16_80 : ChainAt false policyL463k16h16 16 16 24706 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 24706) < 93750)

private theorem chainL463k16h16_64 : ChainAt false policyL463k16h16 16 16 76191 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL463k16h16_65 (ChainAt.cons partL463k16h16_66 (ChainAt.cons partL463k16h16_67 (ChainAt.cons partL463k16h16_68 (ChainAt.cons partL463k16h16_69 (ChainAt.cons partL463k16h16_70 (ChainAt.cons partL463k16h16_71 (ChainAt.cons partL463k16h16_72 (chainL463k16h16_73))))))))) (ChainAt.cons partL463k16h16_74 (ChainAt.cons partL463k16h16_75 (ChainAt.cons partL463k16h16_76 (ChainAt.cons partL463k16h16_77 (ChainAt.cons partL463k16h16_78 (ChainAt.cons partL463k16h16_79 (chainL463k16h16_80)))))))

private theorem chainL463k16h16_59 : ChainAt false policyL463k16h16 16 16 90584 62500 125000 :=
  ChainAt.cons partL463k16h16_59 (ChainAt.cons partL463k16h16_60 (ChainAt.cons partL463k16h16_61 (ChainAt.cons partL463k16h16_62 (ChainAt.cons partL463k16h16_63 (chainL463k16h16_64)))))

private theorem chainL463k16h16_20 : ChainAt false policyL463k16h16 16 16 146162 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL463k16h16_21 (ChainAt.cons partL463k16h16_22 (ChainAt.cons partL463k16h16_23 (ChainAt.cons partL463k16h16_24 (ChainAt.cons partL463k16h16_25 (ChainAt.cons partL463k16h16_26 (chainL463k16h16_27))))))) (ChainAt.cons partL463k16h16_53 (ChainAt.cons partL463k16h16_54 (ChainAt.cons partL463k16h16_55 (ChainAt.cons partL463k16h16_56 (ChainAt.cons partL463k16h16_57 (ChainAt.cons partL463k16h16_58 (chainL463k16h16_59)))))))

private theorem chainL463k16h16_13 : ChainAt false policyL463k16h16 16 16 172091 0 125000 :=
  ChainAt.cons partL463k16h16_13 (ChainAt.cons partL463k16h16_14 (ChainAt.cons partL463k16h16_15 (ChainAt.cons partL463k16h16_16 (ChainAt.cons partL463k16h16_17 (ChainAt.cons partL463k16h16_18 (ChainAt.cons partL463k16h16_19 (chainL463k16h16_20)))))))

private theorem partL463k16h16_81 : entry false policyL463k16h16 16 16 202063 183959 4 5251775345 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_82 : entry false policyL463k16h16 16 16 183959 169170 4 4851676131 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_83 : entry false policyL463k16h16 16 16 169170 157178 4 4851589973 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_84 : entry false policyL463k16h16 16 16 157178 147774 4 4651515577 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_85 : entry false policyL463k16h16 16 16 147774 135813 4 4853454377 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_86 : entry false policyL463k16h16 16 16 135813 124870 4 4853371389 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_87 : entry false policyL463k16h16 16 16 124870 116989 4 4853289621 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_88 : entry false policyL463k16h16 16 16 116989 111535 4 4853226459 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_89 : entry false policyL463k16h16 16 16 111535 108112 4 4853180213 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_90 : entry false policyL463k16h16 16 16 108112 105200 4 4873149981 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_91 : entry false policyL463k16h16 16 16 105200 102134 5 4873123413 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_92 : entry false policyL463k16h16 16 16 102134 98222 5 4875094529 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_93 : entry false policyL463k16h16 16 16 98222 94011 5 4875056149 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_94 : entry false policyL463k16h16 16 16 94011 89367 5 4875012655 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_95 : entry false policyL463k16h16 16 16 89367 83769 5 4874961569 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_96 : entry false policyL463k16h16 16 16 83769 77905 5 4874894545 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_97 : entry false policyL463k16h16 16 16 77905 71342 5 4894815755 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_98 : entry false policyL463k16h16 16 16 71342 64249 5 4894711529 125000 250000 = true := by
  decide +kernel

private theorem partL463k16h16_99 : entry false policyL463k16h16 16 16 64249 55228 5 4696560503 125000 250000 = true := by
  decide +kernel

private theorem chainL463k16h16_100 : ChainAt false policyL463k16h16 16 16 55228 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55228) < 125000)

private theorem chainL463k16h16_98 : ChainAt false policyL463k16h16 16 16 71342 125000 250000 :=
  ChainAt.cons partL463k16h16_98 (ChainAt.cons partL463k16h16_99 (chainL463k16h16_100))

private theorem chainL463k16h16_84 : ChainAt false policyL463k16h16 16 16 157178 125000 250000 :=
  ChainAt.cons partL463k16h16_84 (ChainAt.cons partL463k16h16_85 (ChainAt.cons partL463k16h16_86 (ChainAt.cons partL463k16h16_87 (ChainAt.cons partL463k16h16_88 (ChainAt.cons partL463k16h16_89 (ChainAt.cons partL463k16h16_90 (ChainAt.cons partL463k16h16_91 (ChainAt.cons partL463k16h16_92 (ChainAt.cons partL463k16h16_93 (ChainAt.cons partL463k16h16_94 (ChainAt.cons partL463k16h16_95 (ChainAt.cons partL463k16h16_96 (ChainAt.cons partL463k16h16_97 (chainL463k16h16_98))))))))))))))

private theorem chainL463k16h16_9 : ChainAt false policyL463k16h16 16 16 202063 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL463k16h16_10 (ChainAt.cons partL463k16h16_11 (ChainAt.cons partL463k16h16_12 (chainL463k16h16_13)))) (ChainAt.cons partL463k16h16_81 (ChainAt.cons partL463k16h16_82 (ChainAt.cons partL463k16h16_83 (chainL463k16h16_84))))

private theorem partL463k16h16_101 : entry false policyL463k16h16 16 16 237591 215611 4 1937293 250000 500000 = true := by
  decide +kernel

private theorem partL463k16h16_102 : entry false policyL463k16h16 16 16 215611 198832 4 5653814409 250000 500000 = true := by
  decide +kernel

private theorem partL463k16h16_103 : entry false policyL463k16h16 16 16 198832 186494 4 5451706827 250000 500000 = true := by
  decide +kernel

private theorem partL463k16h16_104 : entry false policyL463k16h16 16 16 186494 179182 4 5251621065 250000 500000 = true := by
  decide +kernel

private theorem partL463k16h16_105 : entry false policyL463k16h16 16 16 179182 166614 4 5253567095 250000 500000 = true := by
  decide +kernel

private theorem partL463k16h16_106 : entry false policyL463k16h16 16 16 166614 147802 4 5053467041 250000 500000 = true := by
  decide +kernel

private theorem partL463k16h16_107 : entry false policyL463k16h16 16 16 147802 128411 4 5053294167 250000 500000 = true := by
  decide +kernel

private theorem partL463k16h16_108 : entry false policyL463k16h16 16 16 128411 113872 4 1056887 250000 500000 = true := by
  decide +kernel

private theorem partL463k16h16_109 : entry false policyL463k16h16 16 16 113872 90728 5 773241 250000 500000 = true := by
  decide +kernel

private theorem chainL463k16h16_110 : ChainAt false policyL463k16h16 16 16 90728 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 90728) < 250000)

private theorem chainL463k16h16_109 : ChainAt false policyL463k16h16 16 16 113872 250000 500000 :=
  ChainAt.cons partL463k16h16_109 (chainL463k16h16_110)

private theorem chainL463k16h16_4 : ChainAt false policyL463k16h16 16 16 237591 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL463k16h16_5 (ChainAt.cons partL463k16h16_6 (ChainAt.cons partL463k16h16_7 (ChainAt.cons partL463k16h16_8 (chainL463k16h16_9))))) (ChainAt.cons partL463k16h16_101 (ChainAt.cons partL463k16h16_102 (ChainAt.cons partL463k16h16_103 (ChainAt.cons partL463k16h16_104 (ChainAt.cons partL463k16h16_105 (ChainAt.cons partL463k16h16_106 (ChainAt.cons partL463k16h16_107 (ChainAt.cons partL463k16h16_108 (chainL463k16h16_109)))))))))

private theorem partL463k16h16_111 : entry false policyL463k16h16 16 16 254000 222578 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL463k16h16_112 : entry false policyL463k16h16 16 16 222578 184690 4 1754167 500000 1000000 = true := by
  decide +kernel

private theorem chainL463k16h16_113 : ChainAt false policyL463k16h16 16 16 184690 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 184690) < 500000)

private theorem chainL463k16h16_0 : ChainAt false policyL463k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL463k16h16_1 (ChainAt.cons partL463k16h16_2 (ChainAt.cons partL463k16h16_3 (chainL463k16h16_4)))) (ChainAt.cons partL463k16h16_111 (ChainAt.cons partL463k16h16_112 (chainL463k16h16_113)))

private theorem coverL463k16h16 : Covers false policyL463k16h16 16 16 :=
  chainL463k16h16_0

theorem rangeL463k16h16 : Section 463 474 16 16 :=
  section_of (N:=463) (M:=474) (k:=16) (H:=16) (p:=12128) (u:=104258) (P:=36069) coverL463k16h16 tollL463k16h16 gainL463k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
