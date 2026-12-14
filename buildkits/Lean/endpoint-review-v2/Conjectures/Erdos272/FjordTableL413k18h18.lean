module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 413 to 424, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL413k18h18 : Mid.Policy := ⟨413, 424, 39, 18, 14618, 109061, false⟩

private theorem gainL413k18h18 : WorstPoint.Gram.checkGain true 17 40563 413 12 = true := by
  decide +kernel

private theorem tollL413k18h18 : WorstPoint.crestToll policyL413k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL413k18h18_2 : entry false policyL413k18h18 18 18 254000 242969 5 6256006257 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_3 : entry false policyL413k18h18 18 18 242969 241148 5 6257982933 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_5 : entry false policyL413k18h18 18 18 241148 231758 5 6055975329 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_6 : entry false policyL413k18h18 18 18 231758 227069 5 5855936507 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_7 : entry false policyL413k18h18 18 18 227069 224447 5 5855916927 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_8 : entry false policyL413k18h18 18 18 224447 219118 5 6055906089 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_9 : entry false policyL413k18h18 18 18 219118 216068 5 5853883255 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_10 : entry false policyL413k18h18 18 18 216068 214415 5 5655869981 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_12 : entry false policyL413k18h18 18 18 214415 205632 5 5655862855 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_13 : entry false policyL413k18h18 18 18 205632 199848 5 18328205860006398 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_14 : entry false policyL413k18h18 18 18 199848 192117 5 17780223361998756 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_15 : entry false policyL413k18h18 18 18 192117 182637 5 17052246981988176 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_16 : entry false policyL413k18h18 18 18 182637 170902 5 16158276299974584 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_17 : entry false policyL413k18h18 18 18 170902 155534 5 15054313155956712 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_18 : entry false policyL413k18h18 18 18 155534 135738 5 13614362425931322 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_19 : entry false policyL413k18h18 18 18 135738 110778 4 12936482305948074 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_20 : entry false policyL413k18h18 18 18 110778 77088 5 9430513049839952 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_21 : entry false policyL413k18h18 18 18 77088 38316 5 6282634575743882 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_22 : entry false policyL413k18h18 18 18 38316 0 4 1994003988789974 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k18h18_13 : ChainAt false policyL413k18h18 18 18 205632 0 62500 :=
  ChainAt.cons partL413k18h18_13 (ChainAt.cons partL413k18h18_14 (ChainAt.cons partL413k18h18_15 (ChainAt.cons partL413k18h18_16 (ChainAt.cons partL413k18h18_17 (ChainAt.cons partL413k18h18_18 (ChainAt.cons partL413k18h18_19 (ChainAt.cons partL413k18h18_20 (ChainAt.cons partL413k18h18_21 (ChainAt.endAt partL413k18h18_22)))))))))

private theorem partL413k18h18_23 : entry false policyL413k18h18 18 18 214415 205107 5 5655852125 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_24 : entry false policyL413k18h18 18 18 205107 198598 5 5455807981 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_25 : entry false policyL413k18h18 18 18 198598 192741 5 16318032637787414 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_26 : entry false policyL413k18h18 18 18 192741 185024 5 15766031533758058 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_27 : entry false policyL413k18h18 18 18 185024 174816 5 15040044787733280 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_28 : entry false policyL413k18h18 18 18 174816 161124 5 14082075949712618 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_29 : entry false policyL413k18h18 18 18 161124 144851 5 12800118469682600 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_30 : entry false policyL413k18h18 18 18 144851 124272 5 11278170129642824 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_31 : entry false policyL413k18h18 18 18 124272 96760 5 9350237329584346 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_32 : entry false policyL413k18h18 18 18 96760 64795 5 6762330759485396 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_33 : entry false policyL413k18h18 18 18 64795 29218 5 3388006776876588 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k18h18_34 : ChainAt false policyL413k18h18 18 18 29218 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 29218) < 62500)

private theorem chainL413k18h18_24 : ChainAt false policyL413k18h18 18 18 205107 62500 125000 :=
  ChainAt.cons partL413k18h18_24 (ChainAt.cons partL413k18h18_25 (ChainAt.cons partL413k18h18_26 (ChainAt.cons partL413k18h18_27 (ChainAt.cons partL413k18h18_28 (ChainAt.cons partL413k18h18_29 (ChainAt.cons partL413k18h18_30 (ChainAt.cons partL413k18h18_31 (ChainAt.cons partL413k18h18_32 (ChainAt.cons partL413k18h18_33 (chainL413k18h18_34))))))))))

private theorem chainL413k18h18_11 : ChainAt false policyL413k18h18 18 18 214415 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL413k18h18_12 (chainL413k18h18_13)) (ChainAt.cons partL413k18h18_23 (chainL413k18h18_24))

private theorem partL413k18h18_35 : entry false policyL413k18h18 18 18 241148 227857 5 6257970313 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_36 : entry false policyL413k18h18 18 18 227857 216598 5 6457907123 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_37 : entry false policyL413k18h18 18 18 216598 210268 5 5855850845 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_38 : entry false policyL413k18h18 18 18 210268 208072 5 5855818671 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_39 : entry false policyL413k18h18 18 18 208072 206726 5 5855807353 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_41 : entry false policyL413k18h18 18 18 206726 198935 5 5655800175 125000 187500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_42 : entry false policyL413k18h18 18 18 198935 192201 5 15048030097768534 125000 187500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_43 : entry false policyL413k18h18 18 18 192201 184347 5 14426028853731520 125000 187500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_44 : entry false policyL413k18h18 18 18 184347 172736 5 13698027397687168 125000 187500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_45 : entry false policyL413k18h18 18 18 172736 158096 5 12618025237619016 125000 187500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_46 : entry false policyL413k18h18 18 18 158096 140896 5 11248022497528008 125000 187500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_47 : entry false policyL413k18h18 18 18 140896 116978 5 9632019265412168 125000 187500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_48 : entry false policyL413k18h18 18 18 116978 89234 5 7368037293251438 125000 187500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_49 : entry false policyL413k18h18 18 18 89234 58164 5 4564009128959740 125000 187500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k18h18_50 : ChainAt false policyL413k18h18 18 18 58164 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 58164) < 125000)

private theorem chainL413k18h18_43 : ChainAt false policyL413k18h18 18 18 192201 125000 187500 :=
  ChainAt.cons partL413k18h18_43 (ChainAt.cons partL413k18h18_44 (ChainAt.cons partL413k18h18_45 (ChainAt.cons partL413k18h18_46 (ChainAt.cons partL413k18h18_47 (ChainAt.cons partL413k18h18_48 (ChainAt.cons partL413k18h18_49 (chainL413k18h18_50)))))))

private theorem partL413k18h18_51 : entry false policyL413k18h18 18 18 206726 198363 5 5655781451 187500 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_52 : entry false policyL413k18h18 18 18 198363 190894 5 13570027141740580 187500 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_53 : entry false policyL413k18h18 18 18 190894 180722 5 12888025777694784 187500 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_54 : entry false policyL413k18h18 18 18 180722 168406 5 11956023913629768 187500 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_55 : entry false policyL413k18h18 18 18 168406 153952 5 10822021645546298 187500 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_56 : entry false policyL413k18h18 18 18 153952 134052 5 9486018973440132 187500 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_57 : entry false policyL413k18h18 18 18 134052 110864 5 7632015265273894 187500 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_58 : entry false policyL413k18h18 18 18 110864 83577 5 5342010685029120 187500 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k18h18_59 : ChainAt false policyL413k18h18 18 18 83577 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 83577) < 187500)

private theorem chainL413k18h18_53 : ChainAt false policyL413k18h18 18 18 190894 187500 250000 :=
  ChainAt.cons partL413k18h18_53 (ChainAt.cons partL413k18h18_54 (ChainAt.cons partL413k18h18_55 (ChainAt.cons partL413k18h18_56 (ChainAt.cons partL413k18h18_57 (ChainAt.cons partL413k18h18_58 (chainL413k18h18_59))))))

private theorem chainL413k18h18_40 : ChainAt false policyL413k18h18 18 18 206726 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL413k18h18_41 (ChainAt.cons partL413k18h18_42 (chainL413k18h18_43))) (ChainAt.cons partL413k18h18_51 (ChainAt.cons partL413k18h18_52 (chainL413k18h18_53)))

private theorem chainL413k18h18_4 : ChainAt false policyL413k18h18 18 18 241148 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL413k18h18_5 (ChainAt.cons partL413k18h18_6 (ChainAt.cons partL413k18h18_7 (ChainAt.cons partL413k18h18_8 (ChainAt.cons partL413k18h18_9 (ChainAt.cons partL413k18h18_10 (chainL413k18h18_11))))))) (ChainAt.cons partL413k18h18_35 (ChainAt.cons partL413k18h18_36 (ChainAt.cons partL413k18h18_37 (ChainAt.cons partL413k18h18_38 (ChainAt.cons partL413k18h18_39 (chainL413k18h18_40))))))

private theorem partL413k18h18_60 : entry false policyL413k18h18 18 18 254000 235241 5 1999 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_61 : entry false policyL413k18h18 18 18 235241 228590 5 6457930561 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_62 : entry false policyL413k18h18 18 18 228590 219820 5 6657892759 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_63 : entry false policyL413k18h18 18 18 219820 216271 5 6257840589 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_64 : entry false policyL413k18h18 18 18 216271 215291 5 6257819057 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_66 : entry false policyL413k18h18 18 18 215291 206948 5 6057812847 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_67 : entry false policyL413k18h18 18 18 206948 203154 5 5855760323 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_68 : entry false policyL413k18h18 18 18 203154 201535 5 5855735791 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_69 : entry false policyL413k18h18 18 18 201535 200556 5 11100022201730416 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_71 : entry false policyL413k18h18 18 18 200556 192286 5 12248024497725096 250000 312500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_72 : entry false policyL413k18h18 18 18 192286 180299 5 11510023021668282 250000 312500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_73 : entry false policyL413k18h18 18 18 180299 166055 5 10432020865580696 250000 312500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_74 : entry false policyL413k18h18 18 18 166055 146710 5 9146018293466450 250000 312500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_75 : entry false policyL413k18h18 18 18 146710 124718 5 7390014781285282 250000 312500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_76 : entry false policyL413k18h18 18 18 124718 94878 5 5626011253006094 250000 312500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k18h18_77 : ChainAt false policyL413k18h18 18 18 94878 250000 312500 :=
  ChainAt.close (by decide +kernel : min 312500 (Maple.exteriorCost 94878) < 250000)

private theorem chainL413k18h18_71 : ChainAt false policyL413k18h18 18 18 200556 250000 312500 :=
  ChainAt.cons partL413k18h18_71 (ChainAt.cons partL413k18h18_72 (ChainAt.cons partL413k18h18_73 (ChainAt.cons partL413k18h18_74 (ChainAt.cons partL413k18h18_75 (ChainAt.cons partL413k18h18_76 (chainL413k18h18_77))))))

private theorem partL413k18h18_78 : entry false policyL413k18h18 18 18 200556 186815 5 10684021369689266 312500 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_79 : entry false policyL413k18h18 18 18 186815 169927 5 9488018977577394 312500 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_80 : entry false policyL413k18h18 18 18 169927 149997 5 8014016029418692 312500 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_81 : entry false policyL413k18h18 18 18 149997 125149 5 6366012733175418 312500 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k18h18_82 : ChainAt false policyL413k18h18 18 18 125149 312500 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 125149) < 312500)

private theorem chainL413k18h18_78 : ChainAt false policyL413k18h18 18 18 200556 312500 375000 :=
  ChainAt.cons partL413k18h18_78 (ChainAt.cons partL413k18h18_79 (ChainAt.cons partL413k18h18_80 (ChainAt.cons partL413k18h18_81 (chainL413k18h18_82))))

private theorem chainL413k18h18_70 : ChainAt false policyL413k18h18 18 18 200556 250000 375000 :=
  ChainAt.split (mid:=312500) (chainL413k18h18_71) (chainL413k18h18_78)

private theorem partL413k18h18_83 : entry false policyL413k18h18 18 18 215291 201739 5 6057764629 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_84 : entry false policyL413k18h18 18 18 201739 191788 5 6057650059 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_85 : entry false policyL413k18h18 18 18 191788 178824 5 7300014601556724 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_86 : entry false policyL413k18h18 18 18 178824 161002 5 6848013697412760 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_87 : entry false policyL413k18h18 18 18 161002 131381 5 6294012589133494 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k18h18_88 : ChainAt false policyL413k18h18 18 18 131381 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 131381) < 375000)

private theorem chainL413k18h18_65 : ChainAt false policyL413k18h18 18 18 215291 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL413k18h18_66 (ChainAt.cons partL413k18h18_67 (ChainAt.cons partL413k18h18_68 (ChainAt.cons partL413k18h18_69 (chainL413k18h18_70))))) (ChainAt.cons partL413k18h18_83 (ChainAt.cons partL413k18h18_84 (ChainAt.cons partL413k18h18_85 (ChainAt.cons partL413k18h18_86 (ChainAt.cons partL413k18h18_87 (chainL413k18h18_88))))))

private theorem chainL413k18h18_1 : ChainAt false policyL413k18h18 18 18 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL413k18h18_2 (ChainAt.cons partL413k18h18_3 (chainL413k18h18_4))) (ChainAt.cons partL413k18h18_60 (ChainAt.cons partL413k18h18_61 (ChainAt.cons partL413k18h18_62 (ChainAt.cons partL413k18h18_63 (ChainAt.cons partL413k18h18_64 (chainL413k18h18_65))))))

private theorem partL413k18h18_89 : entry false policyL413k18h18 18 18 254000 236969 5 6656006657 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_90 : entry false policyL413k18h18 18 18 236969 215390 5 1894667 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_91 : entry false policyL413k18h18 18 18 215390 195151 5 1673013 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k18h18_92 : entry false policyL413k18h18 18 18 195151 166286 5 6260012521361140 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k18h18_93 : ChainAt false policyL413k18h18 18 18 166286 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166286) < 500000)

private theorem chainL413k18h18_0 : ChainAt false policyL413k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainL413k18h18_1) (ChainAt.cons partL413k18h18_89 (ChainAt.cons partL413k18h18_90 (ChainAt.cons partL413k18h18_91 (ChainAt.cons partL413k18h18_92 (chainL413k18h18_93)))))

private theorem coverL413k18h18 : Covers false policyL413k18h18 18 18 :=
  chainL413k18h18_0

theorem rangeL413k18h18 : Section 413 424 18 18 :=
  section_of (N:=413) (M:=424) (k:=18) (H:=18) (p:=14618) (u:=109061) (P:=40563) coverL413k18h18 tollL413k18h18 gainL413k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
