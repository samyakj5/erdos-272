module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 425 to 449, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL425k11h11 : Mid.Policy := ⟨425, 449, 39, 11, 10543, 97060, false⟩

private theorem gainL425k11h11 : WorstPoint.Gram.checkGain true 10 21315 425 25 = true := by
  decide +kernel

private theorem tollL425k11h11 : WorstPoint.crestToll policyL425k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL425k11h11_1 : entry false policyL425k11h11 11 11 254000 239050 2 1999 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_2 : entry false policyL425k11h11 11 11 239050 234660 2 1960711 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_3 : entry false policyL425k11h11 11 11 234660 232731 2 1942671 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_5 : entry false policyL425k11h11 11 11 232731 218022 2 1934691 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_6 : entry false policyL425k11h11 11 11 218022 211998 2 1872715 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_7 : entry false policyL425k11h11 11 11 211998 208716 2 1846731 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_9 : entry false policyL425k11h11 11 11 208716 198998 2 1832419 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_10 : entry false policyL425k11h11 11 11 198998 193120 2 1789369 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_11 : entry false policyL425k11h11 11 11 193120 189489 2 4447767265 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_12 : entry false policyL425k11h11 11 11 189489 186001 2 4447750661 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_13 : entry false policyL425k11h11 11 11 186001 181633 2 4447734561 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_14 : entry false policyL425k11h11 11 11 181633 175188 2 4447714185 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_15 : entry false policyL425k11h11 11 11 175188 167454 2 4447683667 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_16 : entry false policyL425k11h11 11 11 167454 159328 2 4447646293 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_17 : entry false policyL425k11h11 11 11 159328 149978 2 4449606087 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_18 : entry false policyL425k11h11 11 11 149978 141125 2 4449558529 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_19 : entry false policyL425k11h11 11 11 141125 132147 2 4449512115 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_20 : entry false policyL425k11h11 11 11 132147 126119 2 4249463331 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_21 : entry false policyL425k11h11 11 11 126119 121906 2 4249429779 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_22 : entry false policyL425k11h11 11 11 121906 112859 2 4249405851 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_23 : entry false policyL425k11h11 11 11 112859 103336 2 4049352829 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_24 : entry false policyL425k11h11 11 11 103336 96854 2 3849294687 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_25 : entry false policyL425k11h11 11 11 96854 90449 3 4049253905 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_26 : entry false policyL425k11h11 11 11 90449 84412 3 4049212039 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_27 : entry false policyL425k11h11 11 11 84412 78928 3 4051171201 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_28 : entry false policyL425k11h11 11 11 78928 74237 3 4051132817 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_29 : entry false policyL425k11h11 11 11 74237 70745 3 4251099111 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_30 : entry false policyL425k11h11 11 11 70745 67808 3 4251073169 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_31 : entry false policyL425k11h11 11 11 67808 65556 3 4251050851 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_32 : entry false policyL425k11h11 11 11 65556 63822 3 4251033409 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_33 : entry false policyL425k11h11 11 11 63822 62787 3 4251019773 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_34 : entry false policyL425k11h11 11 11 62787 61812 3 4251011545 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_35 : entry false policyL425k11h11 11 11 61812 60668 3 4251003733 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_37 : entry false policyL425k11h11 11 11 60668 51614 3 3870994107 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_38 : entry false policyL425k11h11 11 11 51614 44435 3 3870917621 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_39 : entry false policyL425k11h11 11 11 44435 39337 3 3870852057 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_40 : entry false policyL425k11h11 11 11 39337 35914 3 3670802015 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_41 : entry false policyL425k11h11 11 11 35914 33139 3 3670766711 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_42 : entry false policyL425k11h11 11 11 33139 31328 3 3670736837 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_43 : entry false policyL425k11h11 11 11 31328 30177 3 3670716661 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_44 : entry false policyL425k11h11 11 11 30177 29230 3 3670703533 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_46 : entry false policyL425k11h11 11 11 29230 23921 3 3472692345 0 30139 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_47 : entry false policyL425k11h11 11 11 23921 20037 3 3270626929 0 30139 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_48 : entry false policyL425k11h11 11 11 20037 17421 3 3270574481 0 30139 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_49 : entry false policyL425k11h11 11 11 17421 15779 3 3270536227 0 30139 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_50 : entry false policyL425k11h11 11 11 15779 14654 3 3270510729 0 30139 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_52 : entry false policyL425k11h11 11 11 14654 11122 3 3070492287 0 14876 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_53 : entry false policyL425k11h11 11 11 11122 9206 3 3070429915 0 14876 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_54 : entry false policyL425k11h11 11 11 9206 4444 3 496000992389288 0 14876 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_55 : entry false policyL425k11h11 11 11 4444 0 2 271654 0 14876 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_56 : entry false policyL425k11h11 11 11 14654 11235 4 3270379113 14876 30139 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_57 : entry false policyL425k11h11 11 11 11235 735 3 283022 14876 30139 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k11h11_58 : ChainAt false policyL425k11h11 11 11 735 14876 30139 :=
  ChainAt.close (by decide +kernel : min 30139 (Maple.exteriorCost 735) < 14876)

private theorem chainL425k11h11_51 : ChainAt false policyL425k11h11 11 11 14654 0 30139 :=
  ChainAt.split (mid:=14876) (ChainAt.cons partL425k11h11_52 (ChainAt.cons partL425k11h11_53 (ChainAt.cons partL425k11h11_54 (ChainAt.endAt partL425k11h11_55)))) (ChainAt.cons partL425k11h11_56 (ChainAt.cons partL425k11h11_57 (chainL425k11h11_58)))

private theorem partL425k11h11_59 : entry false policyL425k11h11 11 11 29230 23588 3 3672548745 30139 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_60 : entry false policyL425k11h11 11 11 23588 16956 3 3472442823 30139 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_61 : entry false policyL425k11h11 11 11 16956 5075 4 3672252847 30139 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k11h11_62 : ChainAt false policyL425k11h11 11 11 5075 30139 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 5075) < 30139)

private theorem chainL425k11h11_45 : ChainAt false policyL425k11h11 11 11 29230 0 62500 :=
  ChainAt.split (mid:=30139) (ChainAt.cons partL425k11h11_46 (ChainAt.cons partL425k11h11_47 (ChainAt.cons partL425k11h11_48 (ChainAt.cons partL425k11h11_49 (ChainAt.cons partL425k11h11_50 (chainL425k11h11_51)))))) (ChainAt.cons partL425k11h11_59 (ChainAt.cons partL425k11h11_60 (ChainAt.cons partL425k11h11_61 (chainL425k11h11_62))))

private theorem chainL425k11h11_41 : ChainAt false policyL425k11h11 11 11 35914 0 62500 :=
  ChainAt.cons partL425k11h11_41 (ChainAt.cons partL425k11h11_42 (ChainAt.cons partL425k11h11_43 (ChainAt.cons partL425k11h11_44 (chainL425k11h11_45))))

private theorem partL425k11h11_63 : entry false policyL425k11h11 11 11 60668 51742 3 4470831833 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_64 : entry false policyL425k11h11 11 11 51742 42322 3 4472720561 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_65 : entry false policyL425k11h11 11 11 42322 31217 3 4072573137 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_66 : entry false policyL425k11h11 11 11 31217 15637 4 3872256743 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k11h11_67 : ChainAt false policyL425k11h11 11 11 15637 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 15637) < 62500)

private theorem chainL425k11h11_36 : ChainAt false policyL425k11h11 11 11 60668 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL425k11h11_37 (ChainAt.cons partL425k11h11_38 (ChainAt.cons partL425k11h11_39 (ChainAt.cons partL425k11h11_40 (chainL425k11h11_41))))) (ChainAt.cons partL425k11h11_63 (ChainAt.cons partL425k11h11_64 (ChainAt.cons partL425k11h11_65 (ChainAt.cons partL425k11h11_66 (chainL425k11h11_67)))))

private theorem chainL425k11h11_27 : ChainAt false policyL425k11h11 11 11 84412 0 125000 :=
  ChainAt.cons partL425k11h11_27 (ChainAt.cons partL425k11h11_28 (ChainAt.cons partL425k11h11_29 (ChainAt.cons partL425k11h11_30 (ChainAt.cons partL425k11h11_31 (ChainAt.cons partL425k11h11_32 (ChainAt.cons partL425k11h11_33 (ChainAt.cons partL425k11h11_34 (ChainAt.cons partL425k11h11_35 (chainL425k11h11_36)))))))))

private theorem chainL425k11h11_13 : ChainAt false policyL425k11h11 11 11 186001 0 125000 :=
  ChainAt.cons partL425k11h11_13 (ChainAt.cons partL425k11h11_14 (ChainAt.cons partL425k11h11_15 (ChainAt.cons partL425k11h11_16 (ChainAt.cons partL425k11h11_17 (ChainAt.cons partL425k11h11_18 (ChainAt.cons partL425k11h11_19 (ChainAt.cons partL425k11h11_20 (ChainAt.cons partL425k11h11_21 (ChainAt.cons partL425k11h11_22 (ChainAt.cons partL425k11h11_23 (ChainAt.cons partL425k11h11_24 (ChainAt.cons partL425k11h11_25 (ChainAt.cons partL425k11h11_26 (chainL425k11h11_27))))))))))))))

private theorem partL425k11h11_68 : entry false policyL425k11h11 11 11 208716 198166 2 1804827 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_69 : entry false policyL425k11h11 11 11 198166 192836 2 1749377 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_70 : entry false policyL425k11h11 11 11 192836 190469 2 1720565 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_71 : entry false policyL425k11h11 11 11 190469 187612 2 4447712033 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_72 : entry false policyL425k11h11 11 11 187612 184754 2 4447696213 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_73 : entry false policyL425k11h11 11 11 184754 179161 2 4447680209 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_74 : entry false policyL425k11h11 11 11 179161 174171 2 4447648359 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_75 : entry false policyL425k11h11 11 11 174171 167896 2 4447619315 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_76 : entry false policyL425k11h11 11 11 167896 161061 2 4449581885 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_77 : entry false policyL425k11h11 11 11 161061 153645 2 4449539871 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_78 : entry false policyL425k11h11 11 11 153645 142394 2 4449492665 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_79 : entry false policyL425k11h11 11 11 142394 126183 2 4449417381 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_80 : entry false policyL425k11h11 11 11 126183 113421 2 4449299367 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_81 : entry false policyL425k11h11 11 11 113421 102502 3 4451196061 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_82 : entry false policyL425k11h11 11 11 102502 89382 3 4451097623 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_83 : entry false policyL425k11h11 11 11 89382 74878 3 4450961315 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_84 : entry false policyL425k11h11 11 11 74878 59970 3 4452769893 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_85 : entry false policyL425k11h11 11 11 59970 37339 3 4474407867 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k11h11_86 : ChainAt false policyL425k11h11 11 11 37339 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 37339) < 125000)

private theorem chainL425k11h11_72 : ChainAt false policyL425k11h11 11 11 187612 125000 250000 :=
  ChainAt.cons partL425k11h11_72 (ChainAt.cons partL425k11h11_73 (ChainAt.cons partL425k11h11_74 (ChainAt.cons partL425k11h11_75 (ChainAt.cons partL425k11h11_76 (ChainAt.cons partL425k11h11_77 (ChainAt.cons partL425k11h11_78 (ChainAt.cons partL425k11h11_79 (ChainAt.cons partL425k11h11_80 (ChainAt.cons partL425k11h11_81 (ChainAt.cons partL425k11h11_82 (ChainAt.cons partL425k11h11_83 (ChainAt.cons partL425k11h11_84 (ChainAt.cons partL425k11h11_85 (chainL425k11h11_86))))))))))))))

private theorem chainL425k11h11_8 : ChainAt false policyL425k11h11 11 11 208716 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL425k11h11_9 (ChainAt.cons partL425k11h11_10 (ChainAt.cons partL425k11h11_11 (ChainAt.cons partL425k11h11_12 (chainL425k11h11_13))))) (ChainAt.cons partL425k11h11_68 (ChainAt.cons partL425k11h11_69 (ChainAt.cons partL425k11h11_70 (ChainAt.cons partL425k11h11_71 (chainL425k11h11_72)))))

private theorem partL425k11h11_87 : entry false policyL425k11h11 11 11 232731 207708 2 1909885 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_88 : entry false policyL425k11h11 11 11 207708 203029 2 1759325 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_89 : entry false policyL425k11h11 11 11 203029 201317 2 1729119 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_91 : entry false policyL425k11h11 11 11 201317 192786 2 1717879 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_92 : entry false policyL425k11h11 11 11 192786 187221 2 1660241 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_93 : entry false policyL425k11h11 11 11 187221 183570 2 4449625485 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_94 : entry false policyL425k11h11 11 11 183570 177856 2 4449599001 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_95 : entry false policyL425k11h11 11 11 177856 167992 2 4449556205 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_96 : entry false policyL425k11h11 11 11 167992 153758 2 4449477887 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_97 : entry false policyL425k11h11 11 11 153758 136732 2 4449352141 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_98 : entry false policyL425k11h11 11 11 136732 113938 2 4451171051 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_99 : entry false policyL425k11h11 11 11 113938 91146 3 775201 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k11h11_100 : ChainAt false policyL425k11h11 11 11 91146 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 91146) < 250000)

private theorem chainL425k11h11_95 : ChainAt false policyL425k11h11 11 11 177856 250000 375000 :=
  ChainAt.cons partL425k11h11_95 (ChainAt.cons partL425k11h11_96 (ChainAt.cons partL425k11h11_97 (ChainAt.cons partL425k11h11_98 (ChainAt.cons partL425k11h11_99 (chainL425k11h11_100)))))

private theorem partL425k11h11_101 : entry false policyL425k11h11 11 11 201317 187914 2 1640199 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_102 : entry false policyL425k11h11 11 11 187914 172453 2 1509405 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_103 : entry false policyL425k11h11 11 11 172453 152312 2 1322231 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k11h11_104 : ChainAt false policyL425k11h11 11 11 152312 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 152312) < 375000)

private theorem chainL425k11h11_90 : ChainAt false policyL425k11h11 11 11 201317 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL425k11h11_91 (ChainAt.cons partL425k11h11_92 (ChainAt.cons partL425k11h11_93 (ChainAt.cons partL425k11h11_94 (chainL425k11h11_95))))) (ChainAt.cons partL425k11h11_101 (ChainAt.cons partL425k11h11_102 (ChainAt.cons partL425k11h11_103 (chainL425k11h11_104))))

private theorem chainL425k11h11_4 : ChainAt false policyL425k11h11 11 11 232731 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL425k11h11_5 (ChainAt.cons partL425k11h11_6 (ChainAt.cons partL425k11h11_7 (chainL425k11h11_8)))) (ChainAt.cons partL425k11h11_87 (ChainAt.cons partL425k11h11_88 (ChainAt.cons partL425k11h11_89 (chainL425k11h11_90))))

private theorem partL425k11h11_105 : entry false policyL425k11h11 11 11 254000 215943 2 1999 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL425k11h11_106 : entry false policyL425k11h11 11 11 215943 184776 2 1679605 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL425k11h11_107 : ChainAt false policyL425k11h11 11 11 184776 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 184776) < 500000)

private theorem chainL425k11h11_0 : ChainAt false policyL425k11h11 11 11 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL425k11h11_1 (ChainAt.cons partL425k11h11_2 (ChainAt.cons partL425k11h11_3 (chainL425k11h11_4)))) (ChainAt.cons partL425k11h11_105 (ChainAt.cons partL425k11h11_106 (chainL425k11h11_107)))

private theorem coverL425k11h11 : Covers false policyL425k11h11 11 11 :=
  chainL425k11h11_0

theorem rangeL425k11h11 : Section 425 449 11 11 :=
  section_of (N:=425) (M:=449) (k:=11) (H:=11) (p:=10543) (u:=97060) (P:=21315) coverL425k11h11 tollL425k11h11 gainL425k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
