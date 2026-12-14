module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 407 to 412, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL407k11h11 : Mid.Policy := ⟨407, 412, 39, 11, 10588, 97937, false⟩

private theorem gainL407k11h11 : WorstPoint.Gram.checkGain true 10 21123 407 6 = true := by
  decide +kernel

private theorem tollL407k11h11 : WorstPoint.crestToll policyL407k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL407k11h11_1 : entry false policyL407k11h11 11 11 254000 239951 2 1999 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_2 : entry false policyL407k11h11 11 11 239951 236885 2 1964393 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_3 : entry false policyL407k11h11 11 11 236885 235137 2 1951835 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_5 : entry false policyL407k11h11 11 11 235137 221062 2 1944639 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_6 : entry false policyL407k11h11 11 11 221062 214835 2 1885691 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_7 : entry false policyL407k11h11 11 11 214835 211410 2 1859013 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_9 : entry false policyL407k11h11 11 11 211410 202149 2 1844175 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_10 : entry false policyL407k11h11 11 11 202149 197514 2 1803441 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_11 : entry false policyL407k11h11 11 11 197514 191579 2 4449787151 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_12 : entry false policyL407k11h11 11 11 191579 185850 2 4449760239 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_13 : entry false policyL407k11h11 11 11 185850 180784 2 4449733863 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_14 : entry false policyL407k11h11 11 11 180784 173800 2 4449710199 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_15 : entry false policyL407k11h11 11 11 173800 164677 2 4449677023 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_16 : entry false policyL407k11h11 11 11 164677 155094 2 4449632667 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_17 : entry false policyL407k11h11 11 11 155094 143856 2 4449584729 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_18 : entry false policyL407k11h11 11 11 143856 135390 2 4449526585 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_19 : entry false policyL407k11h11 11 11 135390 129461 2 4249481065 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_20 : entry false policyL407k11h11 11 11 129461 125201 2 4249448477 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_21 : entry false policyL407k11h11 11 11 125201 122752 2 4049424401 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_22 : entry false policyL407k11h11 11 11 122752 114195 2 4049410489 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_23 : entry false policyL407k11h11 11 11 114195 106782 2 4049360761 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_24 : entry false policyL407k11h11 11 11 106782 100089 3 3849315951 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_25 : entry false policyL407k11h11 11 11 100089 93359 3 4049274523 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_26 : entry false policyL407k11h11 11 11 93359 87039 3 4051231241 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_27 : entry false policyL407k11h11 11 11 87039 81335 3 4051189147 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_28 : entry false policyL407k11h11 11 11 81335 76766 3 4051149823 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_29 : entry false policyL407k11h11 11 11 76766 72498 3 4051117319 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_30 : entry false policyL407k11h11 11 11 72498 69864 3 4251086271 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_31 : entry false policyL407k11h11 11 11 69864 68344 3 4251066523 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_32 : entry false policyL407k11h11 11 11 68344 67048 3 4251054959 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_33 : entry false policyL407k11h11 11 11 67048 65737 3 4251044997 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_35 : entry false policyL407k11h11 11 11 65737 56834 3 3871034441 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_36 : entry false policyL407k11h11 11 11 56834 49850 3 3870962467 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_37 : entry false policyL407k11h11 11 11 49850 45180 3 3870901957 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_38 : entry false policyL407k11h11 11 11 45180 41714 3 3670858895 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_39 : entry false policyL407k11h11 11 11 41714 39065 3 3670825633 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_40 : entry false policyL407k11h11 11 11 39065 37530 3 3670799267 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_41 : entry false policyL407k11h11 11 11 37530 36488 3 3670783579 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_43 : entry false policyL407k11h11 11 11 36488 30937 3 3470772545 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_44 : entry false policyL407k11h11 11 11 30937 27549 3 3470712029 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_45 : entry false policyL407k11h11 11 11 27549 25220 3 3270672187 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_46 : entry false policyL407k11h11 11 11 25220 23452 3 3270643505 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_47 : entry false policyL407k11h11 11 11 23452 22302 3 3270620833 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_49 : entry false policyL407k11h11 11 11 22302 19205 3 3270605627 0 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_50 : entry false policyL407k11h11 11 11 19205 17275 3 3070562401 0 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_51 : entry false policyL407k11h11 11 11 17275 15641 3 3070533809 0 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_52 : entry false policyL407k11h11 11 11 15641 14700 3 3070508327 0 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_54 : entry false policyL407k11h11 11 11 14700 12247 3 3070493047 0 7812 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_55 : entry false policyL407k11h11 11 11 12247 6458 3 1151093547540062 0 7812 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_56 : entry false policyL407k11h11 11 11 6458 0 2 326448 0 7812 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL407k11h11_55 : ChainAt false policyL407k11h11 11 11 12247 0 7812 :=
  ChainAt.cons partL407k11h11_55 (ChainAt.endAt partL407k11h11_56)

private theorem partL407k11h11_57 : entry false policyL407k11h11 11 11 14700 11297 3 1179049511484828 7812 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_58 : entry false policyL407k11h11 11 11 11297 287 3 435065143429572 7812 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL407k11h11_59 : ChainAt false policyL407k11h11 11 11 287 7812 15625 :=
  ChainAt.close (by decide +kernel : min 15625 (Maple.exteriorCost 287) < 7812)

private theorem chainL407k11h11_58 : ChainAt false policyL407k11h11 11 11 11297 7812 15625 :=
  ChainAt.cons partL407k11h11_58 (chainL407k11h11_59)

private theorem chainL407k11h11_53 : ChainAt false policyL407k11h11 11 11 14700 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons partL407k11h11_54 (chainL407k11h11_55)) (ChainAt.cons partL407k11h11_57 (chainL407k11h11_58))

private theorem partL407k11h11_60 : entry false policyL407k11h11 11 11 22302 19935 3 3270522025 15625 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_61 : entry false policyL407k11h11 11 11 19935 18386 3 3270481039 15625 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_62 : entry false policyL407k11h11 11 11 18386 17395 3 3270452017 15625 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_64 : entry false policyL407k11h11 11 11 17395 15335 3 3070432129 15625 23437 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_65 : entry false policyL407k11h11 11 11 15335 9896 3 829014127397882 15625 23437 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_66 : entry false policyL407k11h11 11 11 9896 0 2 221488 15625 23437 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_67 : entry false policyL407k11h11 11 11 17395 11798 3 806972607328668 23437 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_68 : entry false policyL407k11h11 11 11 11798 0 2 1052299163072 23437 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL407k11h11_63 : ChainAt false policyL407k11h11 11 11 17395 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons partL407k11h11_64 (ChainAt.cons partL407k11h11_65 (ChainAt.endAt partL407k11h11_66))) (ChainAt.cons partL407k11h11_67 (ChainAt.endAt partL407k11h11_68))

private theorem chainL407k11h11_48 : ChainAt false policyL407k11h11 11 11 22302 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL407k11h11_49 (ChainAt.cons partL407k11h11_50 (ChainAt.cons partL407k11h11_51 (ChainAt.cons partL407k11h11_52 (chainL407k11h11_53))))) (ChainAt.cons partL407k11h11_60 (ChainAt.cons partL407k11h11_61 (ChainAt.cons partL407k11h11_62 (chainL407k11h11_63))))

private theorem partL407k11h11_69 : entry false policyL407k11h11 11 11 36488 31264 3 3672652305 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_70 : entry false policyL407k11h11 11 11 31264 27654 3 3672575287 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_71 : entry false policyL407k11h11 11 11 27654 24069 3 3672514311 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_72 : entry false policyL407k11h11 11 11 24069 20015 3 3472443815 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_73 : entry false policyL407k11h11 11 11 20015 13415 4 3472343273 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL407k11h11_74 : ChainAt false policyL407k11h11 11 11 13415 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 13415) < 31250)

private theorem chainL407k11h11_42 : ChainAt false policyL407k11h11 11 11 36488 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL407k11h11_43 (ChainAt.cons partL407k11h11_44 (ChainAt.cons partL407k11h11_45 (ChainAt.cons partL407k11h11_46 (ChainAt.cons partL407k11h11_47 (chainL407k11h11_48)))))) (ChainAt.cons partL407k11h11_69 (ChainAt.cons partL407k11h11_70 (ChainAt.cons partL407k11h11_71 (ChainAt.cons partL407k11h11_72 (ChainAt.cons partL407k11h11_73 (chainL407k11h11_74))))))

private theorem chainL407k11h11_41 : ChainAt false policyL407k11h11 11 11 37530 0 62500 :=
  ChainAt.cons partL407k11h11_41 (chainL407k11h11_42)

private theorem partL407k11h11_75 : entry false policyL407k11h11 11 11 65737 56310 3 4470887743 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_76 : entry false policyL407k11h11 11 11 56310 48702 3 4472779907 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_77 : entry false policyL407k11h11 11 11 48702 40716 3 4272677281 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_78 : entry false policyL407k11h11 11 11 40716 32008 3 4072542829 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_79 : entry false policyL407k11h11 11 11 32008 19021 4 3872300467 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL407k11h11_80 : ChainAt false policyL407k11h11 11 11 19021 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 19021) < 62500)

private theorem chainL407k11h11_34 : ChainAt false policyL407k11h11 11 11 65737 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL407k11h11_35 (ChainAt.cons partL407k11h11_36 (ChainAt.cons partL407k11h11_37 (ChainAt.cons partL407k11h11_38 (ChainAt.cons partL407k11h11_39 (ChainAt.cons partL407k11h11_40 (chainL407k11h11_41))))))) (ChainAt.cons partL407k11h11_75 (ChainAt.cons partL407k11h11_76 (ChainAt.cons partL407k11h11_77 (ChainAt.cons partL407k11h11_78 (ChainAt.cons partL407k11h11_79 (chainL407k11h11_80))))))

private theorem chainL407k11h11_27 : ChainAt false policyL407k11h11 11 11 87039 0 125000 :=
  ChainAt.cons partL407k11h11_27 (ChainAt.cons partL407k11h11_28 (ChainAt.cons partL407k11h11_29 (ChainAt.cons partL407k11h11_30 (ChainAt.cons partL407k11h11_31 (ChainAt.cons partL407k11h11_32 (ChainAt.cons partL407k11h11_33 (chainL407k11h11_34)))))))

private theorem chainL407k11h11_13 : ChainAt false policyL407k11h11 11 11 185850 0 125000 :=
  ChainAt.cons partL407k11h11_13 (ChainAt.cons partL407k11h11_14 (ChainAt.cons partL407k11h11_15 (ChainAt.cons partL407k11h11_16 (ChainAt.cons partL407k11h11_17 (ChainAt.cons partL407k11h11_18 (ChainAt.cons partL407k11h11_19 (ChainAt.cons partL407k11h11_20 (ChainAt.cons partL407k11h11_21 (ChainAt.cons partL407k11h11_22 (ChainAt.cons partL407k11h11_23 (ChainAt.cons partL407k11h11_24 (ChainAt.cons partL407k11h11_25 (ChainAt.cons partL407k11h11_26 (chainL407k11h11_27))))))))))))))

private theorem partL407k11h11_81 : entry false policyL407k11h11 11 11 211410 201072 2 1818671 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_82 : entry false policyL407k11h11 11 11 201072 196683 2 1764853 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_83 : entry false policyL407k11h11 11 11 196683 191636 2 4449745865 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_84 : entry false policyL407k11h11 11 11 191636 186682 2 4449718449 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_85 : entry false policyL407k11h11 11 11 186682 182204 2 4449691027 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_86 : entry false policyL407k11h11 11 11 182204 173692 2 4449665779 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_87 : entry false policyL407k11h11 11 11 173692 164728 2 4449616495 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_88 : entry false policyL407k11h11 11 11 164728 154698 2 4449562581 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_89 : entry false policyL407k11h11 11 11 154698 143959 2 4449499477 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_90 : entry false policyL407k11h11 11 11 143959 127601 2 4449428143 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_91 : entry false policyL407k11h11 11 11 127601 115088 2 4249310019 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_92 : entry false policyL407k11h11 11 11 115088 103326 3 4451210193 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_93 : entry false policyL407k11h11 11 11 103326 90451 3 4451105453 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_94 : entry false policyL407k11h11 11 11 90451 77738 3 4450973395 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_95 : entry false policyL407k11h11 11 11 77738 64736 3 4452812905 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_96 : entry false policyL407k11h11 11 11 64736 47160 3 4474572967 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL407k11h11_97 : ChainAt false policyL407k11h11 11 11 47160 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 47160) < 125000)

private theorem chainL407k11h11_85 : ChainAt false policyL407k11h11 11 11 186682 125000 250000 :=
  ChainAt.cons partL407k11h11_85 (ChainAt.cons partL407k11h11_86 (ChainAt.cons partL407k11h11_87 (ChainAt.cons partL407k11h11_88 (ChainAt.cons partL407k11h11_89 (ChainAt.cons partL407k11h11_90 (ChainAt.cons partL407k11h11_91 (ChainAt.cons partL407k11h11_92 (ChainAt.cons partL407k11h11_93 (ChainAt.cons partL407k11h11_94 (ChainAt.cons partL407k11h11_95 (ChainAt.cons partL407k11h11_96 (chainL407k11h11_97))))))))))))

private theorem chainL407k11h11_8 : ChainAt false policyL407k11h11 11 11 211410 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL407k11h11_9 (ChainAt.cons partL407k11h11_10 (ChainAt.cons partL407k11h11_11 (ChainAt.cons partL407k11h11_12 (chainL407k11h11_13))))) (ChainAt.cons partL407k11h11_81 (ChainAt.cons partL407k11h11_82 (ChainAt.cons partL407k11h11_83 (ChainAt.cons partL407k11h11_84 (chainL407k11h11_85)))))

private theorem partL407k11h11_98 : entry false policyL407k11h11 11 11 235137 210199 2 1923519 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_99 : entry false policyL407k11h11 11 11 210199 205318 2 1775113 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_100 : entry false policyL407k11h11 11 11 205318 203519 2 1743989 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_102 : entry false policyL407k11h11 11 11 203519 195411 2 1732317 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_103 : entry false policyL407k11h11 11 11 195411 189110 2 4449682725 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_104 : entry false policyL407k11h11 11 11 189110 182401 2 4449638945 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_105 : entry false policyL407k11h11 11 11 182401 172706 2 4449590383 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_106 : entry false policyL407k11h11 11 11 172706 156651 2 4449516077 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_107 : entry false policyL407k11h11 11 11 156651 138165 2 4449379171 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_108 : entry false policyL407k11h11 11 11 138165 116055 3 4451188157 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_109 : entry false policyL407k11h11 11 11 116055 96287 3 831927 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL407k11h11_110 : ChainAt false policyL407k11h11 11 11 96287 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 96287) < 250000)

private theorem chainL407k11h11_106 : ChainAt false policyL407k11h11 11 11 172706 250000 375000 :=
  ChainAt.cons partL407k11h11_106 (ChainAt.cons partL407k11h11_107 (ChainAt.cons partL407k11h11_108 (ChainAt.cons partL407k11h11_109 (chainL407k11h11_110))))

private theorem partL407k11h11_111 : entry false policyL407k11h11 11 11 203519 189593 2 1659879 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_112 : entry false policyL407k11h11 11 11 189593 170726 2 4449531453 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_113 : entry false policyL407k11h11 11 11 170726 153012 2 1297327 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_114 : entry false policyL407k11h11 11 11 153012 116507 3 858405 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL407k11h11_115 : ChainAt false policyL407k11h11 11 11 116507 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 116507) < 375000)

private theorem chainL407k11h11_101 : ChainAt false policyL407k11h11 11 11 203519 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL407k11h11_102 (ChainAt.cons partL407k11h11_103 (ChainAt.cons partL407k11h11_104 (ChainAt.cons partL407k11h11_105 (chainL407k11h11_106))))) (ChainAt.cons partL407k11h11_111 (ChainAt.cons partL407k11h11_112 (ChainAt.cons partL407k11h11_113 (ChainAt.cons partL407k11h11_114 (chainL407k11h11_115)))))

private theorem chainL407k11h11_4 : ChainAt false policyL407k11h11 11 11 235137 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL407k11h11_5 (ChainAt.cons partL407k11h11_6 (ChainAt.cons partL407k11h11_7 (chainL407k11h11_8)))) (ChainAt.cons partL407k11h11_98 (ChainAt.cons partL407k11h11_99 (ChainAt.cons partL407k11h11_100 (chainL407k11h11_101))))

private theorem partL407k11h11_116 : entry false policyL407k11h11 11 11 254000 216783 2 1999 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_117 : entry false policyL407k11h11 11 11 216783 187509 2 1689493 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL407k11h11_118 : entry false policyL407k11h11 11 11 187509 144452 3 1017003 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL407k11h11_119 : ChainAt false policyL407k11h11 11 11 144452 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 144452) < 500000)

private theorem chainL407k11h11_0 : ChainAt false policyL407k11h11 11 11 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL407k11h11_1 (ChainAt.cons partL407k11h11_2 (ChainAt.cons partL407k11h11_3 (chainL407k11h11_4)))) (ChainAt.cons partL407k11h11_116 (ChainAt.cons partL407k11h11_117 (ChainAt.cons partL407k11h11_118 (chainL407k11h11_119))))

private theorem coverL407k11h11 : Covers false policyL407k11h11 11 11 :=
  chainL407k11h11_0

theorem rangeL407k11h11 : Section 407 412 11 11 :=
  section_of (N:=407) (M:=412) (k:=11) (H:=11) (p:=10588) (u:=97937) (P:=21123) coverL407k11h11 tollL407k11h11 gainL407k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
