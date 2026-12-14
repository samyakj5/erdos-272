module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 413 to 424, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL413k11h11 : Mid.Policy := ⟨413, 424, 39, 11, 10627, 97337, false⟩

private theorem gainL413k11h11 : WorstPoint.Gram.checkGain true 10 20679 413 12 = true := by
  decide +kernel

private theorem tollL413k11h11 : WorstPoint.crestToll policyL413k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL413k11h11_1 : entry false policyL413k11h11 11 11 254000 241837 2 1999 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_2 : entry false policyL413k11h11 11 11 241837 239044 2 1972079 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_3 : entry false policyL413k11h11 11 11 239044 237373 2 1960687 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_5 : entry false policyL413k11h11 11 11 237373 222907 2 1953839 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_6 : entry false policyL413k11h11 11 11 222907 216723 2 1893523 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_7 : entry false policyL413k11h11 11 11 216723 214510 2 1867143 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_8 : entry false policyL413k11h11 11 11 214510 212972 2 1857611 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_10 : entry false policyL413k11h11 11 11 212972 203680 2 1850957 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_11 : entry false policyL413k11h11 11 11 203680 199037 2 1810239 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_12 : entry false policyL413k11h11 11 11 199037 196663 2 1789545 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_13 : entry false policyL413k11h11 11 11 196663 193813 2 4447783317 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_14 : entry false policyL413k11h11 11 11 193813 189709 2 4447770415 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_15 : entry false policyL413k11h11 11 11 189709 185966 2 4447751671 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_16 : entry false policyL413k11h11 11 11 185966 183402 2 4447734399 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_17 : entry false policyL413k11h11 11 11 183402 178779 2 4447722467 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_18 : entry false policyL413k11h11 11 11 178779 173605 2 4447700739 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_19 : entry false policyL413k11h11 11 11 173605 168066 2 4447676085 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_20 : entry false policyL413k11h11 11 11 168066 160807 2 4449649285 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_21 : entry false policyL413k11h11 11 11 160807 152205 2 4449613479 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_22 : entry false policyL413k11h11 11 11 152205 143419 2 4449569989 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_23 : entry false policyL413k11h11 11 11 143419 136499 2 4449524279 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_24 : entry false policyL413k11h11 11 11 136499 131338 2 4249487081 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_25 : entry false policyL413k11h11 11 11 131338 127151 2 4249458873 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_26 : entry false policyL413k11h11 11 11 127151 124398 2 4249435579 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_27 : entry false policyL413k11h11 11 11 124398 116541 2 4049419855 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_28 : entry false policyL413k11h11 11 11 116541 108626 2 4049374575 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_29 : entry false policyL413k11h11 11 11 108626 102241 2 3849327189 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_30 : entry false policyL413k11h11 11 11 102241 96559 3 4049288055 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_31 : entry false policyL413k11h11 11 11 96559 91340 3 4049252007 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_32 : entry false policyL413k11h11 11 11 91340 86000 3 4051217953 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_33 : entry false policyL413k11h11 11 11 86000 81329 3 4051182083 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_34 : entry false policyL413k11h11 11 11 81329 76902 3 4051149781 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_35 : entry false policyL413k11h11 11 11 76902 73466 3 4051118301 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_36 : entry false policyL413k11h11 11 11 73466 70752 3 4051093237 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_37 : entry false policyL413k11h11 11 11 70752 68744 3 4251073221 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_38 : entry false policyL413k11h11 11 11 68744 67507 3 4251058015 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_40 : entry false policyL413k11h11 11 11 67507 58925 3 4071048357 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_41 : entry false policyL413k11h11 11 11 58925 51604 3 3870979851 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_42 : entry false policyL413k11h11 11 11 51604 46060 3 3870917533 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_43 : entry false policyL413k11h11 11 11 46060 42152 3 3670867135 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_44 : entry false policyL413k11h11 11 11 42152 39057 3 3670829911 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_45 : entry false policyL413k11h11 11 11 39057 37073 3 3670799185 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_46 : entry false policyL413k11h11 11 11 37073 35843 3 3670778847 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_48 : entry false policyL413k11h11 11 11 35843 30260 3 3470765761 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_49 : entry false policyL413k11h11 11 11 30260 26817 3 3470704289 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_50 : entry false policyL413k11h11 11 11 26817 24421 3 3270663307 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_51 : entry false policyL413k11h11 11 11 24421 22505 3 3270633361 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_52 : entry false policyL413k11h11 11 11 22505 21264 3 3270608339 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_54 : entry false policyL413k11h11 11 11 21264 18071 3 3270591559 0 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_55 : entry false policyL413k11h11 11 11 18071 15907 3 3070545785 0 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_56 : entry false policyL413k11h11 11 11 15907 14180 3 3070512563 0 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_58 : entry false policyL413k11h11 11 11 14180 11335 3 3070484391 0 7812 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_59 : entry false policyL413k11h11 11 11 11335 5927 3 989097265527140 0 7812 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_60 : entry false policyL413k11h11 11 11 5927 0 2 312950 0 7812 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_61 : entry false policyL413k11h11 11 11 14180 12042 3 1099051369476638 7812 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_62 : entry false policyL413k11h11 11 11 12042 5041 3 629061177442310 7812 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_63 : entry false policyL413k11h11 11 11 5041 0 2 156286 7812 15625 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k11h11_57 : ChainAt false policyL413k11h11 11 11 14180 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons partL413k11h11_58 (ChainAt.cons partL413k11h11_59 (ChainAt.endAt partL413k11h11_60))) (ChainAt.cons partL413k11h11_61 (ChainAt.cons partL413k11h11_62 (ChainAt.endAt partL413k11h11_63)))

private theorem chainL413k11h11_55 : ChainAt false policyL413k11h11 11 11 18071 0 15625 :=
  ChainAt.cons partL413k11h11_55 (ChainAt.cons partL413k11h11_56 (chainL413k11h11_57))

private theorem partL413k11h11_64 : entry false policyL413k11h11 11 11 21264 18744 3 3270504495 15625 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_65 : entry false policyL413k11h11 11 11 18744 17010 3 3270458903 15625 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_66 : entry false policyL413k11h11 11 11 17010 15839 3 3270424407 15625 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_67 : entry false policyL413k11h11 11 11 15839 14374 4 3270399245 15625 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_68 : entry false policyL413k11h11 11 11 14374 11076 3 592001184362358 15625 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_69 : entry false policyL413k11h11 11 11 11076 0 3 266886 15625 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k11h11_65 : ChainAt false policyL413k11h11 11 11 18744 15625 31250 :=
  ChainAt.cons partL413k11h11_65 (ChainAt.cons partL413k11h11_66 (ChainAt.cons partL413k11h11_67 (ChainAt.cons partL413k11h11_68 (ChainAt.endAt partL413k11h11_69))))

private theorem chainL413k11h11_53 : ChainAt false policyL413k11h11 11 11 21264 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL413k11h11_54 (chainL413k11h11_55)) (ChainAt.cons partL413k11h11_64 (chainL413k11h11_65))

private theorem partL413k11h11_70 : entry false policyL413k11h11 11 11 35843 30571 3 3672643357 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_71 : entry false policyL413k11h11 11 11 30571 26774 3 3672564167 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_72 : entry false policyL413k11h11 11 11 26774 22815 3 3472497929 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_73 : entry false policyL413k11h11 11 11 22815 17952 3 3472415859 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_74 : entry false policyL413k11h11 11 11 17952 8169 4 3672273999 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k11h11_75 : ChainAt false policyL413k11h11 11 11 8169 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 8169) < 31250)

private theorem chainL413k11h11_47 : ChainAt false policyL413k11h11 11 11 35843 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL413k11h11_48 (ChainAt.cons partL413k11h11_49 (ChainAt.cons partL413k11h11_50 (ChainAt.cons partL413k11h11_51 (ChainAt.cons partL413k11h11_52 (chainL413k11h11_53)))))) (ChainAt.cons partL413k11h11_70 (ChainAt.cons partL413k11h11_71 (ChainAt.cons partL413k11h11_72 (ChainAt.cons partL413k11h11_73 (ChainAt.cons partL413k11h11_74 (chainL413k11h11_75))))))

private theorem chainL413k11h11_41 : ChainAt false policyL413k11h11 11 11 58925 0 62500 :=
  ChainAt.cons partL413k11h11_41 (ChainAt.cons partL413k11h11_42 (ChainAt.cons partL413k11h11_43 (ChainAt.cons partL413k11h11_44 (ChainAt.cons partL413k11h11_45 (ChainAt.cons partL413k11h11_46 (chainL413k11h11_47))))))

private theorem partL413k11h11_76 : entry false policyL413k11h11 11 11 67507 57835 3 4452906295 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_77 : entry false policyL413k11h11 11 11 57835 50325 3 4472798541 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_78 : entry false policyL413k11h11 11 11 50325 42348 3 4272700689 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_79 : entry false policyL413k11h11 11 11 42348 33221 3 4072573611 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_80 : entry false policyL413k11h11 11 11 33221 21657 3 3672350839 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k11h11_81 : ChainAt false policyL413k11h11 11 11 21657 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 21657) < 62500)

private theorem chainL413k11h11_77 : ChainAt false policyL413k11h11 11 11 57835 62500 125000 :=
  ChainAt.cons partL413k11h11_77 (ChainAt.cons partL413k11h11_78 (ChainAt.cons partL413k11h11_79 (ChainAt.cons partL413k11h11_80 (chainL413k11h11_81))))

private theorem chainL413k11h11_39 : ChainAt false policyL413k11h11 11 11 67507 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL413k11h11_40 (chainL413k11h11_41)) (ChainAt.cons partL413k11h11_76 (chainL413k11h11_77))

private theorem chainL413k11h11_27 : ChainAt false policyL413k11h11 11 11 124398 0 125000 :=
  ChainAt.cons partL413k11h11_27 (ChainAt.cons partL413k11h11_28 (ChainAt.cons partL413k11h11_29 (ChainAt.cons partL413k11h11_30 (ChainAt.cons partL413k11h11_31 (ChainAt.cons partL413k11h11_32 (ChainAt.cons partL413k11h11_33 (ChainAt.cons partL413k11h11_34 (ChainAt.cons partL413k11h11_35 (ChainAt.cons partL413k11h11_36 (ChainAt.cons partL413k11h11_37 (ChainAt.cons partL413k11h11_38 (chainL413k11h11_39))))))))))))

private theorem chainL413k11h11_13 : ChainAt false policyL413k11h11 11 11 196663 0 125000 :=
  ChainAt.cons partL413k11h11_13 (ChainAt.cons partL413k11h11_14 (ChainAt.cons partL413k11h11_15 (ChainAt.cons partL413k11h11_16 (ChainAt.cons partL413k11h11_17 (ChainAt.cons partL413k11h11_18 (ChainAt.cons partL413k11h11_19 (ChainAt.cons partL413k11h11_20 (ChainAt.cons partL413k11h11_21 (ChainAt.cons partL413k11h11_22 (ChainAt.cons partL413k11h11_23 (ChainAt.cons partL413k11h11_24 (ChainAt.cons partL413k11h11_25 (ChainAt.cons partL413k11h11_26 (chainL413k11h11_27))))))))))))))

private theorem partL413k11h11_82 : entry false policyL413k11h11 11 11 212972 203741 2 1826641 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_83 : entry false policyL413k11h11 11 11 203741 198619 2 1778929 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_84 : entry false policyL413k11h11 11 11 198619 196394 2 1751799 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_85 : entry false policyL413k11h11 11 11 196394 194815 2 1739861 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_86 : entry false policyL413k11h11 11 11 194815 193387 2 4447735775 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_87 : entry false policyL413k11h11 11 11 193387 191077 2 4447728017 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_88 : entry false policyL413k11h11 11 11 191077 190033 2 4447715377 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_89 : entry false policyL413k11h11 11 11 190033 187155 2 4447709631 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_90 : entry false policyL413k11h11 11 11 187155 184212 2 4447693665 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_91 : entry false policyL413k11h11 11 11 184212 180291 2 4447677155 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_92 : entry false policyL413k11h11 11 11 180291 174322 2 4449654855 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_93 : entry false policyL413k11h11 11 11 174322 169182 2 4449620205 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_94 : entry false policyL413k11h11 11 11 169182 162869 2 4449589643 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_95 : entry false policyL413k11h11 11 11 162869 155626 2 4449551117 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_96 : entry false policyL413k11h11 11 11 155626 148065 2 4449505451 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_97 : entry false policyL413k11h11 11 11 148065 133204 2 4449455919 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_98 : entry false policyL413k11h11 11 11 133204 120656 2 4449352045 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_99 : entry false policyL413k11h11 11 11 120656 110528 3 4251255743 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_100 : entry false policyL413k11h11 11 11 110528 99829 3 4451171015 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_101 : entry false policyL413k11h11 11 11 99829 87150 3 4451071711 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_102 : entry false policyL413k11h11 11 11 87150 74413 3 4450935395 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_103 : entry false policyL413k11h11 11 11 74413 60693 3 4452762553 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_104 : entry false policyL413k11h11 11 11 60693 40302 3 4474442747 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k11h11_105 : ChainAt false policyL413k11h11 11 11 40302 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 40302) < 125000)

private theorem chainL413k11h11_99 : ChainAt false policyL413k11h11 11 11 120656 125000 250000 :=
  ChainAt.cons partL413k11h11_99 (ChainAt.cons partL413k11h11_100 (ChainAt.cons partL413k11h11_101 (ChainAt.cons partL413k11h11_102 (ChainAt.cons partL413k11h11_103 (ChainAt.cons partL413k11h11_104 (chainL413k11h11_105))))))

private theorem chainL413k11h11_85 : ChainAt false policyL413k11h11 11 11 196394 125000 250000 :=
  ChainAt.cons partL413k11h11_85 (ChainAt.cons partL413k11h11_86 (ChainAt.cons partL413k11h11_87 (ChainAt.cons partL413k11h11_88 (ChainAt.cons partL413k11h11_89 (ChainAt.cons partL413k11h11_90 (ChainAt.cons partL413k11h11_91 (ChainAt.cons partL413k11h11_92 (ChainAt.cons partL413k11h11_93 (ChainAt.cons partL413k11h11_94 (ChainAt.cons partL413k11h11_95 (ChainAt.cons partL413k11h11_96 (ChainAt.cons partL413k11h11_97 (ChainAt.cons partL413k11h11_98 (chainL413k11h11_99))))))))))))))

private theorem chainL413k11h11_9 : ChainAt false policyL413k11h11 11 11 212972 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL413k11h11_10 (ChainAt.cons partL413k11h11_11 (ChainAt.cons partL413k11h11_12 (chainL413k11h11_13)))) (ChainAt.cons partL413k11h11_82 (ChainAt.cons partL413k11h11_83 (ChainAt.cons partL413k11h11_84 (chainL413k11h11_85))))

private theorem partL413k11h11_106 : entry false policyL413k11h11 11 11 237373 212220 2 1936075 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_107 : entry false policyL413k11h11 11 11 212220 207385 2 1787781 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_108 : entry false policyL413k11h11 11 11 207385 206445 2 1757263 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_110 : entry false policyL413k11h11 11 11 206445 198340 2 1751245 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_111 : entry false policyL413k11h11 11 11 198340 193735 2 1698083 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_112 : entry false policyL413k11h11 11 11 193735 190777 2 1666793 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_113 : entry false policyL413k11h11 11 11 190777 187600 2 4449650691 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_114 : entry false policyL413k11h11 11 11 187600 184841 2 4449628199 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_115 : entry false policyL413k11h11 11 11 184841 179041 2 4449608293 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_116 : entry false policyL413k11h11 11 11 179041 170243 2 4449565223 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_117 : entry false policyL413k11h11 11 11 170243 155367 2 4449496307 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_118 : entry false policyL413k11h11 11 11 155367 139053 2 4449367279 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_119 : entry false policyL413k11h11 11 11 139053 117891 2 4451198545 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_120 : entry false policyL413k11h11 11 11 117891 99792 3 874131 250000 375000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k11h11_121 : ChainAt false policyL413k11h11 11 11 99792 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 99792) < 250000)

private theorem chainL413k11h11_114 : ChainAt false policyL413k11h11 11 11 187600 250000 375000 :=
  ChainAt.cons partL413k11h11_114 (ChainAt.cons partL413k11h11_115 (ChainAt.cons partL413k11h11_116 (ChainAt.cons partL413k11h11_117 (ChainAt.cons partL413k11h11_118 (ChainAt.cons partL413k11h11_119 (ChainAt.cons partL413k11h11_120 (chainL413k11h11_121)))))))

private theorem partL413k11h11_122 : entry false policyL413k11h11 11 11 206445 191891 2 1685389 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_123 : entry false policyL413k11h11 11 11 191891 177269 2 4449554909 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_124 : entry false policyL413k11h11 11 11 177269 161468 2 1386511 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_125 : entry false policyL413k11h11 11 11 161468 139176 3 1137085 375000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k11h11_126 : ChainAt false policyL413k11h11 11 11 139176 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 139176) < 375000)

private theorem chainL413k11h11_109 : ChainAt false policyL413k11h11 11 11 206445 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL413k11h11_110 (ChainAt.cons partL413k11h11_111 (ChainAt.cons partL413k11h11_112 (ChainAt.cons partL413k11h11_113 (chainL413k11h11_114))))) (ChainAt.cons partL413k11h11_122 (ChainAt.cons partL413k11h11_123 (ChainAt.cons partL413k11h11_124 (ChainAt.cons partL413k11h11_125 (chainL413k11h11_126)))))

private theorem chainL413k11h11_4 : ChainAt false policyL413k11h11 11 11 237373 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL413k11h11_5 (ChainAt.cons partL413k11h11_6 (ChainAt.cons partL413k11h11_7 (ChainAt.cons partL413k11h11_8 (chainL413k11h11_9))))) (ChainAt.cons partL413k11h11_106 (ChainAt.cons partL413k11h11_107 (ChainAt.cons partL413k11h11_108 (chainL413k11h11_109))))

private theorem partL413k11h11_127 : entry false policyL413k11h11 11 11 254000 218891 2 1999 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_128 : entry false policyL413k11h11 11 11 218891 191439 2 1713703 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL413k11h11_129 : entry false policyL413k11h11 11 11 191439 156825 2 1256047 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL413k11h11_130 : ChainAt false policyL413k11h11 11 11 156825 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 156825) < 500000)

private theorem chainL413k11h11_0 : ChainAt false policyL413k11h11 11 11 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL413k11h11_1 (ChainAt.cons partL413k11h11_2 (ChainAt.cons partL413k11h11_3 (chainL413k11h11_4)))) (ChainAt.cons partL413k11h11_127 (ChainAt.cons partL413k11h11_128 (ChainAt.cons partL413k11h11_129 (chainL413k11h11_130))))

private theorem coverL413k11h11 : Covers false policyL413k11h11 11 11 :=
  chainL413k11h11_0

theorem rangeL413k11h11 : Section 413 424 11 11 :=
  section_of (N:=413) (M:=424) (k:=11) (H:=11) (p:=10627) (u:=97337) (P:=20679) coverL413k11h11 tollL413k11h11 gainL413k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
