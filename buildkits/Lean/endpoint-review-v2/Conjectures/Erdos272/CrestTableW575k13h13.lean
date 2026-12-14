module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW575k13h13 : Mid.Policy := ⟨575, 631, 8, 5, 9192, 94134, false⟩

private theorem gainW575k13h13 : WorstPoint.Gram.checkGain false 13 25732 575 57 = true := by
  decide +kernel

private theorem tollW575k13h13 : WorstPoint.crestToll policyW575k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW575k13h13_0 : entry false policyW575k13h13 13 13 254000 146018 2 999 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_1 : entry false policyW575k13h13 13 13 146018 122980 2 1532005 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_2 : entry false policyW575k13h13 13 13 122980 107776 3 1406253 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_3 : entry false policyW575k13h13 13 13 107776 94261 3 1316683 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_4 : entry false policyW575k13h13 13 13 94261 83776 3 1231591 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_5 : entry false policyW575k13h13 13 13 83776 75582 3 1161275 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_6 : entry false policyW575k13h13 13 13 75582 69278 3 1103199 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_7 : entry false policyW575k13h13 13 13 69278 64231 3 1056341 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_8 : entry false policyW575k13h13 13 13 64231 60291 3 1017265 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_9 : entry false policyW575k13h13 13 13 60291 57333 3 985681 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_10 : entry false policyW575k13h13 13 13 57333 55055 3 961285 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_11 : entry false policyW575k13h13 13 13 55055 53421 3 942065 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_12 : entry false policyW575k13h13 13 13 53421 52033 3 928031 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_13 : entry false policyW575k13h13 13 13 52033 50977 3 915941 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_14 : entry false policyW575k13h13 13 13 50977 50222 3 906635 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_15 : entry false policyW575k13h13 13 13 50222 49671 3 899923 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_16 : entry false policyW575k13h13 13 13 49671 49286 3 894991 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_17 : entry false policyW575k13h13 13 13 49286 48898 3 891531 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_18 : entry false policyW575k13h13 13 13 48898 48585 3 888027 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_19 : entry false policyW575k13h13 13 13 48585 48344 3 885193 0 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_21 : entry false policyW575k13h13 13 13 48344 44626 3 883003 0 50939 = true := by
  decide +kernel

private theorem partW575k13h13_22 : entry false policyW575k13h13 13 13 44626 42293 3 848507 0 50939 = true := by
  decide +kernel

private theorem partW575k13h13_23 : entry false policyW575k13h13 13 13 42293 40829 3 826123 0 50939 = true := by
  decide +kernel

private theorem partW575k13h13_24 : entry false policyW575k13h13 13 13 40829 39855 3 811759 0 50939 = true := by
  decide +kernel

private theorem partW575k13h13_25 : entry false policyW575k13h13 13 13 39855 39260 3 802061 0 50939 = true := by
  decide +kernel

private theorem partW575k13h13_26 : entry false policyW575k13h13 13 13 39260 38869 3 796077 0 50939 = true := by
  decide +kernel

private theorem partW575k13h13_27 : entry false policyW575k13h13 13 13 38869 38622 3 792121 0 50939 = true := by
  decide +kernel

private theorem partW575k13h13_29 : entry false policyW575k13h13 13 13 38622 36649 3 789611 0 25469 = true := by
  decide +kernel

private theorem partW575k13h13_30 : entry false policyW575k13h13 13 13 36649 35386 3 769269 0 25469 = true := by
  decide +kernel

private theorem partW575k13h13_31 : entry false policyW575k13h13 13 13 35386 34501 3 755959 0 25469 = true := by
  decide +kernel

private theorem partW575k13h13_32 : entry false policyW575k13h13 13 13 34501 33935 3 746489 0 25469 = true := by
  decide +kernel

private theorem partW575k13h13_33 : entry false policyW575k13h13 13 13 33935 33540 3 740371 0 25469 = true := by
  decide +kernel

private theorem partW575k13h13_34 : entry false policyW575k13h13 13 13 33540 33303 3 736069 0 25469 = true := by
  decide +kernel

private theorem partW575k13h13_36 : entry false policyW575k13h13 13 13 33303 32212 3 733477 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_37 : entry false policyW575k13h13 13 13 32212 31422 4 721421 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_38 : entry false policyW575k13h13 13 13 31422 30526 4 712563 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_39 : entry false policyW575k13h13 13 13 30526 29607 4 702379 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_40 : entry false policyW575k13h13 13 13 29607 28640 4 691779 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_41 : entry false policyW575k13h13 13 13 28640 27569 4 680447 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_42 : entry false policyW575k13h13 13 13 27569 26433 4 667669 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_43 : entry false policyW575k13h13 13 13 26433 25212 4 653841 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_44 : entry false policyW575k13h13 13 13 25212 23834 4 638643 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_45 : entry false policyW575k13h13 13 13 23834 22377 4 621043 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_46 : entry false policyW575k13h13 13 13 22377 20766 4 601869 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_47 : entry false policyW575k13h13 13 13 20766 19028 4 579929 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_48 : entry false policyW575k13h13 13 13 19028 17060 4 555281 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_49 : entry false policyW575k13h13 13 13 17060 14876 4 525967 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_50 : entry false policyW575k13h13 13 13 14876 12462 4 491381 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_51 : entry false policyW575k13h13 13 13 12462 9906 4 450045 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_52 : entry false policyW575k13h13 13 13 9906 1436 3 401626 0 12734 = true := by
  decide +kernel

private theorem partW575k13h13_53 : entry false policyW575k13h13 13 13 1436 0 2 155090 0 12734 = true := by
  decide +kernel

private theorem chainW575k13h13_41 : ChainAt false policyW575k13h13 13 13 28640 0 12734 :=
  ChainAt.cons partW575k13h13_41 (ChainAt.cons partW575k13h13_42 (ChainAt.cons partW575k13h13_43 (ChainAt.cons partW575k13h13_44 (ChainAt.cons partW575k13h13_45 (ChainAt.cons partW575k13h13_46 (ChainAt.cons partW575k13h13_47 (ChainAt.cons partW575k13h13_48 (ChainAt.cons partW575k13h13_49 (ChainAt.cons partW575k13h13_50 (ChainAt.cons partW575k13h13_51 (ChainAt.cons partW575k13h13_52 (ChainAt.endAt partW575k13h13_53))))))))))))

private theorem partW575k13h13_54 : entry false policyW575k13h13 13 13 33303 31897 4 685961 12734 25469 = true := by
  decide +kernel

private theorem partW575k13h13_55 : entry false policyW575k13h13 13 13 31897 30376 4 668611 12734 25469 = true := by
  decide +kernel

private theorem partW575k13h13_56 : entry false policyW575k13h13 13 13 30376 28636 4 649297 12734 25469 = true := by
  decide +kernel

private theorem partW575k13h13_57 : entry false policyW575k13h13 13 13 28636 26776 4 626435 12734 25469 = true := by
  decide +kernel

private theorem partW575k13h13_58 : entry false policyW575k13h13 13 13 26776 24652 4 600987 12734 25469 = true := by
  decide +kernel

private theorem partW575k13h13_59 : entry false policyW575k13h13 13 13 24652 22260 4 570467 12734 25469 = true := by
  decide +kernel

private theorem partW575k13h13_60 : entry false policyW575k13h13 13 13 22260 19480 4 533893 12734 25469 = true := by
  decide +kernel

private theorem partW575k13h13_61 : entry false policyW575k13h13 13 13 19480 16191 4 487735 12734 25469 = true := by
  decide +kernel

private theorem partW575k13h13_62 : entry false policyW575k13h13 13 13 16191 12395 4 426261 12734 25469 = true := by
  decide +kernel

private theorem partW575k13h13_63 : entry false policyW575k13h13 13 13 12395 3298 3 340582 12734 25469 = true := by
  decide +kernel

private theorem chainW575k13h13_64 : ChainAt false policyW575k13h13 13 13 3298 12734 25469 :=
  ChainAt.close (by decide +kernel : min 25469 (Maple.exteriorCost 3298) < 12734)

private theorem chainW575k13h13_59 : ChainAt false policyW575k13h13 13 13 24652 12734 25469 :=
  ChainAt.cons partW575k13h13_59 (ChainAt.cons partW575k13h13_60 (ChainAt.cons partW575k13h13_61 (ChainAt.cons partW575k13h13_62 (ChainAt.cons partW575k13h13_63 (chainW575k13h13_64)))))

private theorem chainW575k13h13_35 : ChainAt false policyW575k13h13 13 13 33303 0 25469 :=
  ChainAt.split (mid:=12734) (ChainAt.cons partW575k13h13_36 (ChainAt.cons partW575k13h13_37 (ChainAt.cons partW575k13h13_38 (ChainAt.cons partW575k13h13_39 (ChainAt.cons partW575k13h13_40 (chainW575k13h13_41)))))) (ChainAt.cons partW575k13h13_54 (ChainAt.cons partW575k13h13_55 (ChainAt.cons partW575k13h13_56 (ChainAt.cons partW575k13h13_57 (ChainAt.cons partW575k13h13_58 (chainW575k13h13_59))))))

private theorem partW575k13h13_65 : entry false policyW575k13h13 13 13 38622 36628 3 700047 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_66 : entry false policyW575k13h13 13 13 36628 35319 3 674845 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_67 : entry false policyW575k13h13 13 13 35319 34287 3 657729 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_68 : entry false policyW575k13h13 13 13 34287 33201 4 643885 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_69 : entry false policyW575k13h13 13 13 33201 31914 4 628957 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_70 : entry false policyW575k13h13 13 13 31914 30419 4 610747 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_71 : entry false policyW575k13h13 13 13 30419 28546 4 588815 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_72 : entry false policyW575k13h13 13 13 28546 26358 4 559997 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_73 : entry false policyW575k13h13 13 13 26358 23716 4 524099 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_74 : entry false policyW575k13h13 13 13 23716 20158 4 476705 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_75 : entry false policyW575k13h13 13 13 20158 14832 4 402833 25469 50939 = true := by
  decide +kernel

private theorem partW575k13h13_76 : entry false policyW575k13h13 13 13 14832 3949 3 996237240828 25469 50939 = true := by
  decide +kernel

private theorem chainW575k13h13_77 : ChainAt false policyW575k13h13 13 13 3949 25469 50939 :=
  ChainAt.close (by decide +kernel : min 50939 (Maple.exteriorCost 3949) < 25469)

private theorem chainW575k13h13_28 : ChainAt false policyW575k13h13 13 13 38622 0 50939 :=
  ChainAt.split (mid:=25469) (ChainAt.cons partW575k13h13_29 (ChainAt.cons partW575k13h13_30 (ChainAt.cons partW575k13h13_31 (ChainAt.cons partW575k13h13_32 (ChainAt.cons partW575k13h13_33 (ChainAt.cons partW575k13h13_34 (chainW575k13h13_35))))))) (ChainAt.cons partW575k13h13_65 (ChainAt.cons partW575k13h13_66 (ChainAt.cons partW575k13h13_67 (ChainAt.cons partW575k13h13_68 (ChainAt.cons partW575k13h13_69 (ChainAt.cons partW575k13h13_70 (ChainAt.cons partW575k13h13_71 (ChainAt.cons partW575k13h13_72 (ChainAt.cons partW575k13h13_73 (ChainAt.cons partW575k13h13_74 (ChainAt.cons partW575k13h13_75 (ChainAt.cons partW575k13h13_76 (chainW575k13h13_77)))))))))))))

private theorem chainW575k13h13_27 : ChainAt false policyW575k13h13 13 13 38869 0 50939 :=
  ChainAt.cons partW575k13h13_27 (chainW575k13h13_28)

private theorem partW575k13h13_78 : entry false policyW575k13h13 13 13 48344 44541 3 718881 50939 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_79 : entry false policyW575k13h13 13 13 44541 41139 3 667105 50939 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_80 : entry false policyW575k13h13 13 13 41139 38089 3 616361 50939 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_81 : entry false policyW575k13h13 13 13 38089 34187 4 566141 50939 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_82 : entry false policyW575k13h13 13 13 34187 27945 4 492507 50939 1000000 = true := by
  decide +kernel

private theorem partW575k13h13_83 : entry false policyW575k13h13 13 13 27945 16632 4 328969 50939 1000000 = true := by
  decide +kernel

private theorem chainW575k13h13_84 : ChainAt false policyW575k13h13 13 13 16632 50939 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 16632) < 50939)

private theorem chainW575k13h13_20 : ChainAt false policyW575k13h13 13 13 48344 0 1000000 :=
  ChainAt.split (mid:=50939) (ChainAt.cons partW575k13h13_21 (ChainAt.cons partW575k13h13_22 (ChainAt.cons partW575k13h13_23 (ChainAt.cons partW575k13h13_24 (ChainAt.cons partW575k13h13_25 (ChainAt.cons partW575k13h13_26 (chainW575k13h13_27))))))) (ChainAt.cons partW575k13h13_78 (ChainAt.cons partW575k13h13_79 (ChainAt.cons partW575k13h13_80 (ChainAt.cons partW575k13h13_81 (ChainAt.cons partW575k13h13_82 (ChainAt.cons partW575k13h13_83 (chainW575k13h13_84)))))))

private theorem chainW575k13h13_13 : ChainAt false policyW575k13h13 13 13 52033 0 1000000 :=
  ChainAt.cons partW575k13h13_13 (ChainAt.cons partW575k13h13_14 (ChainAt.cons partW575k13h13_15 (ChainAt.cons partW575k13h13_16 (ChainAt.cons partW575k13h13_17 (ChainAt.cons partW575k13h13_18 (ChainAt.cons partW575k13h13_19 (chainW575k13h13_20)))))))

private theorem coverW575k13h13 : Covers false policyW575k13h13 13 13 :=
  ChainAt.cons partW575k13h13_0 (ChainAt.cons partW575k13h13_1 (ChainAt.cons partW575k13h13_2 (ChainAt.cons partW575k13h13_3 (ChainAt.cons partW575k13h13_4 (ChainAt.cons partW575k13h13_5 (ChainAt.cons partW575k13h13_6 (ChainAt.cons partW575k13h13_7 (ChainAt.cons partW575k13h13_8 (ChainAt.cons partW575k13h13_9 (ChainAt.cons partW575k13h13_10 (ChainAt.cons partW575k13h13_11 (ChainAt.cons partW575k13h13_12 (chainW575k13h13_13)))))))))))))

theorem rangeW575k13h13 : Section false 575 631 13 13 :=
  section_of (p:=9192) (u:=94134) (P:=25732) coverW575k13h13 tollW575k13h13 gainW575k13h13
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
