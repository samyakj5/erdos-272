module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 463 to 474, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP463k17h17 : Mid.Policy := ⟨463, 474, 36, 17, 12706, 100645, false⟩

private theorem gainP463k17h17 : WorstPoint.Gram.checkGain false 17 32967 463 12 = true := by
  decide +kernel

private theorem tollP463k17h17 : WorstPoint.crestToll policyP463k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP463k17h17_1 : entry false policyP463k17h17 17 17 254000 240231 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partP463k17h17_2 : entry false policyP463k17h17 17 17 240231 237329 4 6255971791 0 500000 = true := by
  decide +kernel

private theorem partP463k17h17_3 : entry false policyP463k17h17 17 17 237329 235847 4 6255959913 0 500000 = true := by
  decide +kernel

private theorem partP463k17h17_4 : entry false policyP463k17h17 17 17 235847 233745 4 6055953619 0 500000 = true := by
  decide +kernel

private theorem partP463k17h17_6 : entry false policyP463k17h17 17 17 233745 219370 4 5855944743 0 250000 = true := by
  decide +kernel

private theorem partP463k17h17_7 : entry false policyP463k17h17 17 17 219370 208878 4 5653884133 0 250000 = true := by
  decide +kernel

private theorem partP463k17h17_8 : entry false policyP463k17h17 17 17 208878 203850 4 5453838581 0 250000 = true := by
  decide +kernel

private theorem partP463k17h17_9 : entry false policyP463k17h17 17 17 203850 201377 4 5453816445 0 250000 = true := by
  decide +kernel

private theorem partP463k17h17_11 : entry false policyP463k17h17 17 17 201377 189561 4 5251805253 0 125000 = true := by
  decide +kernel

private theorem partP463k17h17_12 : entry false policyP463k17h17 17 17 189561 181010 4 5251751797 0 125000 = true := by
  decide +kernel

private theorem partP463k17h17_13 : entry false policyP463k17h17 17 17 181010 173027 4 5051711863 0 125000 = true := by
  decide +kernel

private theorem partP463k17h17_14 : entry false policyP463k17h17 17 17 173027 167127 4 5053673915 0 125000 = true := by
  decide +kernel

private theorem partP463k17h17_15 : entry false policyP463k17h17 17 17 167127 162540 4 4851645099 0 125000 = true := by
  decide +kernel

private theorem partP463k17h17_16 : entry false policyP463k17h17 17 17 162540 158471 4 4851622501 0 125000 = true := by
  decide +kernel

private theorem partP463k17h17_17 : entry false policyP463k17h17 17 17 158471 155641 4 4851602189 0 125000 = true := by
  decide +kernel

private theorem partP463k17h17_18 : entry false policyP463k17h17 17 17 155641 152934 4 4851587907 0 125000 = true := by
  decide +kernel

private theorem partP463k17h17_20 : entry false policyP463k17h17 17 17 152934 143586 4 4651573923 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_21 : entry false policyP463k17h17 17 17 143586 136519 4 4651525361 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_22 : entry false policyP463k17h17 17 17 136519 131986 4 4651487591 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_23 : entry false policyP463k17h17 17 17 131986 128553 4 4653462849 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_24 : entry false policyP463k17h17 17 17 128553 126114 4 4673443845 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_25 : entry false policyP463k17h17 17 17 126114 124084 5 4673430175 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_26 : entry false policyP463k17h17 17 17 124084 121130 5 4673418697 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_27 : entry false policyP463k17h17 17 17 121130 117756 5 4673401823 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_28 : entry false policyP463k17h17 17 17 117756 113381 5 4673382297 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_29 : entry false policyP463k17h17 17 17 113381 109195 5 4673356557 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_30 : entry false policyP463k17h17 17 17 109195 105894 5 4673331461 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_31 : entry false policyP463k17h17 17 17 105894 102903 5 4673311329 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_32 : entry false policyP463k17h17 17 17 102903 100844 5 4675292815 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_33 : entry false policyP463k17h17 17 17 100844 99338 5 4675279913 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_34 : entry false policyP463k17h17 17 17 99338 97726 5 4675270393 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_35 : entry false policyP463k17h17 17 17 97726 96526 5 4675260123 0 62500 = true := by
  decide +kernel

private theorem partP463k17h17_37 : entry false policyP463k17h17 17 17 96526 89427 5 583721831466 0 31250 = true := by
  decide +kernel

private theorem partP463k17h17_38 : entry false policyP463k17h17 17 17 89427 79910 4 661227862400 0 31250 = true := by
  decide +kernel

private theorem partP463k17h17_39 : entry false policyP463k17h17 17 17 79910 66678 4 699559835294 0 31250 = true := by
  decide +kernel

private theorem partP463k17h17_40 : entry false policyP463k17h17 17 17 66678 49289 4 754129792012 0 31250 = true := by
  decide +kernel

private theorem partP463k17h17_41 : entry false policyP463k17h17 17 17 49289 26355 4 828303721348 0 31250 = true := by
  decide +kernel

private theorem partP463k17h17_42 : entry false policyP463k17h17 17 17 26355 0 3 654370 0 31250 = true := by
  decide +kernel

private theorem chainP463k17h17_41 : ChainAt false policyP463k17h17 17 17 49289 0 31250 :=
  ChainAt.cons partP463k17h17_41 (ChainAt.endAt partP463k17h17_42)

private theorem partP463k17h17_43 : entry false policyP463k17h17 17 17 96526 90382 5 467825674764 31250 62500 = true := by
  decide +kernel

private theorem partP463k17h17_44 : entry false policyP463k17h17 17 17 90382 81850 5 491187654140 31250 62500 = true := by
  decide +kernel

private theorem partP463k17h17_45 : entry false policyP463k17h17 17 17 81850 70625 5 524071622836 31250 62500 = true := by
  decide +kernel

private theorem partP463k17h17_46 : entry false policyP463k17h17 17 17 70625 56044 5 568151575814 31250 62500 = true := by
  decide +kernel

private theorem partP463k17h17_47 : entry false policyP463k17h17 17 17 56044 37169 5 626891500996 31250 62500 = true := by
  decide +kernel

private theorem partP463k17h17_48 : entry false policyP463k17h17 17 17 37169 12052 4 657934 31250 62500 = true := by
  decide +kernel

private theorem chainP463k17h17_49 : ChainAt false policyP463k17h17 17 17 12052 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 12052) < 31250)

private theorem chainP463k17h17_47 : ChainAt false policyP463k17h17 17 17 56044 31250 62500 :=
  ChainAt.cons partP463k17h17_47 (ChainAt.cons partP463k17h17_48 (chainP463k17h17_49))

private theorem chainP463k17h17_36 : ChainAt false policyP463k17h17 17 17 96526 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP463k17h17_37 (ChainAt.cons partP463k17h17_38 (ChainAt.cons partP463k17h17_39 (ChainAt.cons partP463k17h17_40 (chainP463k17h17_41))))) (ChainAt.cons partP463k17h17_43 (ChainAt.cons partP463k17h17_44 (ChainAt.cons partP463k17h17_45 (ChainAt.cons partP463k17h17_46 (chainP463k17h17_47)))))

private theorem chainP463k17h17_27 : ChainAt false policyP463k17h17 17 17 121130 0 62500 :=
  ChainAt.cons partP463k17h17_27 (ChainAt.cons partP463k17h17_28 (ChainAt.cons partP463k17h17_29 (ChainAt.cons partP463k17h17_30 (ChainAt.cons partP463k17h17_31 (ChainAt.cons partP463k17h17_32 (ChainAt.cons partP463k17h17_33 (ChainAt.cons partP463k17h17_34 (ChainAt.cons partP463k17h17_35 (chainP463k17h17_36)))))))))

private theorem partP463k17h17_50 : entry false policyP463k17h17 17 17 152934 139478 4 4853535771 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_51 : entry false policyP463k17h17 17 17 139478 129191 4 4853456699 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_52 : entry false policyP463k17h17 17 17 129191 119455 5 4873392921 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_53 : entry false policyP463k17h17 17 17 119455 111868 5 4873329405 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_54 : entry false policyP463k17h17 17 17 111868 105699 5 4873277465 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_55 : entry false policyP463k17h17 17 17 105699 100858 5 4875233425 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_56 : entry false policyP463k17h17 17 17 100858 96550 5 4875197587 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_57 : entry false policyP463k17h17 17 17 96550 93574 5 4875164645 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_58 : entry false policyP463k17h17 17 17 93574 91460 5 4875141261 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_59 : entry false policyP463k17h17 17 17 91460 89746 5 5075124513 62500 125000 = true := by
  decide +kernel

private theorem partP463k17h17_61 : entry false policyP463k17h17 17 17 89746 82542 5 378851484330 62500 93750 = true := by
  decide +kernel

private theorem partP463k17h17_62 : entry false policyP463k17h17 17 17 82542 73041 5 406197450690 62500 93750 = true := by
  decide +kernel

private theorem partP463k17h17_63 : entry false policyP463k17h17 17 17 73041 60800 5 442819400032 62500 93750 = true := by
  decide +kernel

private theorem partP463k17h17_64 : entry false policyP463k17h17 17 17 60800 45424 5 490985319860 62500 93750 = true := by
  decide +kernel

private theorem partP463k17h17_65 : entry false policyP463k17h17 17 17 45424 24097 5 622352 62500 93750 = true := by
  decide +kernel

private theorem chainP463k17h17_66 : ChainAt false policyP463k17h17 17 17 24097 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 24097) < 62500)

private theorem partP463k17h17_67 : entry false policyP463k17h17 17 17 89746 83949 5 265547307218 93750 125000 = true := by
  decide +kernel

private theorem partP463k17h17_68 : entry false policyP463k17h17 17 17 83949 76566 5 287215272394 93750 125000 = true := by
  decide +kernel

private theorem partP463k17h17_69 : entry false policyP463k17h17 17 17 76566 67229 5 315135221926 93750 125000 = true := by
  decide +kernel

private theorem partP463k17h17_70 : entry false policyP463k17h17 17 17 67229 55414 5 350983144166 93750 125000 = true := by
  decide +kernel

private theorem partP463k17h17_71 : entry false policyP463k17h17 17 17 55414 37234 5 606964 93750 125000 = true := by
  decide +kernel

private theorem chainP463k17h17_72 : ChainAt false policyP463k17h17 17 17 37234 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 37234) < 93750)

private theorem chainP463k17h17_60 : ChainAt false policyP463k17h17 17 17 89746 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP463k17h17_61 (ChainAt.cons partP463k17h17_62 (ChainAt.cons partP463k17h17_63 (ChainAt.cons partP463k17h17_64 (ChainAt.cons partP463k17h17_65 (chainP463k17h17_66)))))) (ChainAt.cons partP463k17h17_67 (ChainAt.cons partP463k17h17_68 (ChainAt.cons partP463k17h17_69 (ChainAt.cons partP463k17h17_70 (ChainAt.cons partP463k17h17_71 (chainP463k17h17_72))))))

private theorem chainP463k17h17_57 : ChainAt false policyP463k17h17 17 17 96550 62500 125000 :=
  ChainAt.cons partP463k17h17_57 (ChainAt.cons partP463k17h17_58 (ChainAt.cons partP463k17h17_59 (chainP463k17h17_60)))

private theorem chainP463k17h17_19 : ChainAt false policyP463k17h17 17 17 152934 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP463k17h17_20 (ChainAt.cons partP463k17h17_21 (ChainAt.cons partP463k17h17_22 (ChainAt.cons partP463k17h17_23 (ChainAt.cons partP463k17h17_24 (ChainAt.cons partP463k17h17_25 (ChainAt.cons partP463k17h17_26 (chainP463k17h17_27)))))))) (ChainAt.cons partP463k17h17_50 (ChainAt.cons partP463k17h17_51 (ChainAt.cons partP463k17h17_52 (ChainAt.cons partP463k17h17_53 (ChainAt.cons partP463k17h17_54 (ChainAt.cons partP463k17h17_55 (ChainAt.cons partP463k17h17_56 (chainP463k17h17_57))))))))

private theorem chainP463k17h17_13 : ChainAt false policyP463k17h17 17 17 181010 0 125000 :=
  ChainAt.cons partP463k17h17_13 (ChainAt.cons partP463k17h17_14 (ChainAt.cons partP463k17h17_15 (ChainAt.cons partP463k17h17_16 (ChainAt.cons partP463k17h17_17 (ChainAt.cons partP463k17h17_18 (chainP463k17h17_19))))))

private theorem partP463k17h17_73 : entry false policyP463k17h17 17 17 201377 183368 4 5453771921 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_74 : entry false policyP463k17h17 17 17 183368 169487 4 5253673189 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_75 : entry false policyP463k17h17 17 17 169487 159417 4 5053592079 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_76 : entry false policyP463k17h17 17 17 159417 151338 4 5053530161 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_77 : entry false policyP463k17h17 17 17 151338 141912 4 5053478211 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_78 : entry false policyP463k17h17 17 17 141912 133135 4 5053414651 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_79 : entry false policyP463k17h17 17 17 133135 126766 4 5053352143 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_80 : entry false policyP463k17h17 17 17 126766 122078 5 5055304449 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_81 : entry false policyP463k17h17 17 17 122078 117989 5 5075267919 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_82 : entry false policyP463k17h17 17 17 117989 114946 5 5075234921 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_83 : entry false policyP463k17h17 17 17 114946 111650 5 5075209621 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_84 : entry false policyP463k17h17 17 17 111650 109150 5 5075181433 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_85 : entry false policyP463k17h17 17 17 109150 107280 5 5075159465 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_86 : entry false policyP463k17h17 17 17 107280 105324 5 5075142675 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_87 : entry false policyP463k17h17 17 17 105324 103317 5 5075124763 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_88 : entry false policyP463k17h17 17 17 103317 101287 5 5075105991 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_89 : entry false policyP463k17h17 17 17 101287 99082 5 5075086569 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_90 : entry false policyP463k17h17 17 17 99082 96940 5 5075064943 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_91 : entry false policyP463k17h17 17 17 96940 94739 5 5075043363 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_92 : entry false policyP463k17h17 17 17 94739 92807 5 5075020553 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_93 : entry false policyP463k17h17 17 17 92807 90859 5 5074999949 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_94 : entry false policyP463k17h17 17 17 90859 88623 5 5074978577 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_95 : entry false policyP463k17h17 17 17 88623 86613 5 5074953233 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_96 : entry false policyP463k17h17 17 17 86613 84517 5 5094929655 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_97 : entry false policyP463k17h17 17 17 84517 82601 5 5094904123 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_98 : entry false policyP463k17h17 17 17 82601 80830 5 5094879867 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_99 : entry false policyP463k17h17 17 17 80830 78213 5 851474 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_100 : entry false policyP463k17h17 17 17 78213 73613 5 815276 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_101 : entry false policyP463k17h17 17 17 73613 65378 5 745214 125000 250000 = true := by
  decide +kernel

private theorem partP463k17h17_102 : entry false policyP463k17h17 17 17 65378 49597 5 245002829470 125000 250000 = true := by
  decide +kernel

private theorem chainP463k17h17_103 : ChainAt false policyP463k17h17 17 17 49597 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 49597) < 125000)

private theorem chainP463k17h17_89 : ChainAt false policyP463k17h17 17 17 101287 125000 250000 :=
  ChainAt.cons partP463k17h17_89 (ChainAt.cons partP463k17h17_90 (ChainAt.cons partP463k17h17_91 (ChainAt.cons partP463k17h17_92 (ChainAt.cons partP463k17h17_93 (ChainAt.cons partP463k17h17_94 (ChainAt.cons partP463k17h17_95 (ChainAt.cons partP463k17h17_96 (ChainAt.cons partP463k17h17_97 (ChainAt.cons partP463k17h17_98 (ChainAt.cons partP463k17h17_99 (ChainAt.cons partP463k17h17_100 (ChainAt.cons partP463k17h17_101 (ChainAt.cons partP463k17h17_102 (chainP463k17h17_103))))))))))))))

private theorem chainP463k17h17_75 : ChainAt false policyP463k17h17 17 17 169487 125000 250000 :=
  ChainAt.cons partP463k17h17_75 (ChainAt.cons partP463k17h17_76 (ChainAt.cons partP463k17h17_77 (ChainAt.cons partP463k17h17_78 (ChainAt.cons partP463k17h17_79 (ChainAt.cons partP463k17h17_80 (ChainAt.cons partP463k17h17_81 (ChainAt.cons partP463k17h17_82 (ChainAt.cons partP463k17h17_83 (ChainAt.cons partP463k17h17_84 (ChainAt.cons partP463k17h17_85 (ChainAt.cons partP463k17h17_86 (ChainAt.cons partP463k17h17_87 (ChainAt.cons partP463k17h17_88 (chainP463k17h17_89))))))))))))))

private theorem chainP463k17h17_10 : ChainAt false policyP463k17h17 17 17 201377 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP463k17h17_11 (ChainAt.cons partP463k17h17_12 (chainP463k17h17_13))) (ChainAt.cons partP463k17h17_73 (ChainAt.cons partP463k17h17_74 (chainP463k17h17_75)))

private theorem partP463k17h17_104 : entry false policyP463k17h17 17 17 233745 208093 4 1915647 250000 500000 = true := by
  decide +kernel

private theorem partP463k17h17_105 : entry false policyP463k17h17 17 17 208093 191817 4 5855767633 250000 500000 = true := by
  decide +kernel

private theorem partP463k17h17_106 : entry false policyP463k17h17 17 17 191817 182282 4 5453658963 250000 500000 = true := by
  decide +kernel

private theorem partP463k17h17_107 : entry false policyP463k17h17 17 17 182282 171127 4 5453590505 250000 500000 = true := by
  decide +kernel

private theorem partP463k17h17_108 : entry false policyP463k17h17 17 17 171127 154953 4 5255504253 250000 500000 = true := by
  decide +kernel

private theorem partP463k17h17_109 : entry false policyP463k17h17 17 17 154953 138452 4 5255364217 250000 500000 = true := by
  decide +kernel

private theorem partP463k17h17_110 : entry false policyP463k17h17 17 17 138452 121141 5 5255192335 250000 500000 = true := by
  decide +kernel

private theorem partP463k17h17_111 : entry false policyP463k17h17 17 17 121141 103966 5 938887 250000 500000 = true := by
  decide +kernel

private theorem chainP463k17h17_112 : ChainAt false policyP463k17h17 17 17 103966 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 103966) < 250000)

private theorem chainP463k17h17_111 : ChainAt false policyP463k17h17 17 17 121141 250000 500000 :=
  ChainAt.cons partP463k17h17_111 (chainP463k17h17_112)

private theorem chainP463k17h17_5 : ChainAt false policyP463k17h17 17 17 233745 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP463k17h17_6 (ChainAt.cons partP463k17h17_7 (ChainAt.cons partP463k17h17_8 (ChainAt.cons partP463k17h17_9 (chainP463k17h17_10))))) (ChainAt.cons partP463k17h17_104 (ChainAt.cons partP463k17h17_105 (ChainAt.cons partP463k17h17_106 (ChainAt.cons partP463k17h17_107 (ChainAt.cons partP463k17h17_108 (ChainAt.cons partP463k17h17_109 (ChainAt.cons partP463k17h17_110 (chainP463k17h17_111))))))))

private theorem partP463k17h17_113 : entry false policyP463k17h17 17 17 254000 221850 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP463k17h17_114 : entry false policyP463k17h17 17 17 221850 185481 4 1746353 500000 1000000 = true := by
  decide +kernel

private theorem chainP463k17h17_115 : ChainAt false policyP463k17h17 17 17 185481 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 185481) < 500000)

private theorem chainP463k17h17_0 : ChainAt false policyP463k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP463k17h17_1 (ChainAt.cons partP463k17h17_2 (ChainAt.cons partP463k17h17_3 (ChainAt.cons partP463k17h17_4 (chainP463k17h17_5))))) (ChainAt.cons partP463k17h17_113 (ChainAt.cons partP463k17h17_114 (chainP463k17h17_115)))

private theorem coverP463k17h17 : Covers false policyP463k17h17 17 17 :=
  chainP463k17h17_0

theorem rangeP463k17h17 : Section false 463 474 17 17 :=
  section_of (N:=463) (M:=474) (k:=17) (H:=17) (p:=12706) (u:=100645) (P:=32967) coverP463k17h17 tollP463k17h17 gainP463k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
