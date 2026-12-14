module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 450 to 462, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP450k15h15 : Mid.Policy := ⟨450, 462, 36, 15, 12175, 98826, false⟩

private theorem gainP450k15h15 : WorstPoint.Gram.checkGain false 15 28904 450 13 = true := by
  decide +kernel

private theorem tollP450k15h15 : WorstPoint.crestToll policyP450k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP450k15h15_1 : entry false policyP450k15h15 15 15 254000 244755 3 1999 0 500000 = true := by
  decide +kernel

private theorem partP450k15h15_3 : entry false policyP450k15h15 15 15 244755 230161 3 1983911 0 250000 = true := by
  decide +kernel

private theorem partP450k15h15_4 : entry false policyP450k15h15 15 15 230161 215552 3 5451929455 0 250000 = true := by
  decide +kernel

private theorem partP450k15h15_5 : entry false policyP450k15h15 15 15 215552 206814 3 5251867355 0 250000 = true := by
  decide +kernel

private theorem partP450k15h15_6 : entry false policyP450k15h15 15 15 206814 202704 3 5251829325 0 250000 = true := by
  decide +kernel

private theorem partP450k15h15_7 : entry false policyP450k15h15 15 15 202704 200519 3 5251811159 0 250000 = true := by
  decide +kernel

private theorem partP450k15h15_9 : entry false policyP450k15h15 15 15 200519 187642 3 5051801225 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_10 : entry false policyP450k15h15 15 15 187642 179127 3 4851742559 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_11 : entry false policyP450k15h15 15 15 179127 170635 3 4651702587 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_12 : entry false policyP450k15h15 15 15 170635 164325 3 4651661971 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_13 : entry false policyP450k15h15 15 15 164325 158003 3 4451630933 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_14 : entry false policyP450k15h15 15 15 158003 153982 4 4451599435 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_15 : entry false policyP450k15h15 15 15 153982 151292 4 4451579073 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_16 : entry false policyP450k15h15 15 15 151292 148235 4 4451565303 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_17 : entry false policyP450k15h15 15 15 148235 145521 4 4451549503 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_18 : entry false policyP450k15h15 15 15 145521 143351 4 4451535341 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_19 : entry false policyP450k15h15 15 15 143351 141307 4 4451523921 0 125000 = true := by
  decide +kernel

private theorem partP450k15h15_21 : entry false policyP450k15h15 15 15 141307 129563 4 4251512885 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_22 : entry false policyP450k15h15 15 15 129563 119736 4 4251449047 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_23 : entry false policyP450k15h15 15 15 119736 108666 4 4451393567 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_24 : entry false policyP450k15h15 15 15 108666 97956 4 4471328053 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_25 : entry false policyP450k15h15 15 15 97956 90474 4 4471261389 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_26 : entry false policyP450k15h15 15 15 90474 84686 4 4473212629 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_27 : entry false policyP450k15h15 15 15 84686 80579 4 4473173509 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_28 : entry false policyP450k15h15 15 15 80579 77914 4 4473144931 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_29 : entry false policyP450k15h15 15 15 77914 76302 4 4473125997 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_30 : entry false policyP450k15h15 15 15 76302 74988 4 4473114387 0 62500 = true := by
  decide +kernel

private theorem partP450k15h15_32 : entry false policyP450k15h15 15 15 74988 70566 5 4293104651 0 31250 = true := by
  decide +kernel

private theorem partP450k15h15_33 : entry false policyP450k15h15 15 15 70566 67275 5 4293071865 0 31250 = true := by
  decide +kernel

private theorem partP450k15h15_34 : entry false policyP450k15h15 15 15 67275 64482 5 4293046791 0 31250 = true := by
  decide +kernel

private theorem partP450k15h15_35 : entry false policyP450k15h15 15 15 64482 62099 5 4293025027 0 31250 = true := by
  decide +kernel

private theorem partP450k15h15_36 : entry false policyP450k15h15 15 15 62099 60121 5 4293006081 0 31250 = true := by
  decide +kernel

private theorem partP450k15h15_37 : entry false policyP450k15h15 15 15 60121 58773 5 4292990077 0 31250 = true := by
  decide +kernel

private theorem partP450k15h15_38 : entry false policyP450k15h15 15 15 58773 57556 5 4292979019 0 31250 = true := by
  decide +kernel

private theorem partP450k15h15_40 : entry false policyP450k15h15 15 15 57556 55336 5 4292968927 0 15625 = true := by
  decide +kernel

private theorem partP450k15h15_41 : entry false policyP450k15h15 15 15 55336 53562 4 811311757256 0 15625 = true := by
  decide +kernel

private theorem partP450k15h15_42 : entry false policyP450k15h15 15 15 53562 50583 4 818975749714 0 15625 = true := by
  decide +kernel

private theorem partP450k15h15_43 : entry false policyP450k15h15 15 15 50583 45805 4 831919736546 0 15625 = true := by
  decide +kernel

private theorem partP450k15h15_44 : entry false policyP450k15h15 15 15 45805 38066 4 852873713958 0 15625 = true := by
  decide +kernel

private theorem partP450k15h15_45 : entry false policyP450k15h15 15 15 38066 25151 4 887333672754 0 15625 = true := by
  decide +kernel

private theorem partP450k15h15_46 : entry false policyP450k15h15 15 15 25151 3685 4 946379585742 0 15625 = true := by
  decide +kernel

private theorem partP450k15h15_47 : entry false policyP450k15h15 15 15 3685 0 2 247818 0 15625 = true := by
  decide +kernel

private theorem chainP450k15h15_41 : ChainAt false policyP450k15h15 15 15 55336 0 15625 :=
  ChainAt.cons partP450k15h15_41 (ChainAt.cons partP450k15h15_42 (ChainAt.cons partP450k15h15_43 (ChainAt.cons partP450k15h15_44 (ChainAt.cons partP450k15h15_45 (ChainAt.cons partP450k15h15_46 (ChainAt.endAt partP450k15h15_47))))))

private theorem partP450k15h15_48 : entry false policyP450k15h15 15 15 57556 54847 5 4292933221 15625 31250 = true := by
  decide +kernel

private theorem partP450k15h15_49 : entry false policyP450k15h15 15 15 54847 52904 5 4294908607 15625 31250 = true := by
  decide +kernel

private theorem partP450k15h15_50 : entry false policyP450k15h15 15 15 52904 51117 4 761581647796 15625 31250 = true := by
  decide +kernel

private theorem partP450k15h15_51 : entry false policyP450k15h15 15 15 51117 48204 4 769269638494 15625 31250 = true := by
  decide +kernel

private theorem partP450k15h15_52 : entry false policyP450k15h15 15 15 48204 43550 4 781869622632 15625 31250 = true := by
  decide +kernel

private theorem partP450k15h15_53 : entry false policyP450k15h15 15 15 43550 36053 4 802183595254 15625 31250 = true := by
  decide +kernel

private theorem partP450k15h15_54 : entry false policyP450k15h15 15 15 36053 23743 4 835387544560 15625 31250 = true := by
  decide +kernel

private theorem partP450k15h15_55 : entry false policyP450k15h15 15 15 23743 2129 4 542082 15625 31250 = true := by
  decide +kernel

private theorem chainP450k15h15_56 : ChainAt false policyP450k15h15 15 15 2129 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 2129) < 15625)

private theorem chainP450k15h15_49 : ChainAt false policyP450k15h15 15 15 54847 15625 31250 :=
  ChainAt.cons partP450k15h15_49 (ChainAt.cons partP450k15h15_50 (ChainAt.cons partP450k15h15_51 (ChainAt.cons partP450k15h15_52 (ChainAt.cons partP450k15h15_53 (ChainAt.cons partP450k15h15_54 (ChainAt.cons partP450k15h15_55 (chainP450k15h15_56)))))))

private theorem chainP450k15h15_39 : ChainAt false policyP450k15h15 15 15 57556 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partP450k15h15_40 (chainP450k15h15_41)) (ChainAt.cons partP450k15h15_48 (chainP450k15h15_49))

private theorem partP450k15h15_57 : entry false policyP450k15h15 15 15 74988 69036 5 4473048557 31250 62500 = true := by
  decide +kernel

private theorem partP450k15h15_58 : entry false policyP450k15h15 15 15 69036 63934 5 4492998537 31250 62500 = true := by
  decide +kernel

private theorem partP450k15h15_59 : entry false policyP450k15h15 15 15 63934 59922 5 4492953385 31250 62500 = true := by
  decide +kernel

private theorem partP450k15h15_60 : entry false policyP450k15h15 15 15 59922 56725 5 4494916187 31250 62500 = true := by
  decide +kernel

private theorem partP450k15h15_61 : entry false policyP450k15h15 15 15 56725 54101 5 4494885327 31250 62500 = true := by
  decide +kernel

private theorem partP450k15h15_62 : entry false policyP450k15h15 15 15 54101 52263 5 4494859093 31250 62500 = true := by
  decide +kernel

private theorem partP450k15h15_63 : entry false policyP450k15h15 15 15 52263 50823 5 4494840185 31250 62500 = true := by
  decide +kernel

private theorem partP450k15h15_64 : entry false policyP450k15h15 15 15 50823 49590 5 4494825039 31250 62500 = true := by
  decide +kernel

private theorem partP450k15h15_66 : entry false policyP450k15h15 15 15 49590 45876 4 715949523278 31250 46875 = true := by
  decide +kernel

private theorem partP450k15h15_67 : entry false policyP450k15h15 15 15 45876 39976 4 731929497944 31250 46875 = true := by
  decide +kernel

private theorem partP450k15h15_68 : entry false policyP450k15h15 15 15 39976 30371 4 757601452414 31250 46875 = true := by
  decide +kernel

private theorem partP450k15h15_69 : entry false policyP450k15h15 15 15 30371 14205 4 557238 31250 46875 = true := by
  decide +kernel

private theorem chainP450k15h15_70 : ChainAt false policyP450k15h15 15 15 14205 31250 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 14205) < 31250)

private theorem chainP450k15h15_66 : ChainAt false policyP450k15h15 15 15 49590 31250 46875 :=
  ChainAt.cons partP450k15h15_66 (ChainAt.cons partP450k15h15_67 (ChainAt.cons partP450k15h15_68 (ChainAt.cons partP450k15h15_69 (chainP450k15h15_70))))

private theorem partP450k15h15_71 : entry false policyP450k15h15 15 15 49590 45654 5 4494756873 46875 62500 = true := by
  decide +kernel

private theorem partP450k15h15_72 : entry false policyP450k15h15 15 15 45654 40784 4 673277375560 46875 62500 = true := by
  decide +kernel

private theorem partP450k15h15_73 : entry false policyP450k15h15 15 15 40784 32882 4 694247328098 46875 62500 = true := by
  decide +kernel

private theorem partP450k15h15_74 : entry false policyP450k15h15 15 15 32882 18648 4 498628 46875 62500 = true := by
  decide +kernel

private theorem chainP450k15h15_75 : ChainAt false policyP450k15h15 15 15 18648 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 18648) < 46875)

private theorem chainP450k15h15_71 : ChainAt false policyP450k15h15 15 15 49590 46875 62500 :=
  ChainAt.cons partP450k15h15_71 (ChainAt.cons partP450k15h15_72 (ChainAt.cons partP450k15h15_73 (ChainAt.cons partP450k15h15_74 (chainP450k15h15_75))))

private theorem chainP450k15h15_65 : ChainAt false policyP450k15h15 15 15 49590 31250 62500 :=
  ChainAt.split (mid:=46875) (chainP450k15h15_66) (chainP450k15h15_71)

private theorem chainP450k15h15_31 : ChainAt false policyP450k15h15 15 15 74988 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP450k15h15_32 (ChainAt.cons partP450k15h15_33 (ChainAt.cons partP450k15h15_34 (ChainAt.cons partP450k15h15_35 (ChainAt.cons partP450k15h15_36 (ChainAt.cons partP450k15h15_37 (ChainAt.cons partP450k15h15_38 (chainP450k15h15_39)))))))) (ChainAt.cons partP450k15h15_57 (ChainAt.cons partP450k15h15_58 (ChainAt.cons partP450k15h15_59 (ChainAt.cons partP450k15h15_60 (ChainAt.cons partP450k15h15_61 (ChainAt.cons partP450k15h15_62 (ChainAt.cons partP450k15h15_63 (ChainAt.cons partP450k15h15_64 (chainP450k15h15_65)))))))))

private theorem chainP450k15h15_27 : ChainAt false policyP450k15h15 15 15 84686 0 62500 :=
  ChainAt.cons partP450k15h15_27 (ChainAt.cons partP450k15h15_28 (ChainAt.cons partP450k15h15_29 (ChainAt.cons partP450k15h15_30 (chainP450k15h15_31))))

private theorem partP450k15h15_76 : entry false policyP450k15h15 15 15 141307 125819 4 4451467319 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_77 : entry false policyP450k15h15 15 15 125819 109807 4 4651371069 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_78 : entry false policyP450k15h15 15 15 109807 97253 4 4673262741 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_79 : entry false policyP450k15h15 15 15 97253 87680 4 4673169891 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_80 : entry false policyP450k15h15 15 15 87680 80660 4 4673093061 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_81 : entry false policyP450k15h15 15 15 80660 76088 4 4673032553 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_82 : entry false policyP450k15h15 15 15 76088 72920 5 4672990847 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_83 : entry false policyP450k15h15 15 15 72920 70313 5 4672960715 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_84 : entry false policyP450k15h15 15 15 70313 68044 5 4672935069 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_85 : entry false policyP450k15h15 15 15 68044 65913 5 4672912061 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_86 : entry false policyP450k15h15 15 15 65913 64260 5 4694889833 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_87 : entry false policyP450k15h15 15 15 64260 62981 5 4694872113 62500 125000 = true := by
  decide +kernel

private theorem partP450k15h15_89 : entry false policyP450k15h15 15 15 62981 57508 5 4694858105 62500 93750 = true := by
  decide +kernel

private theorem partP450k15h15_90 : entry false policyP450k15h15 15 15 57508 52982 5 4694794811 62500 93750 = true := by
  decide +kernel

private theorem partP450k15h15_91 : entry false policyP450k15h15 15 15 52982 49488 5 4694737471 62500 93750 = true := by
  decide +kernel

private theorem partP450k15h15_92 : entry false policyP450k15h15 15 15 49488 46654 5 4694689163 62500 93750 = true := by
  decide +kernel

private theorem partP450k15h15_93 : entry false policyP450k15h15 15 15 46654 44258 5 4694646643 62500 93750 = true := by
  decide +kernel

private theorem partP450k15h15_94 : entry false policyP450k15h15 15 15 44258 41277 4 603026 62500 93750 = true := by
  decide +kernel

private theorem partP450k15h15_95 : entry false policyP450k15h15 15 15 41277 34705 4 549592 62500 93750 = true := by
  decide +kernel

private theorem partP450k15h15_96 : entry false policyP450k15h15 15 15 34705 19747 4 396280 62500 93750 = true := by
  decide +kernel

private theorem chainP450k15h15_97 : ChainAt false policyP450k15h15 15 15 19747 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 19747) < 62500)

private theorem chainP450k15h15_96 : ChainAt false policyP450k15h15 15 15 34705 62500 93750 :=
  ChainAt.cons partP450k15h15_96 (chainP450k15h15_97)

private theorem partP450k15h15_98 : entry false policyP450k15h15 15 15 62981 55659 5 4894738555 93750 125000 = true := by
  decide +kernel

private theorem partP450k15h15_99 : entry false policyP450k15h15 15 15 55659 47787 5 4894616563 93750 125000 = true := by
  decide +kernel

private theorem partP450k15h15_100 : entry false policyP450k15h15 15 15 47787 36817 5 4694420239 93750 125000 = true := by
  decide +kernel

private theorem chainP450k15h15_101 : ChainAt false policyP450k15h15 15 15 36817 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 36817) < 93750)

private theorem chainP450k15h15_88 : ChainAt false policyP450k15h15 15 15 62981 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP450k15h15_89 (ChainAt.cons partP450k15h15_90 (ChainAt.cons partP450k15h15_91 (ChainAt.cons partP450k15h15_92 (ChainAt.cons partP450k15h15_93 (ChainAt.cons partP450k15h15_94 (ChainAt.cons partP450k15h15_95 (chainP450k15h15_96)))))))) (ChainAt.cons partP450k15h15_98 (ChainAt.cons partP450k15h15_99 (ChainAt.cons partP450k15h15_100 (chainP450k15h15_101))))

private theorem chainP450k15h15_82 : ChainAt false policyP450k15h15 15 15 76088 62500 125000 :=
  ChainAt.cons partP450k15h15_82 (ChainAt.cons partP450k15h15_83 (ChainAt.cons partP450k15h15_84 (ChainAt.cons partP450k15h15_85 (ChainAt.cons partP450k15h15_86 (ChainAt.cons partP450k15h15_87 (chainP450k15h15_88))))))

private theorem chainP450k15h15_20 : ChainAt false policyP450k15h15 15 15 141307 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP450k15h15_21 (ChainAt.cons partP450k15h15_22 (ChainAt.cons partP450k15h15_23 (ChainAt.cons partP450k15h15_24 (ChainAt.cons partP450k15h15_25 (ChainAt.cons partP450k15h15_26 (chainP450k15h15_27))))))) (ChainAt.cons partP450k15h15_76 (ChainAt.cons partP450k15h15_77 (ChainAt.cons partP450k15h15_78 (ChainAt.cons partP450k15h15_79 (ChainAt.cons partP450k15h15_80 (ChainAt.cons partP450k15h15_81 (chainP450k15h15_82)))))))

private theorem chainP450k15h15_13 : ChainAt false policyP450k15h15 15 15 164325 0 125000 :=
  ChainAt.cons partP450k15h15_13 (ChainAt.cons partP450k15h15_14 (ChainAt.cons partP450k15h15_15 (ChainAt.cons partP450k15h15_16 (ChainAt.cons partP450k15h15_17 (ChainAt.cons partP450k15h15_18 (ChainAt.cons partP450k15h15_19 (chainP450k15h15_20)))))))

private theorem partP450k15h15_102 : entry false policyP450k15h15 15 15 200519 183841 3 5051766971 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_103 : entry false policyP450k15h15 15 15 183841 169774 4 4851675463 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_104 : entry false policyP450k15h15 15 15 169774 158109 4 4651593401 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_105 : entry false policyP450k15h15 15 15 158109 148101 4 4651521493 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_106 : entry false policyP450k15h15 15 15 148101 133918 4 4651456363 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_107 : entry false policyP450k15h15 15 15 133918 120760 4 4851357663 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_108 : entry false policyP450k15h15 15 15 120760 109919 4 4853257181 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_109 : entry false policyP450k15h15 15 15 109919 101909 4 5053166257 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_110 : entry false policyP450k15h15 15 15 101909 93992 4 5075092569 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_111 : entry false policyP450k15h15 15 15 93992 86101 4 5075012653 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_112 : entry false policyP450k15h15 15 15 86101 78392 4 4874923289 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_113 : entry false policyP450k15h15 15 15 78392 69098 5 4874822701 125000 250000 = true := by
  decide +kernel

private theorem partP450k15h15_114 : entry false policyP450k15h15 15 15 69098 56848 5 4894669857 125000 250000 = true := by
  decide +kernel

private theorem chainP450k15h15_115 : ChainAt false policyP450k15h15 15 15 56848 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 56848) < 125000)

private theorem chainP450k15h15_106 : ChainAt false policyP450k15h15 15 15 148101 125000 250000 :=
  ChainAt.cons partP450k15h15_106 (ChainAt.cons partP450k15h15_107 (ChainAt.cons partP450k15h15_108 (ChainAt.cons partP450k15h15_109 (ChainAt.cons partP450k15h15_110 (ChainAt.cons partP450k15h15_111 (ChainAt.cons partP450k15h15_112 (ChainAt.cons partP450k15h15_113 (ChainAt.cons partP450k15h15_114 (chainP450k15h15_115)))))))))

private theorem chainP450k15h15_8 : ChainAt false policyP450k15h15 15 15 200519 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP450k15h15_9 (ChainAt.cons partP450k15h15_10 (ChainAt.cons partP450k15h15_11 (ChainAt.cons partP450k15h15_12 (chainP450k15h15_13))))) (ChainAt.cons partP450k15h15_102 (ChainAt.cons partP450k15h15_103 (ChainAt.cons partP450k15h15_104 (ChainAt.cons partP450k15h15_105 (chainP450k15h15_106)))))

private theorem partP450k15h15_116 : entry false policyP450k15h15 15 15 244755 217757 3 1976763 250000 500000 = true := by
  decide +kernel

private theorem partP450k15h15_117 : entry false policyP450k15h15 15 15 217757 198095 3 5651827509 250000 500000 = true := by
  decide +kernel

private theorem partP450k15h15_118 : entry false policyP450k15h15 15 15 198095 186870 4 5251701689 250000 500000 = true := by
  decide +kernel

private theorem partP450k15h15_119 : entry false policyP450k15h15 15 15 186870 181000 4 5251623769 250000 500000 = true := by
  decide +kernel

private theorem partP450k15h15_120 : entry false policyP450k15h15 15 15 181000 170924 4 5051580565 250000 500000 = true := by
  decide +kernel

private theorem partP450k15h15_121 : entry false policyP450k15h15 15 15 170924 153072 4 5051502415 250000 500000 = true := by
  decide +kernel

private theorem partP450k15h15_122 : entry false policyP450k15h15 15 15 153072 138297 4 1341155 250000 500000 = true := by
  decide +kernel

private theorem partP450k15h15_123 : entry false policyP450k15h15 15 15 138297 121332 4 1185261 250000 500000 = true := by
  decide +kernel

private theorem partP450k15h15_124 : entry false policyP450k15h15 15 15 121332 100415 4 942395 250000 500000 = true := by
  decide +kernel

private theorem chainP450k15h15_125 : ChainAt false policyP450k15h15 15 15 100415 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 100415) < 250000)

private theorem chainP450k15h15_2 : ChainAt false policyP450k15h15 15 15 244755 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP450k15h15_3 (ChainAt.cons partP450k15h15_4 (ChainAt.cons partP450k15h15_5 (ChainAt.cons partP450k15h15_6 (ChainAt.cons partP450k15h15_7 (chainP450k15h15_8)))))) (ChainAt.cons partP450k15h15_116 (ChainAt.cons partP450k15h15_117 (ChainAt.cons partP450k15h15_118 (ChainAt.cons partP450k15h15_119 (ChainAt.cons partP450k15h15_120 (ChainAt.cons partP450k15h15_121 (ChainAt.cons partP450k15h15_122 (ChainAt.cons partP450k15h15_123 (ChainAt.cons partP450k15h15_124 (chainP450k15h15_125))))))))))

private theorem partP450k15h15_126 : entry false policyP450k15h15 15 15 254000 223421 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP450k15h15_127 : entry false policyP450k15h15 15 15 223421 185627 4 1763115 500000 1000000 = true := by
  decide +kernel

private theorem chainP450k15h15_128 : ChainAt false policyP450k15h15 15 15 185627 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 185627) < 500000)

private theorem chainP450k15h15_0 : ChainAt false policyP450k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP450k15h15_1 (chainP450k15h15_2)) (ChainAt.cons partP450k15h15_126 (ChainAt.cons partP450k15h15_127 (chainP450k15h15_128)))

private theorem coverP450k15h15 : Covers false policyP450k15h15 15 15 :=
  chainP450k15h15_0

theorem rangeP450k15h15 : Section false 450 462 15 15 :=
  section_of (N:=450) (M:=462) (k:=15) (H:=15) (p:=12175) (u:=98826) (P:=28904) coverP450k15h15 tollP450k15h15 gainP450k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
