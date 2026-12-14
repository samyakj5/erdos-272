module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 450 to 462, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP450k14h14 : Mid.Policy := ⟨450, 462, 36, 14, 11395, 97731, false⟩

private theorem gainP450k14h14 : WorstPoint.Gram.checkGain false 14 26880 450 13 = true := by
  decide +kernel

private theorem tollP450k14h14 : WorstPoint.crestToll policyP450k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP450k14h14_1 : entry false policyP450k14h14 14 14 254000 242226 2 1999 0 500000 = true := by
  decide +kernel

private theorem partP450k14h14_2 : entry false policyP450k14h14 14 14 242226 239600 3 1973661 0 500000 = true := by
  decide +kernel

private theorem partP450k14h14_3 : entry false policyP450k14h14 14 14 239600 237450 3 1962961 0 500000 = true := by
  decide +kernel

private theorem partP450k14h14_5 : entry false policyP450k14h14 14 14 237450 222323 3 1954155 0 250000 = true := by
  decide +kernel

private theorem partP450k14h14_6 : entry false policyP450k14h14 14 14 222323 205677 3 5451896497 0 250000 = true := by
  decide +kernel

private theorem partP450k14h14_7 : entry false policyP450k14h14 14 14 205677 197138 3 5251824317 0 250000 = true := by
  decide +kernel

private theorem partP450k14h14_8 : entry false policyP450k14h14 14 14 197138 191789 3 5049786059 0 250000 = true := by
  decide +kernel

private theorem partP450k14h14_9 : entry false policyP450k14h14 14 14 191789 189208 3 5049761799 0 250000 = true := by
  decide +kernel

private theorem partP450k14h14_10 : entry false policyP450k14h14 14 14 189208 187896 3 5049749971 0 250000 = true := by
  decide +kernel

private theorem partP450k14h14_12 : entry false policyP450k14h14 14 14 187896 174141 3 4849743729 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_13 : entry false policyP450k14h14 14 14 174141 160644 3 4649678859 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_14 : entry false policyP450k14h14 14 14 160644 149737 3 4449612667 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_15 : entry false policyP450k14h14 14 14 149737 141042 3 4249557085 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_16 : entry false policyP450k14h14 14 14 141042 133918 3 4249511473 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_17 : entry false policyP450k14h14 14 14 133918 128535 3 4249473043 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_18 : entry false policyP450k14h14 14 14 128535 123669 3 4251443323 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_19 : entry false policyP450k14h14 14 14 123669 115777 3 4251415917 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_20 : entry false policyP450k14h14 14 14 115777 107694 3 4251370293 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_21 : entry false policyP450k14h14 14 14 107694 99193 4 4251321923 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_22 : entry false policyP450k14h14 14 14 99193 92139 4 4451269249 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_23 : entry false policyP450k14h14 14 14 92139 86393 4 4471223649 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_24 : entry false policyP450k14h14 14 14 86393 81836 4 4471185179 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_25 : entry false policyP450k14h14 14 14 81836 78624 4 4471153751 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_26 : entry false policyP450k14h14 14 14 78624 76104 4 4471131071 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_27 : entry false policyP450k14h14 14 14 76104 74182 4 4471112951 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_28 : entry false policyP450k14h14 14 14 74182 72962 4 4471098927 0 125000 = true := by
  decide +kernel

private theorem partP450k14h14_30 : entry false policyP450k14h14 14 14 72962 65296 4 4271089731 0 62500 = true := by
  decide +kernel

private theorem partP450k14h14_31 : entry false policyP450k14h14 14 14 65296 59752 4 4273031397 0 62500 = true := by
  decide +kernel

private theorem partP450k14h14_32 : entry false policyP450k14h14 14 14 59752 55804 4 4272987043 0 62500 = true := by
  decide +kernel

private theorem partP450k14h14_33 : entry false policyP450k14h14 14 14 55804 53302 4 4292954209 0 62500 = true := by
  decide +kernel

private theorem partP450k14h14_34 : entry false policyP450k14h14 14 14 53302 51315 4 4292932783 0 62500 = true := by
  decide +kernel

private theorem partP450k14h14_36 : entry false policyP450k14h14 14 14 51315 47278 4 4092915207 0 31250 = true := by
  decide +kernel

private theorem partP450k14h14_37 : entry false policyP450k14h14 14 14 47278 44736 4 4092878835 0 31250 = true := by
  decide +kernel

private theorem partP450k14h14_38 : entry false policyP450k14h14 14 14 44736 42857 4 3892854929 0 31250 = true := by
  decide +kernel

private theorem partP450k14h14_39 : entry false policyP450k14h14 14 14 42857 41508 4 3892836971 0 31250 = true := by
  decide +kernel

private theorem partP450k14h14_41 : entry false policyP450k14h14 14 14 41508 39229 4 3892823835 0 15625 = true := by
  decide +kernel

private theorem partP450k14h14_42 : entry false policyP450k14h14 14 14 39229 37957 4 3892801147 0 15625 = true := by
  decide +kernel

private theorem partP450k14h14_44 : entry false policyP450k14h14 14 14 37957 34345 4 901911686214 0 7812 = true := by
  decide +kernel

private theorem partP450k14h14_45 : entry false policyP450k14h14 14 14 34345 27517 4 918361664658 0 7812 = true := by
  decide +kernel

private theorem partP450k14h14_46 : entry false policyP450k14h14 14 14 27517 14460 4 949889618418 0 7812 = true := by
  decide +kernel

private theorem partP450k14h14_47 : entry false policyP450k14h14 14 14 14460 786 2 1125961611960 0 7812 = true := by
  decide +kernel

private theorem partP450k14h14_48 : entry false policyP450k14h14 14 14 786 0 2 117144 0 7812 = true := by
  decide +kernel

private theorem partP450k14h14_49 : entry false policyP450k14h14 14 14 37957 34592 4 871309630214 7812 15625 = true := by
  decide +kernel

private theorem partP450k14h14_50 : entry false policyP450k14h14 14 14 34592 28232 4 886545608040 7812 15625 = true := by
  decide +kernel

private theorem partP450k14h14_51 : entry false policyP450k14h14 14 14 28232 16089 4 915707560398 7812 15625 = true := by
  decide +kernel

private theorem partP450k14h14_52 : entry false policyP450k14h14 14 14 16089 0 3 1028201490608 7812 15625 = true := by
  decide +kernel

private theorem chainP450k14h14_43 : ChainAt false policyP450k14h14 14 14 37957 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons partP450k14h14_44 (ChainAt.cons partP450k14h14_45 (ChainAt.cons partP450k14h14_46 (ChainAt.cons partP450k14h14_47 (ChainAt.endAt partP450k14h14_48))))) (ChainAt.cons partP450k14h14_49 (ChainAt.cons partP450k14h14_50 (ChainAt.cons partP450k14h14_51 (ChainAt.endAt partP450k14h14_52))))

private theorem chainP450k14h14_41 : ChainAt false policyP450k14h14 14 14 41508 0 15625 :=
  ChainAt.cons partP450k14h14_41 (ChainAt.cons partP450k14h14_42 (chainP450k14h14_43))

private theorem partP450k14h14_53 : entry false policyP450k14h14 14 14 41508 39062 4 3892775063 15625 31250 = true := by
  decide +kernel

private theorem partP450k14h14_54 : entry false policyP450k14h14 14 14 39062 37609 4 3892747935 15625 31250 = true := by
  decide +kernel

private theorem partP450k14h14_56 : entry false policyP450k14h14 14 14 37609 34102 4 842393569816 15625 23437 = true := by
  decide +kernel

private theorem partP450k14h14_57 : entry false policyP450k14h14 14 14 34102 27415 4 858201543764 15625 23437 = true := by
  decide +kernel

private theorem partP450k14h14_58 : entry false policyP450k14h14 14 14 27415 14659 4 888743485900 15625 23437 = true := by
  decide +kernel

private theorem partP450k14h14_59 : entry false policyP450k14h14 14 14 14659 0 2 368698 15625 23437 = true := by
  decide +kernel

private theorem partP450k14h14_60 : entry false policyP450k14h14 14 14 37609 33371 4 812037509236 23437 31250 = true := by
  decide +kernel

private theorem partP450k14h14_61 : entry false policyP450k14h14 14 14 33371 25372 4 831055473384 23437 31250 = true := by
  decide +kernel

private theorem partP450k14h14_62 : entry false policyP450k14h14 14 14 25372 10038 4 867521389132 23437 31250 = true := by
  decide +kernel

private theorem chainP450k14h14_63 : ChainAt false policyP450k14h14 14 14 10038 23437 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 10038) < 23437)

private theorem chainP450k14h14_55 : ChainAt false policyP450k14h14 14 14 37609 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons partP450k14h14_56 (ChainAt.cons partP450k14h14_57 (ChainAt.cons partP450k14h14_58 (ChainAt.endAt partP450k14h14_59)))) (ChainAt.cons partP450k14h14_60 (ChainAt.cons partP450k14h14_61 (ChainAt.cons partP450k14h14_62 (chainP450k14h14_63))))

private theorem chainP450k14h14_53 : ChainAt false policyP450k14h14 14 14 41508 15625 31250 :=
  ChainAt.cons partP450k14h14_53 (ChainAt.cons partP450k14h14_54 (chainP450k14h14_55))

private theorem chainP450k14h14_40 : ChainAt false policyP450k14h14 14 14 41508 0 31250 :=
  ChainAt.split (mid:=15625) (chainP450k14h14_41) (chainP450k14h14_53)

private theorem partP450k14h14_64 : entry false policyP450k14h14 14 14 51315 45854 4 4292830047 31250 62500 = true := by
  decide +kernel

private theorem partP450k14h14_65 : entry false policyP450k14h14 14 14 45854 42232 4 4294770059 31250 62500 = true := by
  decide +kernel

private theorem partP450k14h14_66 : entry false policyP450k14h14 14 14 42232 39925 4 4294727249 31250 62500 = true := by
  decide +kernel

private theorem partP450k14h14_67 : entry false policyP450k14h14 14 14 39925 38425 4 4294698459 31250 62500 = true := by
  decide +kernel

private theorem partP450k14h14_69 : entry false policyP450k14h14 14 14 38425 35650 4 4092678805 31250 46875 = true := by
  decide +kernel

private theorem partP450k14h14_70 : entry false policyP450k14h14 14 14 35650 32078 4 790525427504 31250 46875 = true := by
  decide +kernel

private theorem partP450k14h14_71 : entry false policyP450k14h14 14 14 32078 25457 4 806535390904 31250 46875 = true := by
  decide +kernel

private theorem partP450k14h14_72 : entry false policyP450k14h14 14 14 25457 11462 4 469020 31250 46875 = true := by
  decide +kernel

private theorem chainP450k14h14_73 : ChainAt false policyP450k14h14 14 14 11462 31250 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 11462) < 31250)

private theorem chainP450k14h14_69 : ChainAt false policyP450k14h14 14 14 38425 31250 46875 :=
  ChainAt.cons partP450k14h14_69 (ChainAt.cons partP450k14h14_70 (ChainAt.cons partP450k14h14_71 (ChainAt.cons partP450k14h14_72 (chainP450k14h14_73))))

private theorem partP450k14h14_74 : entry false policyP450k14h14 14 14 38425 34086 4 4092601431 46875 62500 = true := by
  decide +kernel

private theorem partP450k14h14_75 : entry false policyP450k14h14 14 14 34086 28399 4 737263259292 46875 62500 = true := by
  decide +kernel

private theorem partP450k14h14_76 : entry false policyP450k14h14 14 14 28399 14957 4 395690 46875 62500 = true := by
  decide +kernel

private theorem chainP450k14h14_77 : ChainAt false policyP450k14h14 14 14 14957 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 14957) < 46875)

private theorem chainP450k14h14_74 : ChainAt false policyP450k14h14 14 14 38425 46875 62500 :=
  ChainAt.cons partP450k14h14_74 (ChainAt.cons partP450k14h14_75 (ChainAt.cons partP450k14h14_76 (chainP450k14h14_77)))

private theorem chainP450k14h14_68 : ChainAt false policyP450k14h14 14 14 38425 31250 62500 :=
  ChainAt.split (mid:=46875) (chainP450k14h14_69) (chainP450k14h14_74)

private theorem chainP450k14h14_35 : ChainAt false policyP450k14h14 14 14 51315 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP450k14h14_36 (ChainAt.cons partP450k14h14_37 (ChainAt.cons partP450k14h14_38 (ChainAt.cons partP450k14h14_39 (chainP450k14h14_40))))) (ChainAt.cons partP450k14h14_64 (ChainAt.cons partP450k14h14_65 (ChainAt.cons partP450k14h14_66 (ChainAt.cons partP450k14h14_67 (chainP450k14h14_68)))))

private theorem partP450k14h14_78 : entry false policyP450k14h14 14 14 72962 63119 4 4672961123 62500 125000 = true := by
  decide +kernel

private theorem partP450k14h14_79 : entry false policyP450k14h14 14 14 63119 56379 4 4672859607 62500 125000 = true := by
  decide +kernel

private theorem partP450k14h14_80 : entry false policyP450k14h14 14 14 56379 51604 4 4672780963 62500 125000 = true := by
  decide +kernel

private theorem partP450k14h14_81 : entry false policyP450k14h14 14 14 51604 46672 4 4494718695 62500 125000 = true := by
  decide +kernel

private theorem partP450k14h14_82 : entry false policyP450k14h14 14 14 46672 42089 4 4294646523 62500 125000 = true := by
  decide +kernel

private theorem partP450k14h14_83 : entry false policyP450k14h14 14 14 42089 37141 4 4294569093 62500 125000 = true := by
  decide +kernel

private theorem partP450k14h14_84 : entry false policyP450k14h14 14 14 37141 31734 4 4094465579 62500 125000 = true := by
  decide +kernel

private theorem partP450k14h14_85 : entry false policyP450k14h14 14 14 31734 17549 4 687850970720 62500 125000 = true := by
  decide +kernel

private theorem chainP450k14h14_86 : ChainAt false policyP450k14h14 14 14 17549 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 17549) < 62500)

private theorem chainP450k14h14_29 : ChainAt false policyP450k14h14 14 14 72962 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP450k14h14_30 (ChainAt.cons partP450k14h14_31 (ChainAt.cons partP450k14h14_32 (ChainAt.cons partP450k14h14_33 (ChainAt.cons partP450k14h14_34 (chainP450k14h14_35)))))) (ChainAt.cons partP450k14h14_78 (ChainAt.cons partP450k14h14_79 (ChainAt.cons partP450k14h14_80 (ChainAt.cons partP450k14h14_81 (ChainAt.cons partP450k14h14_82 (ChainAt.cons partP450k14h14_83 (ChainAt.cons partP450k14h14_84 (ChainAt.cons partP450k14h14_85 (chainP450k14h14_86)))))))))

private theorem chainP450k14h14_27 : ChainAt false policyP450k14h14 14 14 76104 0 125000 :=
  ChainAt.cons partP450k14h14_27 (ChainAt.cons partP450k14h14_28 (chainP450k14h14_29))

private theorem chainP450k14h14_13 : ChainAt false policyP450k14h14 14 14 174141 0 125000 :=
  ChainAt.cons partP450k14h14_13 (ChainAt.cons partP450k14h14_14 (ChainAt.cons partP450k14h14_15 (ChainAt.cons partP450k14h14_16 (ChainAt.cons partP450k14h14_17 (ChainAt.cons partP450k14h14_18 (ChainAt.cons partP450k14h14_19 (ChainAt.cons partP450k14h14_20 (ChainAt.cons partP450k14h14_21 (ChainAt.cons partP450k14h14_22 (ChainAt.cons partP450k14h14_23 (ChainAt.cons partP450k14h14_24 (ChainAt.cons partP450k14h14_25 (ChainAt.cons partP450k14h14_26 (chainP450k14h14_27))))))))))))))

private theorem partP450k14h14_87 : entry false policyP450k14h14 14 14 187896 168940 3 4849698195 125000 250000 = true := by
  decide +kernel

private theorem partP450k14h14_88 : entry false policyP450k14h14 14 14 168940 151936 3 4651588389 125000 250000 = true := by
  decide +kernel

private theorem partP450k14h14_89 : entry false policyP450k14h14 14 14 151936 134790 3 4651481731 125000 250000 = true := by
  decide +kernel

private theorem partP450k14h14_90 : entry false policyP450k14h14 14 14 134790 116770 3 4451363599 125000 250000 = true := by
  decide +kernel

private theorem partP450k14h14_91 : entry false policyP450k14h14 14 14 116770 103575 4 4651224443 125000 250000 = true := by
  decide +kernel

private theorem partP450k14h14_92 : entry false policyP450k14h14 14 14 103575 90517 4 4853108205 125000 250000 = true := by
  decide +kernel

private theorem partP450k14h14_93 : entry false policyP450k14h14 14 14 90517 76649 4 5072974757 125000 250000 = true := by
  decide +kernel

private theorem partP450k14h14_94 : entry false policyP450k14h14 14 14 76649 61202 4 4874797355 125000 250000 = true := by
  decide +kernel

private theorem partP450k14h14_95 : entry false policyP450k14h14 14 14 61202 42791 4 4494463781 125000 250000 = true := by
  decide +kernel

private theorem chainP450k14h14_96 : ChainAt false policyP450k14h14 14 14 42791 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 42791) < 125000)

private theorem chainP450k14h14_88 : ChainAt false policyP450k14h14 14 14 168940 125000 250000 :=
  ChainAt.cons partP450k14h14_88 (ChainAt.cons partP450k14h14_89 (ChainAt.cons partP450k14h14_90 (ChainAt.cons partP450k14h14_91 (ChainAt.cons partP450k14h14_92 (ChainAt.cons partP450k14h14_93 (ChainAt.cons partP450k14h14_94 (ChainAt.cons partP450k14h14_95 (chainP450k14h14_96))))))))

private theorem chainP450k14h14_11 : ChainAt false policyP450k14h14 14 14 187896 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP450k14h14_12 (chainP450k14h14_13)) (ChainAt.cons partP450k14h14_87 (chainP450k14h14_88))

private theorem partP450k14h14_97 : entry false policyP450k14h14 14 14 237450 206516 3 1936505 250000 500000 = true := by
  decide +kernel

private theorem partP450k14h14_98 : entry false policyP450k14h14 14 14 206516 187786 3 5449757149 250000 500000 = true := by
  decide +kernel

private theorem partP450k14h14_99 : entry false policyP450k14h14 14 14 187786 176696 3 5251630331 250000 500000 = true := by
  decide +kernel

private theorem partP450k14h14_100 : entry false policyP450k14h14 14 14 176696 156404 3 5051547903 250000 500000 = true := by
  decide +kernel

private theorem partP450k14h14_101 : entry false policyP450k14h14 14 14 156404 140102 3 1372449 250000 500000 = true := by
  decide +kernel

private theorem partP450k14h14_102 : entry false policyP450k14h14 14 14 140102 122300 4 1206167 250000 500000 = true := by
  decide +kernel

private theorem partP450k14h14_103 : entry false policyP450k14h14 14 14 122300 96848 4 959755 250000 500000 = true := by
  decide +kernel

private theorem chainP450k14h14_104 : ChainAt false policyP450k14h14 14 14 96848 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 96848) < 250000)

private theorem chainP450k14h14_4 : ChainAt false policyP450k14h14 14 14 237450 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP450k14h14_5 (ChainAt.cons partP450k14h14_6 (ChainAt.cons partP450k14h14_7 (ChainAt.cons partP450k14h14_8 (ChainAt.cons partP450k14h14_9 (ChainAt.cons partP450k14h14_10 (chainP450k14h14_11))))))) (ChainAt.cons partP450k14h14_97 (ChainAt.cons partP450k14h14_98 (ChainAt.cons partP450k14h14_99 (ChainAt.cons partP450k14h14_100 (ChainAt.cons partP450k14h14_101 (ChainAt.cons partP450k14h14_102 (ChainAt.cons partP450k14h14_103 (chainP450k14h14_104))))))))

private theorem partP450k14h14_105 : entry false policyP450k14h14 14 14 254000 218364 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP450k14h14_106 : entry false policyP450k14h14 14 14 218364 179588 3 1707729 500000 1000000 = true := by
  decide +kernel

private theorem chainP450k14h14_107 : ChainAt false policyP450k14h14 14 14 179588 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 179588) < 500000)

private theorem chainP450k14h14_0 : ChainAt false policyP450k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP450k14h14_1 (ChainAt.cons partP450k14h14_2 (ChainAt.cons partP450k14h14_3 (chainP450k14h14_4)))) (ChainAt.cons partP450k14h14_105 (ChainAt.cons partP450k14h14_106 (chainP450k14h14_107)))

private theorem coverP450k14h14 : Covers false policyP450k14h14 14 14 :=
  chainP450k14h14_0

theorem rangeP450k14h14 : Section false 450 462 14 14 :=
  section_of (N:=450) (M:=462) (k:=14) (H:=14) (p:=11395) (u:=97731) (P:=26880) coverP450k14h14 tollP450k14h14 gainP450k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
