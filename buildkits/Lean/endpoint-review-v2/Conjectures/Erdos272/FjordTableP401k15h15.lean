module

public import Conjectures.Erdos272.FjordForceChain

/-! Refined column bounds for boards 401 to 401, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordForceCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyP401k15h15 : Mid.Policy := ⟨401, 401, 39, 15, 13421, 100325, false⟩

private theorem gainP401k15h15 : WorstPoint.Gram.checkGain false 15 28178 401 1 = true := by
  decide +kernel

private theorem tollP401k15h15 : WorstPoint.crestToll policyP401k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP401k15h15_2 : entry false policyP401k15h15 15 15 254000 237032 4 5652005653 0 250000 = true := by
  decide +kernel

private theorem partP401k15h15_3 : entry false policyP401k15h15 15 15 237032 229153 4 5651958089 0 250000 = true := by
  decide +kernel

private theorem partP401k15h15_4 : entry false policyP401k15h15 15 15 229153 222389 4 5651925449 0 250000 = true := by
  decide +kernel

private theorem partP401k15h15_5 : entry false policyP401k15h15 15 15 222389 216801 4 5651896977 0 250000 = true := by
  decide +kernel

private theorem partP401k15h15_6 : entry false policyP401k15h15 15 15 216801 213955 4 5653873129 0 250000 = true := by
  decide +kernel

private theorem partP401k15h15_7 : entry false policyP401k15h15 15 15 213955 212144 4 5451860663 0 250000 = true := by
  decide +kernel

private theorem partP401k15h15_8 : entry false policyP401k15h15 15 15 212144 211202 4 5451852815 0 250000 = true := by
  decide +kernel

private theorem partP401k15h15_10 : entry false policyP401k15h15 15 15 211202 200331 4 5251848521 0 125000 = true := by
  decide +kernel

private theorem partP401k15h15_11 : entry false policyP401k15h15 15 15 200331 193193 4 5051800387 0 125000 = true := by
  decide +kernel

private theorem partP401k15h15_12 : entry false policyP401k15h15 15 15 193193 189978 4 5051768201 0 125000 = true := by
  decide +kernel

private theorem partP401k15h15_13 : entry false policyP401k15h15 15 15 189978 186887 4 4851753311 0 125000 = true := by
  decide +kernel

private theorem partP401k15h15_14 : entry false policyP401k15h15 15 15 186887 184965 4 4851739069 0 125000 = true := by
  decide +kernel

private theorem partP401k15h15_15 : entry false policyP401k15h15 15 15 184965 182095 4 4851730155 0 125000 = true := by
  decide +kernel

private theorem partP401k15h15_16 : entry false policyP401k15h15 15 15 182095 179905 4 4851716755 0 125000 = true := by
  decide +kernel

private theorem partP401k15h15_17 : entry false policyP401k15h15 15 15 179905 178868 4 4851706461 0 125000 = true := by
  decide +kernel

private theorem partP401k15h15_18 : entry false policyP401k15h15 15 15 178868 177195 4 4851701563 0 125000 = true := by
  decide +kernel

private theorem partP401k15h15_20 : entry false policyP401k15h15 15 15 177195 166148 4 4651693433 0 62500 = true := by
  decide +kernel

private theorem partP401k15h15_21 : entry false policyP401k15h15 15 15 166148 156570 4 4451639903 0 62500 = true := by
  decide +kernel

private theorem partP401k15h15_22 : entry false policyP401k15h15 15 15 156570 149210 4 4451592209 0 62500 = true := by
  decide +kernel

private theorem partP401k15h15_23 : entry false policyP401k15h15 15 15 149210 142897 4 4451554561 0 62500 = true := by
  decide +kernel

private theorem partP401k15h15_24 : entry false policyP401k15h15 15 15 142897 137688 4 4451521521 0 62500 = true := by
  decide +kernel

private theorem partP401k15h15_25 : entry false policyP401k15h15 15 15 137688 134521 4 4451493705 0 62500 = true := by
  decide +kernel

private theorem partP401k15h15_26 : entry false policyP401k15h15 15 15 134521 131764 4 4451476537 0 62500 = true := by
  decide +kernel

private theorem partP401k15h15_27 : entry false policyP401k15h15 15 15 131764 129659 4 4453461427 0 62500 = true := by
  decide +kernel

private theorem partP401k15h15_29 : entry false policyP401k15h15 15 15 129659 119425 4 4471449799 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_30 : entry false policyP401k15h15 15 15 119425 109728 4 4271391589 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_31 : entry false policyP401k15h15 15 15 109728 102185 4 4273334283 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_32 : entry false policyP401k15h15 15 15 102185 97384 4 4273287929 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_33 : entry false policyP401k15h15 15 15 97384 93638 5 4273257531 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_34 : entry false policyP401k15h15 15 15 93638 89839 5 4273233287 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_35 : entry false policyP401k15h15 15 15 89839 87344 5 4273208201 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_36 : entry false policyP401k15h15 15 15 87344 84999 5 4273191435 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_37 : entry false policyP401k15h15 15 15 84999 83612 5 4493175677 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_38 : entry false policyP401k15h15 15 15 83612 81861 5 4295165925 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_39 : entry false policyP401k15h15 15 15 81861 80283 5 4295153751 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_40 : entry false policyP401k15h15 15 15 80283 79113 5 4295142667 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_41 : entry false policyP401k15h15 15 15 79113 78161 4 9074709335830342 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_42 : entry false policyP401k15h15 15 15 78161 76870 4 8952712949827288 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_43 : entry false policyP401k15h15 15 15 76870 74910 4 8788717867823096 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_44 : entry false policyP401k15h15 15 15 74910 72127 4 8540725361816608 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_45 : entry false policyP401k15h15 15 15 72127 68216 4 8186736055807128 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_46 : entry false policyP401k15h15 15 15 68216 62784 4 7690751199793236 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_47 : entry false policyP401k15h15 15 15 62784 55249 4 6998772455772726 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_48 : entry false policyP401k15h15 15 15 55249 44928 4 6038802391741558 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_49 : entry false policyP401k15h15 15 15 44928 30874 4 4714844275692410 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_50 : entry false policyP401k15h15 15 15 30874 9535 4 2652005304710492 0 31250 = true := by
  decide +kernel

private theorem partP401k15h15_51 : entry false policyP401k15h15 15 15 9535 0 2 395590 0 31250 = true := by
  decide +kernel

private theorem chainP401k15h15_41 : ChainAt false policyP401k15h15 15 15 79113 0 31250 :=
  ChainAt.cons partP401k15h15_41 (ChainAt.cons partP401k15h15_42 (ChainAt.cons partP401k15h15_43 (ChainAt.cons partP401k15h15_44 (ChainAt.cons partP401k15h15_45 (ChainAt.cons partP401k15h15_46 (ChainAt.cons partP401k15h15_47 (ChainAt.cons partP401k15h15_48 (ChainAt.cons partP401k15h15_49 (ChainAt.cons partP401k15h15_50 (ChainAt.endAt partP401k15h15_51))))))))))

private theorem partP401k15h15_52 : entry false policyP401k15h15 15 15 129659 119791 4 4673424377 31250 62500 = true := by
  decide +kernel

private theorem partP401k15h15_53 : entry false policyP401k15h15 15 15 119791 110911 4 4473364477 31250 62500 = true := by
  decide +kernel

private theorem partP401k15h15_54 : entry false policyP401k15h15 15 15 110911 104440 4 4473308293 31250 62500 = true := by
  decide +kernel

private theorem partP401k15h15_55 : entry false policyP401k15h15 15 15 104440 99954 4 4473265685 31250 62500 = true := by
  decide +kernel

private theorem partP401k15h15_56 : entry false policyP401k15h15 15 15 99954 96934 4 4475235235 31250 62500 = true := by
  decide +kernel

private theorem partP401k15h15_57 : entry false policyP401k15h15 15 15 96934 95029 4 4475214277 31250 62500 = true := by
  decide +kernel

private theorem partP401k15h15_58 : entry false policyP401k15h15 15 15 95029 93519 4 4475200857 31250 62500 = true := by
  decide +kernel

private theorem partP401k15h15_60 : entry false policyP401k15h15 15 15 93519 88982 5 4475190105 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_61 : entry false policyP401k15h15 15 15 88982 85622 5 4495157177 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_62 : entry false policyP401k15h15 15 15 85622 82774 5 4495132117 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_63 : entry false policyP401k15h15 15 15 82774 80652 5 4495110403 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_64 : entry false policyP401k15h15 15 15 80652 78662 5 4495093925 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_65 : entry false policyP401k15h15 15 15 78662 76464 4 8332592009657406 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_66 : entry false policyP401k15h15 15 15 76464 73372 4 8046600213648268 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_67 : entry false policyP401k15h15 15 15 73372 68860 4 7644611821634930 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_68 : entry false policyP401k15h15 15 15 68860 62461 4 7054628891614360 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_69 : entry false policyP401k15h15 15 15 62461 53632 4 6214653391582596 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_70 : entry false policyP401k15h15 15 15 53632 41212 4 5040687753532528 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_71 : entry false policyP401k15h15 15 15 41212 23548 4 3356737259444286 31250 46875 = true := by
  decide +kernel

private theorem partP401k15h15_72 : entry false policyP401k15h15 15 15 23548 0 3 410000820429400 31250 46875 = true := by
  decide +kernel

private theorem chainP401k15h15_64 : ChainAt false policyP401k15h15 15 15 80652 31250 46875 :=
  ChainAt.cons partP401k15h15_64 (ChainAt.cons partP401k15h15_65 (ChainAt.cons partP401k15h15_66 (ChainAt.cons partP401k15h15_67 (ChainAt.cons partP401k15h15_68 (ChainAt.cons partP401k15h15_69 (ChainAt.cons partP401k15h15_70 (ChainAt.cons partP401k15h15_71 (ChainAt.endAt partP401k15h15_72))))))))

private theorem partP401k15h15_73 : entry false policyP401k15h15 15 15 93519 90384 5 4475166285 46875 62500 = true := by
  decide +kernel

private theorem partP401k15h15_74 : entry false policyP401k15h15 15 15 90384 87677 5 4475142425 46875 62500 = true := by
  decide +kernel

private theorem partP401k15h15_75 : entry false policyP401k15h15 15 15 87677 85524 5 4495121391 46875 62500 = true := by
  decide +kernel

private theorem partP401k15h15_76 : entry false policyP401k15h15 15 15 85524 83564 5 4495104331 46875 62500 = true := by
  decide +kernel

private theorem partP401k15h15_77 : entry false policyP401k15h15 15 15 83564 82328 5 4495088545 46875 62500 = true := by
  decide +kernel

private theorem partP401k15h15_78 : entry false policyP401k15h15 15 15 82328 81336 5 4495078457 46875 62500 = true := by
  decide +kernel

private theorem partP401k15h15_80 : entry false policyP401k15h15 15 15 81336 78304 5 4295070085 46875 54687 = true := by
  decide +kernel

private theorem partP401k15h15_81 : entry false policyP401k15h15 15 15 78304 75605 4 7948534441566866 46875 54687 = true := by
  decide +kernel

private theorem partP401k15h15_82 : entry false policyP401k15h15 15 15 75605 71859 4 7592544429553992 46875 54687 = true := by
  decide +kernel

private theorem partP401k15h15_83 : entry false policyP401k15h15 15 15 71859 66447 4 7094558379535210 46875 54687 = true := by
  decide +kernel

private theorem partP401k15h15_84 : entry false policyP401k15h15 15 15 66447 58907 4 6372578731505938 46875 54687 = true := by
  decide +kernel

private theorem partP401k15h15_85 : entry false policyP401k15h15 15 15 58907 48301 4 5356607469460008 46875 54687 = true := by
  decide +kernel

private theorem partP401k15h15_86 : entry false policyP401k15h15 15 15 48301 33133 4 3904648691381192 46875 54687 = true := by
  decide +kernel

private theorem partP401k15h15_87 : entry false policyP401k15h15 15 15 33133 10796 4 1756709343211204 46875 54687 = true := by
  decide +kernel

private theorem chainP401k15h15_88 : ChainAt false policyP401k15h15 15 15 10796 46875 54687 :=
  ChainAt.close (by decide +kernel : min 54687 (Maple.exteriorCost 10796) < 46875)

private theorem partP401k15h15_89 : entry false policyP401k15h15 15 15 81336 78838 5 4495054735 54687 62500 = true := by
  decide +kernel

private theorem partP401k15h15_90 : entry false policyP401k15h15 15 15 78838 76981 4 7780503041523896 54687 62500 = true := by
  decide +kernel

private theorem partP401k15h15_91 : entry false policyP401k15h15 15 15 76981 74307 4 7532509865514572 54687 62500 = true := by
  decide +kernel

private theorem partP401k15h15_92 : entry false policyP401k15h15 15 15 74307 70459 4 7178519743500654 54687 62500 = true := by
  decide +kernel

private theorem partP401k15h15_93 : entry false policyP401k15h15 15 15 70459 65072 4 6664534047479498 54687 62500 = true := by
  decide +kernel

private theorem partP401k15h15_94 : entry false policyP401k15h15 15 15 65072 57579 4 5940554263447310 54687 62500 = true := by
  decide +kernel

private theorem partP401k15h15_95 : entry false policyP401k15h15 15 15 57579 47032 4 4924582765396296 54687 62500 = true := by
  decide +kernel

private theorem partP401k15h15_96 : entry false policyP401k15h15 15 15 47032 31951 4 3468623663306390 54687 62500 = true := by
  decide +kernel

private theorem partP401k15h15_97 : entry false policyP401k15h15 15 15 31951 9339 4 1316683811089586 54687 62500 = true := by
  decide +kernel

private theorem chainP401k15h15_98 : ChainAt false policyP401k15h15 15 15 9339 54687 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 9339) < 54687)

private theorem chainP401k15h15_79 : ChainAt false policyP401k15h15 15 15 81336 46875 62500 :=
  ChainAt.split (mid:=54687) (ChainAt.cons partP401k15h15_80 (ChainAt.cons partP401k15h15_81 (ChainAt.cons partP401k15h15_82 (ChainAt.cons partP401k15h15_83 (ChainAt.cons partP401k15h15_84 (ChainAt.cons partP401k15h15_85 (ChainAt.cons partP401k15h15_86 (ChainAt.cons partP401k15h15_87 (chainP401k15h15_88))))))))) (ChainAt.cons partP401k15h15_89 (ChainAt.cons partP401k15h15_90 (ChainAt.cons partP401k15h15_91 (ChainAt.cons partP401k15h15_92 (ChainAt.cons partP401k15h15_93 (ChainAt.cons partP401k15h15_94 (ChainAt.cons partP401k15h15_95 (ChainAt.cons partP401k15h15_96 (ChainAt.cons partP401k15h15_97 (chainP401k15h15_98))))))))))

private theorem chainP401k15h15_77 : ChainAt false policyP401k15h15 15 15 83564 46875 62500 :=
  ChainAt.cons partP401k15h15_77 (ChainAt.cons partP401k15h15_78 (chainP401k15h15_79))

private theorem chainP401k15h15_59 : ChainAt false policyP401k15h15 15 15 93519 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partP401k15h15_60 (ChainAt.cons partP401k15h15_61 (ChainAt.cons partP401k15h15_62 (ChainAt.cons partP401k15h15_63 (chainP401k15h15_64))))) (ChainAt.cons partP401k15h15_73 (ChainAt.cons partP401k15h15_74 (ChainAt.cons partP401k15h15_75 (ChainAt.cons partP401k15h15_76 (chainP401k15h15_77)))))

private theorem chainP401k15h15_28 : ChainAt false policyP401k15h15 15 15 129659 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP401k15h15_29 (ChainAt.cons partP401k15h15_30 (ChainAt.cons partP401k15h15_31 (ChainAt.cons partP401k15h15_32 (ChainAt.cons partP401k15h15_33 (ChainAt.cons partP401k15h15_34 (ChainAt.cons partP401k15h15_35 (ChainAt.cons partP401k15h15_36 (ChainAt.cons partP401k15h15_37 (ChainAt.cons partP401k15h15_38 (ChainAt.cons partP401k15h15_39 (ChainAt.cons partP401k15h15_40 (chainP401k15h15_41))))))))))))) (ChainAt.cons partP401k15h15_52 (ChainAt.cons partP401k15h15_53 (ChainAt.cons partP401k15h15_54 (ChainAt.cons partP401k15h15_55 (ChainAt.cons partP401k15h15_56 (ChainAt.cons partP401k15h15_57 (ChainAt.cons partP401k15h15_58 (chainP401k15h15_59))))))))

private theorem chainP401k15h15_27 : ChainAt false policyP401k15h15 15 15 131764 0 62500 :=
  ChainAt.cons partP401k15h15_27 (chainP401k15h15_28)

private theorem partP401k15h15_99 : entry false policyP401k15h15 15 15 177195 164156 4 4851668065 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_100 : entry false policyP401k15h15 15 15 164156 153184 4 4651598251 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_101 : entry false policyP401k15h15 15 15 153184 144560 4 4651536997 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_102 : entry false policyP401k15h15 15 15 144560 138061 4 4651486903 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_103 : entry false policyP401k15h15 15 15 138061 130958 4 4651447893 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_104 : entry false policyP401k15h15 15 15 130958 123098 4 4853404087 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_105 : entry false policyP401k15h15 15 15 123098 117784 4 4873353559 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_106 : entry false policyP401k15h15 15 15 117784 113738 4 4873318161 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_107 : entry false policyP401k15h15 15 15 113738 110748 4 4673290283 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_108 : entry false policyP401k15h15 15 15 110748 107927 4 4673269395 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_109 : entry false policyP401k15h15 15 15 107927 106159 4 4673249329 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_110 : entry false policyP401k15h15 15 15 106159 104484 4 4673236567 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_111 : entry false policyP401k15h15 15 15 104484 103373 4 4673224339 62500 125000 = true := by
  decide +kernel

private theorem partP401k15h15_113 : entry false policyP401k15h15 15 15 103373 99237 4 4473215951 62500 93750 = true := by
  decide +kernel

private theorem partP401k15h15_114 : entry false policyP401k15h15 15 15 99237 96267 4 4473184911 62500 93750 = true := by
  decide +kernel

private theorem partP401k15h15_115 : entry false policyP401k15h15 15 15 96267 93866 4 4473162043 62500 93750 = true := by
  decide +kernel

private theorem partP401k15h15_116 : entry false policyP401k15h15 15 15 93866 92302 5 4473143177 62500 93750 = true := by
  decide +kernel

private theorem partP401k15h15_117 : entry false policyP401k15h15 15 15 92302 91052 5 4675130897 62500 93750 = true := by
  decide +kernel

private theorem partP401k15h15_118 : entry false policyP401k15h15 15 15 91052 89951 5 4675120809 62500 93750 = true := by
  decide +kernel

private theorem partP401k15h15_120 : entry false policyP401k15h15 15 15 89951 86178 5 4473111633 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_121 : entry false policyP401k15h15 15 15 86178 82646 5 4495080261 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_122 : entry false policyP401k15h15 15 15 82646 79880 5 4495049899 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_123 : entry false policyP401k15h15 15 15 79880 77717 5 4495025397 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_124 : entry false policyP401k15h15 15 15 77717 75743 5 4495005757 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_125 : entry false policyP401k15h15 15 15 75743 74438 5 4494987439 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_126 : entry false policyP401k15h15 15 15 74438 73321 4 6826489593453382 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_127 : entry false policyP401k15h15 15 15 73321 71694 4 6680493721446958 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_128 : entry false policyP401k15h15 15 15 71694 69428 4 6462499741437360 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_129 : entry false policyP401k15h15 15 15 69428 66285 4 6160508161423502 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_130 : entry false policyP401k15h15 15 15 66285 61940 4 5740519907403236 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_131 : entry false policyP401k15h15 15 15 61940 55799 4 5156536269372918 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_132 : entry false policyP401k15h15 15 15 55799 47336 4 4326559655324398 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_133 : entry false policyP401k15h15 15 15 47336 35562 4 3170592397241722 62500 78125 = true := by
  decide +kernel

private theorem partP401k15h15_134 : entry false policyP401k15h15 15 15 35562 16058 4 1468002936422360 62500 78125 = true := by
  decide +kernel

private theorem chainP401k15h15_135 : ChainAt false policyP401k15h15 15 15 16058 62500 78125 :=
  ChainAt.close (by decide +kernel : min 78125 (Maple.exteriorCost 16058) < 62500)

private theorem chainP401k15h15_134 : ChainAt false policyP401k15h15 15 15 35562 62500 78125 :=
  ChainAt.cons partP401k15h15_134 (chainP401k15h15_135)

private theorem chainP401k15h15_120 : ChainAt false policyP401k15h15 15 15 89951 62500 78125 :=
  ChainAt.cons partP401k15h15_120 (ChainAt.cons partP401k15h15_121 (ChainAt.cons partP401k15h15_122 (ChainAt.cons partP401k15h15_123 (ChainAt.cons partP401k15h15_124 (ChainAt.cons partP401k15h15_125 (ChainAt.cons partP401k15h15_126 (ChainAt.cons partP401k15h15_127 (ChainAt.cons partP401k15h15_128 (ChainAt.cons partP401k15h15_129 (ChainAt.cons partP401k15h15_130 (ChainAt.cons partP401k15h15_131 (ChainAt.cons partP401k15h15_132 (ChainAt.cons partP401k15h15_133 (chainP401k15h15_134))))))))))))))

private theorem partP401k15h15_136 : entry false policyP401k15h15 15 15 89951 85470 5 4695081713 78125 93750 = true := by
  decide +kernel

private theorem partP401k15h15_137 : entry false policyP401k15h15 15 15 85470 81686 5 4695041693 78125 93750 = true := by
  decide +kernel

private theorem partP401k15h15_138 : entry false policyP401k15h15 15 15 81686 78435 5 4695006417 78125 93750 = true := by
  decide +kernel

private theorem partP401k15h15_139 : entry false policyP401k15h15 15 15 78435 76079 5 4694974879 78125 93750 = true := by
  decide +kernel

private theorem partP401k15h15_140 : entry false policyP401k15h15 15 15 76079 74065 5 4694951235 78125 93750 = true := by
  decide +kernel

private theorem partP401k15h15_141 : entry false policyP401k15h15 15 15 74065 72681 5 4694930441 78125 93750 = true := by
  decide +kernel

private theorem partP401k15h15_142 : entry false policyP401k15h15 15 15 72681 71707 5 4694915819 78125 93750 = true := by
  decide +kernel

private theorem partP401k15h15_143 : entry false policyP401k15h15 15 15 71707 70768 5 4694905355 78125 93750 = true := by
  decide +kernel

private theorem partP401k15h15_145 : entry false policyP401k15h15 15 15 70768 67694 4 5984444799329244 78125 85937 = true := by
  decide +kernel

private theorem partP401k15h15_146 : entry false policyP401k15h15 15 15 67694 63364 4 5566456141306460 78125 85937 = true := by
  decide +kernel

private theorem partP401k15h15_147 : entry false policyP401k15h15 15 15 63364 57241 4 4976472241271350 78125 85937 = true := by
  decide +kernel

private theorem partP401k15h15_148 : entry false policyP401k15h15 15 15 57241 48535 4 4132495245213852 78125 85937 = true := by
  decide +kernel

private theorem partP401k15h15_149 : entry false policyP401k15h15 15 15 48535 36045 4 2922528479106300 78125 85937 = true := by
  decide +kernel

private theorem chainP401k15h15_150 : ChainAt false policyP401k15h15 15 15 36045 78125 85937 :=
  ChainAt.close (by decide +kernel : min 85937 (Maple.exteriorCost 36045) < 78125)

private theorem partP401k15h15_151 : entry false policyP401k15h15 15 15 70768 68582 4 5744415635275484 85937 93750 = true := by
  decide +kernel

private theorem partP401k15h15_152 : entry false policyP401k15h15 15 15 68582 65538 4 5448423663257928 85937 93750 = true := by
  decide +kernel

private theorem partP401k15h15_153 : entry false policyP401k15h15 15 15 65538 61329 4 5032434893231758 85937 93750 = true := by
  decide +kernel

private theorem partP401k15h15_154 : entry false policyP401k15h15 15 15 61329 55450 4 4454450537191560 85937 93750 = true := by
  decide +kernel

private theorem partP401k15h15_155 : entry false policyP401k15h15 15 15 55450 47164 4 3640472615124644 85937 93750 = true := by
  decide +kernel

private theorem partP401k15h15_156 : entry false policyP401k15h15 15 15 47164 34957 4 2482504200989508 85937 93750 = true := by
  decide +kernel

private theorem chainP401k15h15_157 : ChainAt false policyP401k15h15 15 15 34957 85937 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 34957) < 85937)

private theorem chainP401k15h15_156 : ChainAt false policyP401k15h15 15 15 47164 85937 93750 :=
  ChainAt.cons partP401k15h15_156 (chainP401k15h15_157)

private theorem chainP401k15h15_144 : ChainAt false policyP401k15h15 15 15 70768 78125 93750 :=
  ChainAt.split (mid:=85937) (ChainAt.cons partP401k15h15_145 (ChainAt.cons partP401k15h15_146 (ChainAt.cons partP401k15h15_147 (ChainAt.cons partP401k15h15_148 (ChainAt.cons partP401k15h15_149 (chainP401k15h15_150)))))) (ChainAt.cons partP401k15h15_151 (ChainAt.cons partP401k15h15_152 (ChainAt.cons partP401k15h15_153 (ChainAt.cons partP401k15h15_154 (ChainAt.cons partP401k15h15_155 (chainP401k15h15_156))))))

private theorem chainP401k15h15_136 : ChainAt false policyP401k15h15 15 15 89951 78125 93750 :=
  ChainAt.cons partP401k15h15_136 (ChainAt.cons partP401k15h15_137 (ChainAt.cons partP401k15h15_138 (ChainAt.cons partP401k15h15_139 (ChainAt.cons partP401k15h15_140 (ChainAt.cons partP401k15h15_141 (ChainAt.cons partP401k15h15_142 (ChainAt.cons partP401k15h15_143 (chainP401k15h15_144))))))))

private theorem chainP401k15h15_119 : ChainAt false policyP401k15h15 15 15 89951 62500 93750 :=
  ChainAt.split (mid:=78125) (chainP401k15h15_120) (chainP401k15h15_136)

private theorem partP401k15h15_158 : entry false policyP401k15h15 15 15 103373 97919 4 4673166259 93750 125000 = true := by
  decide +kernel

private theorem partP401k15h15_159 : entry false policyP401k15h15 15 15 97919 94385 4 4673120137 93750 125000 = true := by
  decide +kernel

private theorem partP401k15h15_160 : entry false policyP401k15h15 15 15 94385 91706 5 4675088981 93750 125000 = true := by
  decide +kernel

private theorem partP401k15h15_161 : entry false policyP401k15h15 15 15 91706 89438 5 4675064617 93750 125000 = true := by
  decide +kernel

private theorem partP401k15h15_162 : entry false policyP401k15h15 15 15 89438 87219 5 4675043441 93750 125000 = true := by
  decide +kernel

private theorem partP401k15h15_163 : entry false policyP401k15h15 15 15 87219 85615 5 4675022197 93750 125000 = true := by
  decide +kernel

private theorem partP401k15h15_164 : entry false policyP401k15h15 15 15 85615 84109 5 4695006515 93750 125000 = true := by
  decide +kernel

private theorem partP401k15h15_165 : entry false policyP401k15h15 15 15 84109 83040 5 4694991489 93750 125000 = true := by
  decide +kernel

private theorem partP401k15h15_167 : entry false policyP401k15h15 15 15 83040 78606 5 4694980647 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_168 : entry false policyP401k15h15 15 15 78606 74894 5 4694933981 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_169 : entry false policyP401k15h15 15 15 74894 71994 5 4694892509 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_170 : entry false policyP401k15h15 15 15 71994 69917 5 4694858301 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_171 : entry false policyP401k15h15 15 15 69917 68098 5 4694832671 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_172 : entry false policyP401k15h15 15 15 68098 66736 5 4694809343 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_173 : entry false policyP401k15h15 15 15 66736 65478 5 4694791277 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_174 : entry false policyP401k15h15 15 15 65478 63997 4 4686405769170474 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_175 : entry false policyP401k15h15 15 15 63997 61928 4 4484411237155228 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_176 : entry false policyP401k15h15 15 15 61928 59007 4 4204418911132568 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_177 : entry false policyP401k15h15 15 15 59007 54979 4 3806429797097310 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_178 : entry false policyP401k15h15 15 15 54979 49206 4 3254444915040142 93750 109375 = true := by
  decide +kernel

private theorem partP401k15h15_179 : entry false policyP401k15h15 15 15 49206 38514 4 2506466904926068 93750 109375 = true := by
  decide +kernel

private theorem chainP401k15h15_180 : ChainAt false policyP401k15h15 15 15 38514 93750 109375 :=
  ChainAt.close (by decide +kernel : min 109375 (Maple.exteriorCost 38514) < 93750)

private theorem chainP401k15h15_179 : ChainAt false policyP401k15h15 15 15 49206 93750 109375 :=
  ChainAt.cons partP401k15h15_179 (chainP401k15h15_180)

private theorem partP401k15h15_181 : entry false policyP401k15h15 15 15 83040 79250 5 4694936607 109375 125000 = true := by
  decide +kernel

private theorem partP401k15h15_182 : entry false policyP401k15h15 15 15 79250 76201 5 4694892413 109375 125000 = true := by
  decide +kernel

private theorem partP401k15h15_183 : entry false policyP401k15h15 15 15 76201 73670 5 4694854599 109375 125000 = true := by
  decide +kernel

private theorem partP401k15h15_184 : entry false policyP401k15h15 15 15 73670 71632 5 4694821381 109375 125000 = true := by
  decide +kernel

private theorem partP401k15h15_185 : entry false policyP401k15h15 15 15 71632 69867 5 4694793215 109375 125000 = true := by
  decide +kernel

private theorem partP401k15h15_186 : entry false policyP401k15h15 15 15 69867 68481 5 4694767633 109375 125000 = true := by
  decide +kernel

private theorem partP401k15h15_187 : entry false policyP401k15h15 15 15 68481 67238 5 4894746861 109375 125000 = true := by
  decide +kernel

private theorem partP401k15h15_188 : entry false policyP401k15h15 15 15 67238 66165 5 4894727303 109375 125000 = true := by
  decide +kernel

private theorem partP401k15h15_189 : entry false policyP401k15h15 15 15 66165 65212 5 4894709781 109375 125000 = true := by
  decide +kernel

private theorem partP401k15h15_191 : entry false policyP401k15h15 15 15 65212 62419 4 4276348945033438 109375 117187 = true := by
  decide +kernel

private theorem partP401k15h15_192 : entry false policyP401k15h15 15 15 62419 58350 4 3890359184993238 109375 117187 = true := by
  decide +kernel

private theorem partP401k15h15_193 : entry false policyP401k15h15 15 15 58350 52226 4 3326374206920900 109375 117187 = true := by
  decide +kernel

private theorem partP401k15h15_194 : entry false policyP401k15h15 15 15 52226 39082 4 2526397162710406 109375 117187 = true := by
  decide +kernel

private theorem chainP401k15h15_195 : ChainAt false policyP401k15h15 15 15 39082 109375 117187 :=
  ChainAt.close (by decide +kernel : min 117187 (Maple.exteriorCost 39082) < 109375)

private theorem chainP401k15h15_193 : ChainAt false policyP401k15h15 15 15 58350 109375 117187 :=
  ChainAt.cons partP401k15h15_193 (ChainAt.cons partP401k15h15_194 (chainP401k15h15_195))

private theorem partP401k15h15_196 : entry false policyP401k15h15 15 15 65212 62208 5 4894645303 117187 125000 = true := by
  decide +kernel

private theorem partP401k15h15_197 : entry false policyP401k15h15 15 15 62208 58563 4 3624331058902612 117187 125000 = true := by
  decide +kernel

private theorem partP401k15h15_198 : entry false policyP401k15h15 15 15 58563 52666 4 3120344462814048 117187 125000 = true := by
  decide +kernel

private theorem chainP401k15h15_199 : ChainAt false policyP401k15h15 15 15 52666 117187 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 52666) < 117187)

private theorem chainP401k15h15_198 : ChainAt false policyP401k15h15 15 15 58563 117187 125000 :=
  ChainAt.cons partP401k15h15_198 (chainP401k15h15_199)

private theorem chainP401k15h15_190 : ChainAt false policyP401k15h15 15 15 65212 109375 125000 :=
  ChainAt.split (mid:=117187) (ChainAt.cons partP401k15h15_191 (ChainAt.cons partP401k15h15_192 (chainP401k15h15_193))) (ChainAt.cons partP401k15h15_196 (ChainAt.cons partP401k15h15_197 (chainP401k15h15_198)))

private theorem chainP401k15h15_166 : ChainAt false policyP401k15h15 15 15 83040 93750 125000 :=
  ChainAt.split (mid:=109375) (ChainAt.cons partP401k15h15_167 (ChainAt.cons partP401k15h15_168 (ChainAt.cons partP401k15h15_169 (ChainAt.cons partP401k15h15_170 (ChainAt.cons partP401k15h15_171 (ChainAt.cons partP401k15h15_172 (ChainAt.cons partP401k15h15_173 (ChainAt.cons partP401k15h15_174 (ChainAt.cons partP401k15h15_175 (ChainAt.cons partP401k15h15_176 (ChainAt.cons partP401k15h15_177 (ChainAt.cons partP401k15h15_178 (chainP401k15h15_179))))))))))))) (ChainAt.cons partP401k15h15_181 (ChainAt.cons partP401k15h15_182 (ChainAt.cons partP401k15h15_183 (ChainAt.cons partP401k15h15_184 (ChainAt.cons partP401k15h15_185 (ChainAt.cons partP401k15h15_186 (ChainAt.cons partP401k15h15_187 (ChainAt.cons partP401k15h15_188 (ChainAt.cons partP401k15h15_189 (chainP401k15h15_190))))))))))

private theorem chainP401k15h15_165 : ChainAt false policyP401k15h15 15 15 84109 93750 125000 :=
  ChainAt.cons partP401k15h15_165 (chainP401k15h15_166)

private theorem chainP401k15h15_112 : ChainAt false policyP401k15h15 15 15 103373 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP401k15h15_113 (ChainAt.cons partP401k15h15_114 (ChainAt.cons partP401k15h15_115 (ChainAt.cons partP401k15h15_116 (ChainAt.cons partP401k15h15_117 (ChainAt.cons partP401k15h15_118 (chainP401k15h15_119))))))) (ChainAt.cons partP401k15h15_158 (ChainAt.cons partP401k15h15_159 (ChainAt.cons partP401k15h15_160 (ChainAt.cons partP401k15h15_161 (ChainAt.cons partP401k15h15_162 (ChainAt.cons partP401k15h15_163 (ChainAt.cons partP401k15h15_164 (chainP401k15h15_165))))))))

private theorem chainP401k15h15_106 : ChainAt false policyP401k15h15 15 15 117784 62500 125000 :=
  ChainAt.cons partP401k15h15_106 (ChainAt.cons partP401k15h15_107 (ChainAt.cons partP401k15h15_108 (ChainAt.cons partP401k15h15_109 (ChainAt.cons partP401k15h15_110 (ChainAt.cons partP401k15h15_111 (chainP401k15h15_112))))))

private theorem chainP401k15h15_19 : ChainAt false policyP401k15h15 15 15 177195 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP401k15h15_20 (ChainAt.cons partP401k15h15_21 (ChainAt.cons partP401k15h15_22 (ChainAt.cons partP401k15h15_23 (ChainAt.cons partP401k15h15_24 (ChainAt.cons partP401k15h15_25 (ChainAt.cons partP401k15h15_26 (chainP401k15h15_27)))))))) (ChainAt.cons partP401k15h15_99 (ChainAt.cons partP401k15h15_100 (ChainAt.cons partP401k15h15_101 (ChainAt.cons partP401k15h15_102 (ChainAt.cons partP401k15h15_103 (ChainAt.cons partP401k15h15_104 (ChainAt.cons partP401k15h15_105 (chainP401k15h15_106))))))))

private theorem chainP401k15h15_13 : ChainAt false policyP401k15h15 15 15 189978 0 125000 :=
  ChainAt.cons partP401k15h15_13 (ChainAt.cons partP401k15h15_14 (ChainAt.cons partP401k15h15_15 (ChainAt.cons partP401k15h15_16 (ChainAt.cons partP401k15h15_17 (ChainAt.cons partP401k15h15_18 (chainP401k15h15_19))))))

private theorem partP401k15h15_200 : entry false policyP401k15h15 15 15 211202 195924 4 5451823057 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_201 : entry false policyP401k15h15 15 15 195924 186170 4 5251742575 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_202 : entry false policyP401k15h15 15 15 186170 179780 4 5051688765 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_203 : entry false policyP401k15h15 15 15 179780 173274 4 5051652525 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_204 : entry false policyP401k15h15 15 15 173274 167920 4 5051614631 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_205 : entry false policyP401k15h15 15 15 167920 163090 4 4851582433 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_206 : entry false policyP401k15h15 15 15 163090 159389 4 4851552887 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_207 : entry false policyP401k15h15 15 15 159389 157213 4 4851529783 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_208 : entry false policyP401k15h15 15 15 157213 154884 4 4851516001 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_209 : entry false policyP401k15h15 15 15 154884 153096 4 4851501079 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_210 : entry false policyP401k15h15 15 15 153096 149589 4 4851489501 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_211 : entry false policyP401k15h15 15 15 149589 145094 4 4851466469 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_212 : entry false policyP401k15h15 15 15 145094 140379 4 4851436289 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_213 : entry false policyP401k15h15 15 15 140379 135133 4 4853403779 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_214 : entry false policyP401k15h15 15 15 135133 131749 4 4853366483 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_215 : entry false policyP401k15h15 15 15 131749 129132 4 5053341943 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_216 : entry false policyP401k15h15 15 15 129132 127216 4 5053322415 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_217 : entry false policyP401k15h15 15 15 127216 125728 4 5053307887 125000 250000 = true := by
  decide +kernel

private theorem partP401k15h15_219 : entry false policyP401k15h15 15 15 125728 118222 4 4873296285 125000 187500 = true := by
  decide +kernel

private theorem partP401k15h15_220 : entry false policyP401k15h15 15 15 118222 111964 4 4875236631 125000 187500 = true := by
  decide +kernel

private theorem partP401k15h15_221 : entry false policyP401k15h15 15 15 111964 107690 4 4875183957 125000 187500 = true := by
  decide +kernel

private theorem partP401k15h15_222 : entry false policyP401k15h15 15 15 107690 104842 4 4875146183 125000 187500 = true := by
  decide +kernel

private theorem partP401k15h15_223 : entry false policyP401k15h15 15 15 104842 102379 4 4875120093 125000 187500 = true := by
  decide +kernel

private theorem partP401k15h15_224 : entry false policyP401k15h15 15 15 102379 100856 4 4875096873 125000 187500 = true := by
  decide +kernel

private theorem partP401k15h15_225 : entry false policyP401k15h15 15 15 100856 99703 4 4875082187 125000 187500 = true := by
  decide +kernel

private theorem partP401k15h15_227 : entry false policyP401k15h15 15 15 99703 95618 4 4675070693 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_228 : entry false policyP401k15h15 15 15 95618 92677 5 4675029343 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_229 : entry false policyP401k15h15 15 15 92677 89651 5 4874998341 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_230 : entry false policyP401k15h15 15 15 89651 86948 5 4874964799 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_231 : entry false policyP401k15h15 15 15 86948 84704 5 4894933445 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_232 : entry false policyP401k15h15 15 15 84704 82577 5 4894906243 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_233 : entry false policyP401k15h15 15 15 82577 80890 5 4894879357 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_234 : entry false policyP401k15h15 15 15 80890 79294 5 4894857173 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_235 : entry false policyP401k15h15 15 15 79294 77300 5 4894835399 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_236 : entry false policyP401k15h15 15 15 77300 75478 5 4894806979 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_237 : entry false policyP401k15h15 15 15 75478 73928 5 4894779653 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_238 : entry false policyP401k15h15 15 15 73928 72452 5 4894755223 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_239 : entry false policyP401k15h15 15 15 72452 71095 5 4894730781 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_240 : entry false policyP401k15h15 15 15 71095 69572 5 4894707131 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_241 : entry false policyP401k15h15 15 15 69572 67857 5 4896679007 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_242 : entry false policyP401k15h15 15 15 67857 65204 5 4896644881 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_243 : entry false policyP401k15h15 15 15 65204 61783 5 4896585111 125000 156250 = true := by
  decide +kernel

private theorem partP401k15h15_244 : entry false policyP401k15h15 15 15 61783 56402 5 4896485791 125000 156250 = true := by
  decide +kernel

private theorem chainP401k15h15_245 : ChainAt false policyP401k15h15 15 15 56402 125000 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 56402) < 125000)

private theorem chainP401k15h15_231 : ChainAt false policyP401k15h15 15 15 86948 125000 156250 :=
  ChainAt.cons partP401k15h15_231 (ChainAt.cons partP401k15h15_232 (ChainAt.cons partP401k15h15_233 (ChainAt.cons partP401k15h15_234 (ChainAt.cons partP401k15h15_235 (ChainAt.cons partP401k15h15_236 (ChainAt.cons partP401k15h15_237 (ChainAt.cons partP401k15h15_238 (ChainAt.cons partP401k15h15_239 (ChainAt.cons partP401k15h15_240 (ChainAt.cons partP401k15h15_241 (ChainAt.cons partP401k15h15_242 (ChainAt.cons partP401k15h15_243 (ChainAt.cons partP401k15h15_244 (chainP401k15h15_245))))))))))))))

private theorem partP401k15h15_246 : entry false policyP401k15h15 15 15 99703 94832 4 4874987887 156250 187500 = true := by
  decide +kernel

private theorem partP401k15h15_247 : entry false policyP401k15h15 15 15 94832 89692 5 4874926503 156250 187500 = true := by
  decide +kernel

private theorem partP401k15h15_248 : entry false policyP401k15h15 15 15 89692 84246 5 4874854097 156250 187500 = true := by
  decide +kernel

private theorem partP401k15h15_249 : entry false policyP401k15h15 15 15 84246 78831 5 5094764855 156250 187500 = true := by
  decide +kernel

private theorem partP401k15h15_250 : entry false policyP401k15h15 15 15 78831 70470 5 5096652677 156250 187500 = true := by
  decide +kernel

private theorem chainP401k15h15_251 : ChainAt false policyP401k15h15 15 15 70470 156250 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 70470) < 156250)

private theorem chainP401k15h15_250 : ChainAt false policyP401k15h15 15 15 78831 156250 187500 :=
  ChainAt.cons partP401k15h15_250 (chainP401k15h15_251)

private theorem chainP401k15h15_226 : ChainAt false policyP401k15h15 15 15 99703 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partP401k15h15_227 (ChainAt.cons partP401k15h15_228 (ChainAt.cons partP401k15h15_229 (ChainAt.cons partP401k15h15_230 (chainP401k15h15_231))))) (ChainAt.cons partP401k15h15_246 (ChainAt.cons partP401k15h15_247 (ChainAt.cons partP401k15h15_248 (ChainAt.cons partP401k15h15_249 (chainP401k15h15_250)))))

private theorem partP401k15h15_252 : entry false policyP401k15h15 15 15 125728 115540 4 5075192711 187500 250000 = true := by
  decide +kernel

private theorem partP401k15h15_253 : entry false policyP401k15h15 15 15 115540 107464 4 5075084551 187500 250000 = true := by
  decide +kernel

private theorem partP401k15h15_254 : entry false policyP401k15h15 15 15 107464 101370 4 5074985117 187500 250000 = true := by
  decide +kernel

private theorem partP401k15h15_255 : entry false policyP401k15h15 15 15 101370 94232 5 5074897467 187500 250000 = true := by
  decide +kernel

private theorem partP401k15h15_256 : entry false policyP401k15h15 15 15 94232 83475 5 5074770221 187500 250000 = true := by
  decide +kernel

private theorem chainP401k15h15_257 : ChainAt false policyP401k15h15 15 15 83475 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 83475) < 187500)

private theorem chainP401k15h15_218 : ChainAt false policyP401k15h15 15 15 125728 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP401k15h15_219 (ChainAt.cons partP401k15h15_220 (ChainAt.cons partP401k15h15_221 (ChainAt.cons partP401k15h15_222 (ChainAt.cons partP401k15h15_223 (ChainAt.cons partP401k15h15_224 (ChainAt.cons partP401k15h15_225 (chainP401k15h15_226)))))))) (ChainAt.cons partP401k15h15_252 (ChainAt.cons partP401k15h15_253 (ChainAt.cons partP401k15h15_254 (ChainAt.cons partP401k15h15_255 (ChainAt.cons partP401k15h15_256 (chainP401k15h15_257))))))

private theorem chainP401k15h15_217 : ChainAt false policyP401k15h15 15 15 127216 125000 250000 :=
  ChainAt.cons partP401k15h15_217 (chainP401k15h15_218)

private theorem chainP401k15h15_203 : ChainAt false policyP401k15h15 15 15 179780 125000 250000 :=
  ChainAt.cons partP401k15h15_203 (ChainAt.cons partP401k15h15_204 (ChainAt.cons partP401k15h15_205 (ChainAt.cons partP401k15h15_206 (ChainAt.cons partP401k15h15_207 (ChainAt.cons partP401k15h15_208 (ChainAt.cons partP401k15h15_209 (ChainAt.cons partP401k15h15_210 (ChainAt.cons partP401k15h15_211 (ChainAt.cons partP401k15h15_212 (ChainAt.cons partP401k15h15_213 (ChainAt.cons partP401k15h15_214 (ChainAt.cons partP401k15h15_215 (ChainAt.cons partP401k15h15_216 (chainP401k15h15_217))))))))))))))

private theorem chainP401k15h15_9 : ChainAt false policyP401k15h15 15 15 211202 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP401k15h15_10 (ChainAt.cons partP401k15h15_11 (ChainAt.cons partP401k15h15_12 (chainP401k15h15_13)))) (ChainAt.cons partP401k15h15_200 (ChainAt.cons partP401k15h15_201 (ChainAt.cons partP401k15h15_202 (chainP401k15h15_203))))

private theorem partP401k15h15_258 : entry false policyP401k15h15 15 15 254000 224838 4 1999 250000 500000 = true := by
  decide +kernel

private theorem partP401k15h15_259 : entry false policyP401k15h15 15 15 224838 209995 4 5653869847 250000 500000 = true := by
  decide +kernel

private theorem partP401k15h15_260 : entry false policyP401k15h15 15 15 209995 201046 4 5653779481 250000 500000 = true := by
  decide +kernel

private theorem partP401k15h15_261 : entry false policyP401k15h15 15 15 201046 193972 4 5653721743 250000 500000 = true := by
  decide +kernel

private theorem partP401k15h15_262 : entry false policyP401k15h15 15 15 193972 190060 4 5451673875 250000 500000 = true := by
  decide +kernel

private theorem partP401k15h15_263 : entry false policyP401k15h15 15 15 190060 188623 4 5451646657 250000 500000 = true := by
  decide +kernel

private theorem partP401k15h15_264 : entry false policyP401k15h15 15 15 188623 187425 4 5453636495 250000 500000 = true := by
  decide +kernel

private theorem partP401k15h15_266 : entry false policyP401k15h15 15 15 187425 175935 4 5253627751 250000 374850 = true := by
  decide +kernel

private theorem partP401k15h15_267 : entry false policyP401k15h15 15 15 175935 160879 4 5053542023 250000 374850 = true := by
  decide +kernel

private theorem partP401k15h15_268 : entry false policyP401k15h15 15 15 160879 146659 4 5053417833 250000 374850 = true := by
  decide +kernel

private theorem partP401k15h15_269 : entry false policyP401k15h15 15 15 146659 133909 4 5253282617 250000 374850 = true := by
  decide +kernel

private theorem partP401k15h15_270 : entry false policyP401k15h15 15 15 133909 120242 4 5255136789 250000 374850 = true := by
  decide +kernel

private theorem partP401k15h15_271 : entry false policyP401k15h15 15 15 120242 104665 4 5274927255 250000 374850 = true := by
  decide +kernel

private theorem chainP401k15h15_272 : ChainAt false policyP401k15h15 15 15 104665 250000 374850 :=
  ChainAt.close (by decide +kernel : min 374850 (Maple.exteriorCost 104665) < 250000)

private theorem chainP401k15h15_269 : ChainAt false policyP401k15h15 15 15 146659 250000 374850 :=
  ChainAt.cons partP401k15h15_269 (ChainAt.cons partP401k15h15_270 (ChainAt.cons partP401k15h15_271 (chainP401k15h15_272)))

private theorem partP401k15h15_273 : entry false policyP401k15h15 15 15 187425 171731 4 1504403 374850 500000 = true := by
  decide +kernel

private theorem partP401k15h15_274 : entry false policyP401k15h15 15 15 171731 153515 4 1312327 374850 500000 = true := by
  decide +kernel

private theorem partP401k15h15_275 : entry false policyP401k15h15 15 15 153515 124819 4 894309 374850 500000 = true := by
  decide +kernel

private theorem chainP401k15h15_276 : ChainAt false policyP401k15h15 15 15 124819 374850 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 124819) < 374850)

private theorem chainP401k15h15_265 : ChainAt false policyP401k15h15 15 15 187425 250000 500000 :=
  ChainAt.split (mid:=374850) (ChainAt.cons partP401k15h15_266 (ChainAt.cons partP401k15h15_267 (ChainAt.cons partP401k15h15_268 (chainP401k15h15_269)))) (ChainAt.cons partP401k15h15_273 (ChainAt.cons partP401k15h15_274 (ChainAt.cons partP401k15h15_275 (chainP401k15h15_276))))

private theorem chainP401k15h15_1 : ChainAt false policyP401k15h15 15 15 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP401k15h15_2 (ChainAt.cons partP401k15h15_3 (ChainAt.cons partP401k15h15_4 (ChainAt.cons partP401k15h15_5 (ChainAt.cons partP401k15h15_6 (ChainAt.cons partP401k15h15_7 (ChainAt.cons partP401k15h15_8 (chainP401k15h15_9)))))))) (ChainAt.cons partP401k15h15_258 (ChainAt.cons partP401k15h15_259 (ChainAt.cons partP401k15h15_260 (ChainAt.cons partP401k15h15_261 (ChainAt.cons partP401k15h15_262 (ChainAt.cons partP401k15h15_263 (ChainAt.cons partP401k15h15_264 (chainP401k15h15_265))))))))

private theorem partP401k15h15_277 : entry false policyP401k15h15 15 15 254000 229633 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP401k15h15_278 : entry false policyP401k15h15 15 15 229633 199407 4 1826055 500000 1000000 = true := by
  decide +kernel

private theorem partP401k15h15_279 : entry false policyP401k15h15 15 15 199407 167071 4 1441479 500000 1000000 = true := by
  decide +kernel

private theorem chainP401k15h15_280 : ChainAt false policyP401k15h15 15 15 167071 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 167071) < 500000)

private theorem chainP401k15h15_0 : ChainAt false policyP401k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainP401k15h15_1) (ChainAt.cons partP401k15h15_277 (ChainAt.cons partP401k15h15_278 (ChainAt.cons partP401k15h15_279 (chainP401k15h15_280))))

private theorem coverP401k15h15 : Covers false policyP401k15h15 15 15 :=
  chainP401k15h15_0

theorem rangeP401k15h15 : Section false 401 401 15 15 :=
  section_of (N:=401) (M:=401) (k:=15) (H:=15) (p:=13421) (u:=100325) (P:=28178) coverP401k15h15 tollP401k15h15 gainP401k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordForceCheck
