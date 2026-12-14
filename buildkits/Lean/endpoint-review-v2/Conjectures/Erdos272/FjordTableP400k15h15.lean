module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordForceChain

/-! Refined column bounds for boards 400 to 400, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordForceCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyP400k15h15 : Mid.Policy := ⟨400, 400, 39, 15, 13364, 101216, false⟩

private theorem gainP400k15h15 : WorstPoint.Gram.checkGain false 15 29547 400 1 = true := by
  decide +kernel

private theorem tollP400k15h15 : WorstPoint.crestToll policyP400k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP400k15h15_2 : entry false policyP400k15h15 15 15 254000 236962 4 5652005653 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_3 : entry false policyP400k15h15 15 15 236962 229040 4 5651957801 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_4 : entry false policyP400k15h15 15 15 229040 222252 4 5651924977 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_5 : entry false policyP400k15h15 15 15 222252 216711 4 5651896397 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_6 : entry false policyP400k15h15 15 15 216711 213867 4 5653872743 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_7 : entry false policyP400k15h15 15 15 213867 212051 4 5451860283 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_8 : entry false policyP400k15h15 15 15 212051 211108 4 5451852411 0 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_10 : entry false policyP400k15h15 15 15 211108 200163 4 5251848111 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_11 : entry false policyP400k15h15 15 15 200163 192972 4 5051799635 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_12 : entry false policyP400k15h15 15 15 192972 189734 4 5051767195 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_13 : entry false policyP400k15h15 15 15 189734 186530 4 4851752191 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_14 : entry false policyP400k15h15 15 15 186530 184673 4 4851737417 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_15 : entry false policyP400k15h15 15 15 184673 181695 4 4851728795 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_16 : entry false policyP400k15h15 15 15 181695 179306 4 4851714879 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_17 : entry false policyP400k15h15 15 15 179306 177126 4 4851703633 0 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_19 : entry false policyP400k15h15 15 15 177126 165835 4 4651693105 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_20 : entry false policyP400k15h15 15 15 165835 156011 4 4451638365 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_21 : entry false policyP400k15h15 15 15 156011 148648 4 4451589381 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_22 : entry false policyP400k15h15 15 15 148648 142305 4 4451551647 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_23 : entry false policyP400k15h15 15 15 142305 137072 4 4451518385 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_24 : entry false policyP400k15h15 15 15 137072 133742 4 4451490381 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_25 : entry false policyP400k15h15 15 15 133742 131064 4 4451472283 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_26 : entry false policyP400k15h15 15 15 131064 128997 4 4453457565 0 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_28 : entry false policyP400k15h15 15 15 128997 118738 4 4471446119 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_29 : entry false policyP400k15h15 15 15 118738 108889 4 4271387607 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_30 : entry false policyP400k15h15 15 15 108889 101233 4 4273329207 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_31 : entry false policyP400k15h15 15 15 101233 95791 5 4273281959 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_32 : entry false policyP400k15h15 15 15 95791 91182 5 4273247279 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_33 : entry false policyP400k15h15 15 15 91182 87765 5 4273217129 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_34 : entry false policyP400k15h15 15 15 87765 84978 5 4273194281 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_35 : entry false policyP400k15h15 15 15 84978 83124 5 4293175333 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_36 : entry false policyP400k15h15 15 15 83124 81126 5 4295162545 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_37 : entry false policyP400k15h15 15 15 81126 79217 5 4295148601 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_38 : entry false policyP400k15h15 15 15 79217 77386 4 9070709829831580 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_39 : entry false policyP400k15h15 15 15 77386 74581 4 8836716791825688 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_40 : entry false policyP400k15h15 15 15 74581 70675 4 8482727521816420 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_41 : entry false policyP400k15h15 15 15 70675 65192 4 7986742571802976 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_42 : entry false policyP400k15h15 15 15 65192 57534 4 7290763921782940 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_43 : entry false policyP400k15h15 15 15 57534 47013 4 6316794197752330 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_44 : entry false policyP400k15h15 15 15 47013 32710 4 4970836695704024 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_45 : entry false policyP400k15h15 15 15 32710 11734 4 2968005936731406 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_46 : entry false policyP400k15h15 15 15 11734 0 2 438296 0 31250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_41 : ChainAt false policyP400k15h15 15 15 70675 0 31250 :=
  ChainAt.cons partP400k15h15_41 (ChainAt.cons partP400k15h15_42 (ChainAt.cons partP400k15h15_43 (ChainAt.cons partP400k15h15_44 (ChainAt.cons partP400k15h15_45 (ChainAt.endAt partP400k15h15_46)))))

private theorem partP400k15h15_47 : entry false policyP400k15h15 15 15 128997 118868 4 4673420453 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_48 : entry false policyP400k15h15 15 15 118868 109904 4 4473358751 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_49 : entry false policyP400k15h15 15 15 109904 103453 4 4473301759 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_50 : entry false policyP400k15h15 15 15 103453 99054 4 4473259053 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_51 : entry false policyP400k15h15 15 15 99054 95970 4 4475229029 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_52 : entry false policyP400k15h15 15 15 95970 94057 4 4475207505 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_53 : entry false policyP400k15h15 15 15 94057 92431 4 4475193947 31250 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_55 : entry false policyP400k15h15 15 15 92431 87855 5 4475182293 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_56 : entry false policyP400k15h15 15 15 87855 83805 5 4495148837 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_57 : entry false policyP400k15h15 15 15 83805 80829 5 4495118317 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_58 : entry false policyP400k15h15 15 15 80829 78300 5 4495095309 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_59 : entry false policyP400k15h15 15 15 78300 74952 4 8266594229656810 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_60 : entry false policyP400k15h15 15 15 74952 70268 4 7832606759642714 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_61 : entry false policyP400k15h15 15 15 70268 63526 4 7222624439621838 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_62 : entry false policyP400k15h15 15 15 63526 54097 4 6338650195589038 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_63 : entry false policyP400k15h15 15 15 54097 40885 4 5088686855536324 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_64 : entry false policyP400k15h15 15 15 40885 22168 4 3298739541442544 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_65 : entry false policyP400k15h15 15 15 22168 0 3 190000380397228 31250 46875 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_60 : ChainAt false policyP400k15h15 15 15 74952 31250 46875 :=
  ChainAt.cons partP400k15h15_60 (ChainAt.cons partP400k15h15_61 (ChainAt.cons partP400k15h15_62 (ChainAt.cons partP400k15h15_63 (ChainAt.cons partP400k15h15_64 (ChainAt.endAt partP400k15h15_65)))))

private theorem partP400k15h15_66 : entry false policyP400k15h15 15 15 92431 89258 5 4475158065 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_67 : entry false policyP400k15h15 15 15 89258 86391 5 4475133719 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_68 : entry false policyP400k15h15 15 15 86391 84292 5 4495111237 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_69 : entry false policyP400k15h15 15 15 84292 82331 5 4495094437 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_70 : entry false policyP400k15h15 15 15 82331 80888 5 4495078481 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_71 : entry false policyP400k15h15 15 15 80888 79825 5 4495066573 46875 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_73 : entry false policyP400k15h15 15 15 79825 76957 4 8132529701574776 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_74 : entry false policyP400k15h15 15 15 76957 72748 4 7752540285561392 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_75 : entry false policyP400k15h15 15 15 72748 66703 4 7196555939540666 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_76 : entry false policyP400k15h15 15 15 66703 58288 4 6390578653508292 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_77 : entry false policyP400k15h15 15 15 58288 46364 4 5258610761456846 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_78 : entry false policyP400k15h15 15 15 46364 29405 4 3622657261365262 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_79 : entry false policyP400k15h15 15 15 29405 4152 4 1202725557146012 46875 54687 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_80 : ChainAt false policyP400k15h15 15 15 4152 46875 54687 :=
  ChainAt.close (by decide +kernel : min 54687 (Maple.exteriorCost 4152) < 46875)

private theorem partP400k15h15_81 : entry false policyP400k15h15 15 15 79825 77325 4 7892500281529620 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_82 : entry false policyP400k15h15 15 15 77325 73874 4 7562509467517204 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_83 : entry false policyP400k15h15 15 15 73874 68910 4 7102522217499230 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_84 : entry false policyP400k15h15 15 15 68910 61972 4 6440540719471470 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_85 : entry false policyP400k15h15 15 15 61972 52267 4 5506566899428110 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_86 : entry false policyP400k15h15 15 15 52267 38588 4 4180604165355248 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_87 : entry false policyP400k15h15 15 15 38588 18629 4 2264658045208190 54687 62500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_88 : ChainAt false policyP400k15h15 15 15 18629 54687 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 18629) < 54687)

private theorem chainP400k15h15_72 : ChainAt false policyP400k15h15 15 15 79825 46875 62500 :=
  ChainAt.split (mid:=54687) (ChainAt.cons partP400k15h15_73 (ChainAt.cons partP400k15h15_74 (ChainAt.cons partP400k15h15_75 (ChainAt.cons partP400k15h15_76 (ChainAt.cons partP400k15h15_77 (ChainAt.cons partP400k15h15_78 (ChainAt.cons partP400k15h15_79 (chainP400k15h15_80)))))))) (ChainAt.cons partP400k15h15_81 (ChainAt.cons partP400k15h15_82 (ChainAt.cons partP400k15h15_83 (ChainAt.cons partP400k15h15_84 (ChainAt.cons partP400k15h15_85 (ChainAt.cons partP400k15h15_86 (ChainAt.cons partP400k15h15_87 (chainP400k15h15_88))))))))

private theorem chainP400k15h15_71 : ChainAt false policyP400k15h15 15 15 80888 46875 62500 :=
  ChainAt.cons partP400k15h15_71 (chainP400k15h15_72)

private theorem chainP400k15h15_54 : ChainAt false policyP400k15h15 15 15 92431 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partP400k15h15_55 (ChainAt.cons partP400k15h15_56 (ChainAt.cons partP400k15h15_57 (ChainAt.cons partP400k15h15_58 (ChainAt.cons partP400k15h15_59 (chainP400k15h15_60)))))) (ChainAt.cons partP400k15h15_66 (ChainAt.cons partP400k15h15_67 (ChainAt.cons partP400k15h15_68 (ChainAt.cons partP400k15h15_69 (ChainAt.cons partP400k15h15_70 (chainP400k15h15_71))))))

private theorem chainP400k15h15_27 : ChainAt false policyP400k15h15 15 15 128997 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP400k15h15_28 (ChainAt.cons partP400k15h15_29 (ChainAt.cons partP400k15h15_30 (ChainAt.cons partP400k15h15_31 (ChainAt.cons partP400k15h15_32 (ChainAt.cons partP400k15h15_33 (ChainAt.cons partP400k15h15_34 (ChainAt.cons partP400k15h15_35 (ChainAt.cons partP400k15h15_36 (ChainAt.cons partP400k15h15_37 (ChainAt.cons partP400k15h15_38 (ChainAt.cons partP400k15h15_39 (ChainAt.cons partP400k15h15_40 (chainP400k15h15_41)))))))))))))) (ChainAt.cons partP400k15h15_47 (ChainAt.cons partP400k15h15_48 (ChainAt.cons partP400k15h15_49 (ChainAt.cons partP400k15h15_50 (ChainAt.cons partP400k15h15_51 (ChainAt.cons partP400k15h15_52 (ChainAt.cons partP400k15h15_53 (chainP400k15h15_54))))))))

private theorem partP400k15h15_89 : entry false policyP400k15h15 15 15 177126 163862 4 4851667705 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_90 : entry false policyP400k15h15 15 15 163862 152697 4 4651596643 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_91 : entry false policyP400k15h15 15 15 152697 144045 4 4651534215 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_92 : entry false policyP400k15h15 15 15 144045 136365 4 4651483853 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_93 : entry false policyP400k15h15 15 15 136365 128192 4 4651437519 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_94 : entry false policyP400k15h15 15 15 128192 121401 4 4853386531 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_95 : entry false policyP400k15h15 15 15 121401 116124 4 4673342167 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_96 : entry false policyP400k15h15 15 15 116124 111962 4 4873306885 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_97 : entry false policyP400k15h15 15 15 111962 108320 4 4673277923 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_98 : entry false policyP400k15h15 15 15 108320 105975 4 4673252147 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_99 : entry false policyP400k15h15 15 15 105975 103977 4 4673235231 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_100 : entry false policyP400k15h15 15 15 103977 102707 4 4673220611 62500 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_102 : entry false policyP400k15h15 15 15 102707 98431 4 4473211013 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_103 : entry false policyP400k15h15 15 15 98431 95310 4 4473178755 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_104 : entry false policyP400k15h15 15 15 95310 92817 4 4473154565 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_105 : entry false policyP400k15h15 15 15 92817 91077 5 4675135025 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_106 : entry false policyP400k15h15 15 15 91077 89538 5 4675121011 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_107 : entry false policyP400k15h15 15 15 89538 88398 5 4675108449 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_108 : entry false policyP400k15h15 15 15 88398 86870 5 4675099037 62500 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_110 : entry false policyP400k15h15 15 15 86870 82841 5 4495086097 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_111 : entry false policyP400k15h15 15 15 82841 79520 5 4495051601 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_112 : entry false policyP400k15h15 15 15 79520 77057 5 4495022159 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_113 : entry false policyP400k15h15 15 15 77057 74823 5 4494999677 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_114 : entry false policyP400k15h15 15 15 74823 72879 4 6860489041456452 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_115 : entry false policyP400k15h15 15 15 72879 70174 4 6602496221445264 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_116 : entry false policyP400k15h15 15 15 70174 66418 4 6242506259429022 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_117 : entry false policyP400k15h15 15 15 66418 61170 4 5742520293405020 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_118 : entry false policyP400k15h15 15 15 61170 53830 4 5038540083368142 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_119 : entry false policyP400k15h15 15 15 53830 43723 4 4046568135308014 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_120 : entry false policyP400k15h15 15 15 43723 29528 4 2656607491198724 62500 78125 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_121 : ChainAt false policyP400k15h15 15 15 29528 62500 78125 :=
  ChainAt.close (by decide +kernel : min 78125 (Maple.exteriorCost 29528) < 62500)

private theorem chainP400k15h15_111 : ChainAt false policyP400k15h15 15 15 82841 62500 78125 :=
  ChainAt.cons partP400k15h15_111 (ChainAt.cons partP400k15h15_112 (ChainAt.cons partP400k15h15_113 (ChainAt.cons partP400k15h15_114 (ChainAt.cons partP400k15h15_115 (ChainAt.cons partP400k15h15_116 (ChainAt.cons partP400k15h15_117 (ChainAt.cons partP400k15h15_118 (ChainAt.cons partP400k15h15_119 (ChainAt.cons partP400k15h15_120 (chainP400k15h15_121))))))))))

private theorem partP400k15h15_122 : entry false policyP400k15h15 15 15 86870 82464 5 4695054391 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_123 : entry false policyP400k15h15 15 15 82464 79080 5 4695013789 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_124 : entry false policyP400k15h15 15 15 79080 76099 5 4694981233 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_125 : entry false policyP400k15h15 15 15 76099 73639 5 4694951439 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_126 : entry false policyP400k15h15 15 15 73639 71967 5 4694925971 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_127 : entry false policyP400k15h15 15 15 71967 70759 5 4694908163 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_128 : entry false policyP400k15h15 15 15 70759 69414 4 5848445463329946 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_129 : entry false policyP400k15h15 15 15 69414 67512 4 5668450425320176 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_130 : entry false policyP400k15h15 15 15 67512 64958 4 5414457467305838 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_131 : entry false policyP400k15h15 15 15 64958 61308 4 5070466961285518 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_132 : entry false policyP400k15h15 15 15 61308 56338 4 4576480615254008 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_133 : entry false policyP400k15h15 15 15 56338 49547 4 3902499381205202 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_134 : entry false policyP400k15h15 15 15 49547 40064 4 2972525341121986 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_135 : entry false policyP400k15h15 15 15 40064 20997 4 1726562378922996 78125 93750 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_136 : ChainAt false policyP400k15h15 15 15 20997 78125 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 20997) < 78125)

private theorem chainP400k15h15_123 : ChainAt false policyP400k15h15 15 15 82464 78125 93750 :=
  ChainAt.cons partP400k15h15_123 (ChainAt.cons partP400k15h15_124 (ChainAt.cons partP400k15h15_125 (ChainAt.cons partP400k15h15_126 (ChainAt.cons partP400k15h15_127 (ChainAt.cons partP400k15h15_128 (ChainAt.cons partP400k15h15_129 (ChainAt.cons partP400k15h15_130 (ChainAt.cons partP400k15h15_131 (ChainAt.cons partP400k15h15_132 (ChainAt.cons partP400k15h15_133 (ChainAt.cons partP400k15h15_134 (ChainAt.cons partP400k15h15_135 (chainP400k15h15_136)))))))))))))

private theorem chainP400k15h15_109 : ChainAt false policyP400k15h15 15 15 86870 62500 93750 :=
  ChainAt.split (mid:=78125) (ChainAt.cons partP400k15h15_110 (chainP400k15h15_111)) (ChainAt.cons partP400k15h15_122 (chainP400k15h15_123))

private theorem partP400k15h15_137 : entry false policyP400k15h15 15 15 102707 97167 4 4673160745 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_138 : entry false policyP400k15h15 15 15 97167 93512 4 4673113595 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_139 : entry false policyP400k15h15 15 15 93512 90399 5 4675081115 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_140 : entry false policyP400k15h15 15 15 90399 87997 5 4675052477 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_141 : entry false policyP400k15h15 15 15 87997 85840 5 4675029707 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_142 : entry false policyP400k15h15 15 15 85840 84076 5 4695008735 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_143 : entry false policyP400k15h15 15 15 84076 82590 5 4694991155 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_144 : entry false policyP400k15h15 15 15 82590 81396 5 4694976039 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_145 : entry false policyP400k15h15 15 15 81396 80407 5 4694963677 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_146 : entry false policyP400k15h15 15 15 80407 79443 5 4694953283 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_147 : entry false policyP400k15h15 15 15 79443 78509 5 4894943213 93750 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_149 : entry false policyP400k15h15 15 15 78509 74389 5 4694932927 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_150 : entry false policyP400k15h15 15 15 74389 71219 5 4694886675 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_151 : entry false policyP400k15h15 15 15 71219 68644 5 4694848855 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_152 : entry false policyP400k15h15 15 15 68644 66706 5 4694816437 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_153 : entry false policyP400k15h15 15 15 66706 64816 4 4836402113183454 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_154 : entry false policyP400k15h15 15 15 64816 62202 4 4580409083164640 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_155 : entry false policyP400k15h15 15 15 62202 58547 4 4226418771136562 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_156 : entry false policyP400k15h15 15 15 58547 53464 4 3728432403092246 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_157 : entry false policyP400k15h15 15 15 53464 46157 4 3034451537015944 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_158 : entry false policyP400k15h15 15 15 46157 29967 4 2120479590823816 93750 109375 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_159 : ChainAt false policyP400k15h15 15 15 29967 93750 109375 :=
  ChainAt.close (by decide +kernel : min 109375 (Maple.exteriorCost 29967) < 93750)

private theorem partP400k15h15_160 : entry false policyP400k15h15 15 15 78509 74950 5 4694883423 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_161 : entry false policyP400k15h15 15 15 74950 72193 5 4694838407 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_162 : entry false policyP400k15h15 15 15 72193 69885 5 4694801107 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_163 : entry false policyP400k15h15 15 15 69885 68050 5 4694767901 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_164 : entry false policyP400k15h15 15 15 68050 66438 5 4894740165 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_165 : entry false policyP400k15h15 15 15 66438 65004 5 4894714299 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_166 : entry false policyP400k15h15 15 15 65004 63646 5 4894690073 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_167 : entry false policyP400k15h15 15 15 63646 62086 4 3956355371012416 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_168 : entry false policyP400k15h15 15 15 62086 59810 4 3744361110988828 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_169 : entry false policyP400k15h15 15 15 59810 56475 4 3434369518950128 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_170 : entry false policyP400k15h15 15 15 56475 49388 4 3022381996879224 109375 125000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_171 : ChainAt false policyP400k15h15 15 15 49388 109375 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 49388) < 109375)

private theorem chainP400k15h15_148 : ChainAt false policyP400k15h15 15 15 78509 93750 125000 :=
  ChainAt.split (mid:=109375) (ChainAt.cons partP400k15h15_149 (ChainAt.cons partP400k15h15_150 (ChainAt.cons partP400k15h15_151 (ChainAt.cons partP400k15h15_152 (ChainAt.cons partP400k15h15_153 (ChainAt.cons partP400k15h15_154 (ChainAt.cons partP400k15h15_155 (ChainAt.cons partP400k15h15_156 (ChainAt.cons partP400k15h15_157 (ChainAt.cons partP400k15h15_158 (chainP400k15h15_159))))))))))) (ChainAt.cons partP400k15h15_160 (ChainAt.cons partP400k15h15_161 (ChainAt.cons partP400k15h15_162 (ChainAt.cons partP400k15h15_163 (ChainAt.cons partP400k15h15_164 (ChainAt.cons partP400k15h15_165 (ChainAt.cons partP400k15h15_166 (ChainAt.cons partP400k15h15_167 (ChainAt.cons partP400k15h15_168 (ChainAt.cons partP400k15h15_169 (ChainAt.cons partP400k15h15_170 (chainP400k15h15_171))))))))))))

private theorem chainP400k15h15_146 : ChainAt false policyP400k15h15 15 15 80407 93750 125000 :=
  ChainAt.cons partP400k15h15_146 (ChainAt.cons partP400k15h15_147 (chainP400k15h15_148))

private theorem chainP400k15h15_101 : ChainAt false policyP400k15h15 15 15 102707 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP400k15h15_102 (ChainAt.cons partP400k15h15_103 (ChainAt.cons partP400k15h15_104 (ChainAt.cons partP400k15h15_105 (ChainAt.cons partP400k15h15_106 (ChainAt.cons partP400k15h15_107 (ChainAt.cons partP400k15h15_108 (chainP400k15h15_109)))))))) (ChainAt.cons partP400k15h15_137 (ChainAt.cons partP400k15h15_138 (ChainAt.cons partP400k15h15_139 (ChainAt.cons partP400k15h15_140 (ChainAt.cons partP400k15h15_141 (ChainAt.cons partP400k15h15_142 (ChainAt.cons partP400k15h15_143 (ChainAt.cons partP400k15h15_144 (ChainAt.cons partP400k15h15_145 (chainP400k15h15_146))))))))))

private theorem chainP400k15h15_97 : ChainAt false policyP400k15h15 15 15 111962 62500 125000 :=
  ChainAt.cons partP400k15h15_97 (ChainAt.cons partP400k15h15_98 (ChainAt.cons partP400k15h15_99 (ChainAt.cons partP400k15h15_100 (chainP400k15h15_101))))

private theorem chainP400k15h15_18 : ChainAt false policyP400k15h15 15 15 177126 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP400k15h15_19 (ChainAt.cons partP400k15h15_20 (ChainAt.cons partP400k15h15_21 (ChainAt.cons partP400k15h15_22 (ChainAt.cons partP400k15h15_23 (ChainAt.cons partP400k15h15_24 (ChainAt.cons partP400k15h15_25 (ChainAt.cons partP400k15h15_26 (chainP400k15h15_27))))))))) (ChainAt.cons partP400k15h15_89 (ChainAt.cons partP400k15h15_90 (ChainAt.cons partP400k15h15_91 (ChainAt.cons partP400k15h15_92 (ChainAt.cons partP400k15h15_93 (ChainAt.cons partP400k15h15_94 (ChainAt.cons partP400k15h15_95 (ChainAt.cons partP400k15h15_96 (chainP400k15h15_97)))))))))

private theorem chainP400k15h15_13 : ChainAt false policyP400k15h15 15 15 189734 0 125000 :=
  ChainAt.cons partP400k15h15_13 (ChainAt.cons partP400k15h15_14 (ChainAt.cons partP400k15h15_15 (ChainAt.cons partP400k15h15_16 (ChainAt.cons partP400k15h15_17 (chainP400k15h15_18)))))

private theorem partP400k15h15_172 : entry false policyP400k15h15 15 15 211108 195756 4 5451822575 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_173 : entry false policyP400k15h15 15 15 195756 185938 4 5251741669 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_174 : entry false policyP400k15h15 15 15 185938 179509 4 5051687465 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_175 : entry false policyP400k15h15 15 15 179509 172998 4 5051650967 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_176 : entry false policyP400k15h15 15 15 172998 167595 4 5051612999 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_177 : entry false policyP400k15h15 15 15 167595 162730 4 4851580465 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_178 : entry false policyP400k15h15 15 15 162730 159020 4 4851550657 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_179 : entry false policyP400k15h15 15 15 159020 156814 4 4851527457 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_180 : entry false policyP400k15h15 15 15 156814 154346 4 4851513457 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_181 : entry false policyP400k15h15 15 15 154346 152625 4 4851497607 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_182 : entry false policyP400k15h15 15 15 152625 148822 4 4851486433 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_183 : entry false policyP400k15h15 15 15 148822 143301 4 4851461373 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_184 : entry false policyP400k15h15 15 15 143301 137924 4 4851424033 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_185 : entry false policyP400k15h15 15 15 137924 133482 4 4853386479 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_186 : entry false policyP400k15h15 15 15 133482 130193 4 4853354483 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_187 : entry false policyP400k15h15 15 15 130193 127954 4 5053330375 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_188 : entry false policyP400k15h15 15 15 127954 125961 4 5053313507 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_189 : entry false policyP400k15h15 15 15 125961 124620 4 5053298263 125000 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_191 : entry false policyP400k15h15 15 15 124620 117303 4 4873287697 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_192 : entry false policyP400k15h15 15 15 117303 111079 4 4875229075 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_193 : entry false policyP400k15h15 15 15 111079 106784 4 4875176263 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_194 : entry false policyP400k15h15 15 15 106784 103532 4 4875137967 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_195 : entry false policyP400k15h15 15 15 103532 101186 4 4875107821 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_196 : entry false policyP400k15h15 15 15 101186 99746 4 4875085391 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_197 : entry false policyP400k15h15 15 15 99746 98430 4 4875071317 125000 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_199 : entry false policyP400k15h15 15 15 98430 94317 4 4675058037 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_200 : entry false policyP400k15h15 15 15 94317 91161 5 4675015699 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_201 : entry false policyP400k15h15 15 15 91161 88144 5 4874981731 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_202 : entry false policyP400k15h15 15 15 88144 85097 5 4894947503 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_203 : entry false policyP400k15h15 15 15 85097 82764 5 4894911089 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_204 : entry false policyP400k15h15 15 15 82764 80616 5 4894881767 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_205 : entry false policyP400k15h15 15 15 80616 78619 5 4894853491 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_206 : entry false policyP400k15h15 15 15 78619 76338 5 4894825939 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_207 : entry false policyP400k15h15 15 15 76338 74255 5 4894792727 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_208 : entry false policyP400k15h15 15 15 74255 72483 5 4894760475 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_209 : entry false policyP400k15h15 15 15 72483 70706 5 4894731307 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_210 : entry false policyP400k15h15 15 15 70706 68721 5 4894700119 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_211 : entry false policyP400k15h15 15 15 68721 65883 5 4896662435 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_212 : entry false policyP400k15h15 15 15 65883 62175 5 4896601407 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_213 : entry false policyP400k15h15 15 15 62175 56526 5 4896499273 125000 156250 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_214 : ChainAt false policyP400k15h15 15 15 56526 125000 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 56526) < 125000)

private theorem chainP400k15h15_203 : ChainAt false policyP400k15h15 15 15 85097 125000 156250 :=
  ChainAt.cons partP400k15h15_203 (ChainAt.cons partP400k15h15_204 (ChainAt.cons partP400k15h15_205 (ChainAt.cons partP400k15h15_206 (ChainAt.cons partP400k15h15_207 (ChainAt.cons partP400k15h15_208 (ChainAt.cons partP400k15h15_209 (ChainAt.cons partP400k15h15_210 (ChainAt.cons partP400k15h15_211 (ChainAt.cons partP400k15h15_212 (ChainAt.cons partP400k15h15_213 (chainP400k15h15_214)))))))))))

private theorem partP400k15h15_215 : entry false policyP400k15h15 15 15 98430 93148 5 4874972403 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_216 : entry false policyP400k15h15 15 15 93148 87607 5 4874903775 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_217 : entry false policyP400k15h15 15 15 87607 82039 5 4894821763 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_218 : entry false policyP400k15h15 15 15 82039 75601 5 5094722947 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_219 : entry false policyP400k15h15 15 15 75601 65183 5 5096561915 156250 187500 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_220 : ChainAt false policyP400k15h15 15 15 65183 156250 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 65183) < 156250)

private theorem chainP400k15h15_219 : ChainAt false policyP400k15h15 15 15 75601 156250 187500 :=
  ChainAt.cons partP400k15h15_219 (chainP400k15h15_220)

private theorem chainP400k15h15_198 : ChainAt false policyP400k15h15 15 15 98430 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partP400k15h15_199 (ChainAt.cons partP400k15h15_200 (ChainAt.cons partP400k15h15_201 (ChainAt.cons partP400k15h15_202 (chainP400k15h15_203))))) (ChainAt.cons partP400k15h15_215 (ChainAt.cons partP400k15h15_216 (ChainAt.cons partP400k15h15_217 (ChainAt.cons partP400k15h15_218 (chainP400k15h15_219)))))

private theorem partP400k15h15_221 : entry false policyP400k15h15 15 15 124620 114493 4 5075181659 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_222 : entry false policyP400k15h15 15 15 114493 106328 4 5075072471 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_223 : entry false policyP400k15h15 15 15 106328 99351 4 5074969775 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_224 : entry false policyP400k15h15 15 15 99351 90475 5 5074864911 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_225 : entry false policyP400k15h15 15 15 90475 77185 5 5094682123 187500 250000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_226 : ChainAt false policyP400k15h15 15 15 77185 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 77185) < 187500)

private theorem chainP400k15h15_190 : ChainAt false policyP400k15h15 15 15 124620 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partP400k15h15_191 (ChainAt.cons partP400k15h15_192 (ChainAt.cons partP400k15h15_193 (ChainAt.cons partP400k15h15_194 (ChainAt.cons partP400k15h15_195 (ChainAt.cons partP400k15h15_196 (ChainAt.cons partP400k15h15_197 (chainP400k15h15_198)))))))) (ChainAt.cons partP400k15h15_221 (ChainAt.cons partP400k15h15_222 (ChainAt.cons partP400k15h15_223 (ChainAt.cons partP400k15h15_224 (ChainAt.cons partP400k15h15_225 (chainP400k15h15_226))))))

private theorem chainP400k15h15_189 : ChainAt false policyP400k15h15 15 15 125961 125000 250000 :=
  ChainAt.cons partP400k15h15_189 (chainP400k15h15_190)

private theorem chainP400k15h15_175 : ChainAt false policyP400k15h15 15 15 179509 125000 250000 :=
  ChainAt.cons partP400k15h15_175 (ChainAt.cons partP400k15h15_176 (ChainAt.cons partP400k15h15_177 (ChainAt.cons partP400k15h15_178 (ChainAt.cons partP400k15h15_179 (ChainAt.cons partP400k15h15_180 (ChainAt.cons partP400k15h15_181 (ChainAt.cons partP400k15h15_182 (ChainAt.cons partP400k15h15_183 (ChainAt.cons partP400k15h15_184 (ChainAt.cons partP400k15h15_185 (ChainAt.cons partP400k15h15_186 (ChainAt.cons partP400k15h15_187 (ChainAt.cons partP400k15h15_188 (chainP400k15h15_189))))))))))))))

private theorem chainP400k15h15_9 : ChainAt false policyP400k15h15 15 15 211108 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP400k15h15_10 (ChainAt.cons partP400k15h15_11 (ChainAt.cons partP400k15h15_12 (chainP400k15h15_13)))) (ChainAt.cons partP400k15h15_172 (ChainAt.cons partP400k15h15_173 (ChainAt.cons partP400k15h15_174 (chainP400k15h15_175))))

private theorem partP400k15h15_227 : entry false policyP400k15h15 15 15 254000 224794 4 1999 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_228 : entry false policyP400k15h15 15 15 224794 209866 4 5653869589 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_229 : entry false policyP400k15h15 15 15 209866 200882 4 5653778667 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_230 : entry false policyP400k15h15 15 15 200882 193822 4 5653720659 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_231 : entry false policyP400k15h15 15 15 193822 189836 4 5451672843 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_232 : entry false policyP400k15h15 15 15 189836 187607 4 5451645077 250000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_234 : entry false policyP400k15h15 15 15 187607 175816 4 5253629053 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_235 : entry false policyP400k15h15 15 15 175816 160586 4 5053541101 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_236 : entry false policyP400k15h15 15 15 160586 146225 4 5053415247 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_237 : entry false policyP400k15h15 15 15 146225 133182 4 5253278109 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_238 : entry false policyP400k15h15 15 15 133182 119251 4 5255127437 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_239 : entry false policyP400k15h15 15 15 119251 102615 4 5274907789 250000 375000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_240 : ChainAt false policyP400k15h15 15 15 102615 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 102615) < 250000)

private theorem chainP400k15h15_238 : ChainAt false policyP400k15h15 15 15 133182 250000 375000 :=
  ChainAt.cons partP400k15h15_238 (ChainAt.cons partP400k15h15_239 (chainP400k15h15_240))

private theorem partP400k15h15_241 : entry false policyP400k15h15 15 15 187607 171615 4 1506143 375000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_242 : entry false policyP400k15h15 15 15 171615 153102 4 1310285 375000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_243 : entry false policyP400k15h15 15 15 153102 123275 4 865147 375000 500000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_244 : ChainAt false policyP400k15h15 15 15 123275 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 123275) < 375000)

private theorem chainP400k15h15_233 : ChainAt false policyP400k15h15 15 15 187607 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP400k15h15_234 (ChainAt.cons partP400k15h15_235 (ChainAt.cons partP400k15h15_236 (ChainAt.cons partP400k15h15_237 (chainP400k15h15_238))))) (ChainAt.cons partP400k15h15_241 (ChainAt.cons partP400k15h15_242 (ChainAt.cons partP400k15h15_243 (chainP400k15h15_244))))

private theorem chainP400k15h15_1 : ChainAt false policyP400k15h15 15 15 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP400k15h15_2 (ChainAt.cons partP400k15h15_3 (ChainAt.cons partP400k15h15_4 (ChainAt.cons partP400k15h15_5 (ChainAt.cons partP400k15h15_6 (ChainAt.cons partP400k15h15_7 (ChainAt.cons partP400k15h15_8 (chainP400k15h15_9)))))))) (ChainAt.cons partP400k15h15_227 (ChainAt.cons partP400k15h15_228 (ChainAt.cons partP400k15h15_229 (ChainAt.cons partP400k15h15_230 (ChainAt.cons partP400k15h15_231 (ChainAt.cons partP400k15h15_232 (chainP400k15h15_233)))))))

private theorem partP400k15h15_245 : entry false policyP400k15h15 15 15 254000 229617 4 1999 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_246 : entry false policyP400k15h15 15 15 229617 199310 4 1825899 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem partP400k15h15_247 : entry false policyP400k15h15 15 15 199310 166615 4 1439697 500000 1000000 = true := by
  exact Jet.confirm (by decide +kernel)

private theorem chainP400k15h15_248 : ChainAt false policyP400k15h15 15 15 166615 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166615) < 500000)

private theorem chainP400k15h15_0 : ChainAt false policyP400k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainP400k15h15_1) (ChainAt.cons partP400k15h15_245 (ChainAt.cons partP400k15h15_246 (ChainAt.cons partP400k15h15_247 (chainP400k15h15_248))))

private theorem coverP400k15h15 : Covers false policyP400k15h15 15 15 :=
  chainP400k15h15_0

theorem rangeP400k15h15 : Section false 400 400 15 15 :=
  section_of (N:=400) (M:=400) (k:=15) (H:=15) (p:=13364) (u:=101216) (P:=29547) coverP400k15h15 tollP400k15h15 gainP400k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordForceCheck
