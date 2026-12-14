module

public import Conjectures.Erdos272.BarForceChain

/-! Refined column bounds for boards 450 to 453, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP450k16h16 : Mid.Policy := ⟨450, 453, 36, 16, 12316, 100114, false⟩

private theorem gainP450k16h16 : WorstPoint.Gram.checkGain false 16 30776 450 4 = true := by
  decide +kernel

private theorem tollP450k16h16 : WorstPoint.crestToll policyP450k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP450k16h16_1 : entry false policyP450k16h16 16 16 254000 240951 4 6054006055 0 500000 = true := by
  decide +kernel

private theorem partP450k16h16_2 : entry false policyP450k16h16 16 16 240951 236666 4 6055974527 0 500000 = true := by
  decide +kernel

private theorem partP450k16h16_3 : entry false policyP450k16h16 16 16 236666 234694 4 6051956985 0 500000 = true := by
  decide +kernel

private theorem partP450k16h16_4 : entry false policyP450k16h16 16 16 234694 233025 4 6053948863 0 500000 = true := by
  decide +kernel

private theorem partP450k16h16_6 : entry false policyP450k16h16 16 16 233025 217270 4 5653941561 0 250000 = true := by
  decide +kernel

private theorem partP450k16h16_7 : entry false policyP450k16h16 16 16 217270 206121 4 5453874943 0 250000 = true := by
  decide +kernel

private theorem partP450k16h16_8 : entry false policyP450k16h16 16 16 206121 199666 4 5251826275 0 250000 = true := by
  decide +kernel

private theorem partP450k16h16_9 : entry false policyP450k16h16 16 16 199666 197321 4 5251797613 0 250000 = true := by
  decide +kernel

private theorem partP450k16h16_10 : entry false policyP450k16h16 16 16 197321 193964 4 5251787085 0 250000 = true := by
  decide +kernel

private theorem partP450k16h16_11 : entry false policyP450k16h16 16 16 193964 192679 4 5251771905 0 250000 = true := by
  decide +kernel

private theorem partP450k16h16_13 : entry false policyP450k16h16 16 16 192679 180850 4 5051765861 0 125000 = true := by
  decide +kernel

private theorem partP450k16h16_14 : entry false policyP450k16h16 16 16 180850 169756 4 4851710911 0 125000 = true := by
  decide +kernel

private theorem partP450k16h16_15 : entry false policyP450k16h16 16 16 169756 161810 4 4851657911 0 125000 = true := by
  decide +kernel

private theorem partP450k16h16_16 : entry false policyP450k16h16 16 16 161810 155508 4 4651618677 0 125000 = true := by
  decide +kernel

private theorem partP450k16h16_17 : entry false policyP450k16h16 16 16 155508 150186 4 4651587033 0 125000 = true := by
  decide +kernel

private theorem partP450k16h16_18 : entry false policyP450k16h16 16 16 150186 145770 4 4651559805 0 125000 = true := by
  decide +kernel

private theorem partP450k16h16_19 : entry false policyP450k16h16 16 16 145770 142205 4 4651536845 0 125000 = true := by
  decide +kernel

private theorem partP450k16h16_20 : entry false policyP450k16h16 16 16 142205 140058 4 4651518055 0 125000 = true := by
  decide +kernel

private theorem partP450k16h16_21 : entry false policyP450k16h16 16 16 140058 137958 4 4651506625 0 125000 = true := by
  decide +kernel

private theorem partP450k16h16_23 : entry false policyP450k16h16 16 16 137958 127826 4 4651495359 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_24 : entry false policyP450k16h16 16 16 127826 120989 4 4651439763 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_25 : entry false policyP450k16h16 16 16 120989 113849 4 4673401013 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_26 : entry false policyP450k16h16 16 16 113849 106702 4 4473359135 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_27 : entry false policyP450k16h16 16 16 106702 101513 4 4473316085 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_28 : entry false policyP450k16h16 16 16 101513 96719 5 4473283919 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_29 : entry false policyP450k16h16 16 16 96719 92699 5 4473253461 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_30 : entry false policyP450k16h16 16 16 92699 89480 5 4473227335 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_31 : entry false policyP450k16h16 16 16 89480 87273 5 4473206003 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_32 : entry false policyP450k16h16 16 16 87273 85383 5 4473191155 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_33 : entry false policyP450k16h16 16 16 85383 83990 5 4673178489 0 62500 = true := by
  decide +kernel

private theorem partP450k16h16_35 : entry false policyP450k16h16 16 16 83990 80356 5 4493168735 0 31250 = true := by
  decide +kernel

private theorem partP450k16h16_36 : entry false policyP450k16h16 16 16 80356 77381 5 4493143379 0 31250 = true := by
  decide +kernel

private theorem partP450k16h16_37 : entry false policyP450k16h16 16 16 77381 73971 4 716259833956 0 31250 = true := by
  decide +kernel

private theorem partP450k16h16_38 : entry false policyP450k16h16 16 16 73971 69033 4 730297823202 0 31250 = true := by
  decide +kernel

private theorem partP450k16h16_39 : entry false policyP450k16h16 16 16 69033 62060 4 750805806770 0 31250 = true := by
  decide +kernel

private theorem partP450k16h16_40 : entry false policyP450k16h16 16 16 62060 52262 4 780147781620 0 31250 = true := by
  decide +kernel

private theorem partP450k16h16_41 : entry false policyP450k16h16 16 16 52262 38546 4 822165741600 0 31250 = true := by
  decide +kernel

private theorem partP450k16h16_42 : entry false policyP450k16h16 16 16 38546 19219 4 882645672970 0 31250 = true := by
  decide +kernel

private theorem partP450k16h16_43 : entry false policyP450k16h16 16 16 19219 0 3 559532 0 31250 = true := by
  decide +kernel

private theorem chainP450k16h16_41 : ChainAt false policyP450k16h16 16 16 52262 0 31250 :=
  ChainAt.cons partP450k16h16_41 (ChainAt.cons partP450k16h16_42 (ChainAt.endAt partP450k16h16_43))

private theorem partP450k16h16_44 : entry false policyP450k16h16 16 16 83990 78579 5 4693119927 31250 62500 = true := by
  decide +kernel

private theorem partP450k16h16_45 : entry false policyP450k16h16 16 16 78579 74464 5 4695077765 31250 62500 = true := by
  decide +kernel

private theorem partP450k16h16_46 : entry false policyP450k16h16 16 16 74464 71490 5 4695044477 31250 62500 = true := by
  decide +kernel

private theorem partP450k16h16_47 : entry false policyP450k16h16 16 16 71490 68262 4 622071637066 31250 62500 = true := by
  decide +kernel

private theorem partP450k16h16_48 : entry false policyP450k16h16 16 16 68262 63876 4 635283622618 31250 62500 = true := by
  decide +kernel

private theorem partP450k16h16_49 : entry false policyP450k16h16 16 16 63876 57863 4 653379601744 31250 62500 = true := by
  decide +kernel

private theorem partP450k16h16_50 : entry false policyP450k16h16 16 16 57863 49677 4 678467570414 31250 62500 = true := by
  decide +kernel

private theorem partP450k16h16_51 : entry false policyP450k16h16 16 16 49677 38451 4 713163521432 31250 62500 = true := by
  decide +kernel

private theorem partP450k16h16_52 : entry false policyP450k16h16 16 16 38451 21013 4 675056 31250 62500 = true := by
  decide +kernel

private theorem partP450k16h16_53 : entry false policyP450k16h16 16 16 21013 0 3 367692 31250 62500 = true := by
  decide +kernel

private theorem chainP450k16h16_50 : ChainAt false policyP450k16h16 16 16 57863 31250 62500 :=
  ChainAt.cons partP450k16h16_50 (ChainAt.cons partP450k16h16_51 (ChainAt.cons partP450k16h16_52 (ChainAt.endAt partP450k16h16_53)))

private theorem chainP450k16h16_34 : ChainAt false policyP450k16h16 16 16 83990 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partP450k16h16_35 (ChainAt.cons partP450k16h16_36 (ChainAt.cons partP450k16h16_37 (ChainAt.cons partP450k16h16_38 (ChainAt.cons partP450k16h16_39 (ChainAt.cons partP450k16h16_40 (chainP450k16h16_41))))))) (ChainAt.cons partP450k16h16_44 (ChainAt.cons partP450k16h16_45 (ChainAt.cons partP450k16h16_46 (ChainAt.cons partP450k16h16_47 (ChainAt.cons partP450k16h16_48 (ChainAt.cons partP450k16h16_49 (chainP450k16h16_50)))))))

private theorem chainP450k16h16_27 : ChainAt false policyP450k16h16 16 16 106702 0 62500 :=
  ChainAt.cons partP450k16h16_27 (ChainAt.cons partP450k16h16_28 (ChainAt.cons partP450k16h16_29 (ChainAt.cons partP450k16h16_30 (ChainAt.cons partP450k16h16_31 (ChainAt.cons partP450k16h16_32 (ChainAt.cons partP450k16h16_33 (chainP450k16h16_34)))))))

private theorem partP450k16h16_54 : entry false policyP450k16h16 16 16 137958 123179 4 4651447265 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_55 : entry false policyP450k16h16 16 16 123179 111043 4 4873354091 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_56 : entry false policyP450k16h16 16 16 111043 102551 4 4673271473 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_57 : entry false policyP450k16h16 16 16 102551 96195 5 4673210053 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_58 : entry false policyP450k16h16 16 16 96195 91116 5 4875161883 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_59 : entry false policyP450k16h16 16 16 91116 86715 5 4875121527 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_60 : entry false policyP450k16h16 16 16 86715 83427 5 4875085173 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_61 : entry false policyP450k16h16 16 16 83427 80522 5 4875057079 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_62 : entry false policyP450k16h16 16 16 80522 78606 5 4895031543 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_63 : entry false policyP450k16h16 16 16 78606 77064 5 4895014283 62500 125000 = true := by
  decide +kernel

private theorem partP450k16h16_65 : entry false policyP450k16h16 16 16 77064 72121 5 4694999941 62500 93750 = true := by
  decide +kernel

private theorem partP450k16h16_66 : entry false policyP450k16h16 16 16 72121 68681 5 4694952963 62500 93750 = true := by
  decide +kernel

private theorem partP450k16h16_67 : entry false policyP450k16h16 16 16 68681 66269 5 4694918609 62500 93750 = true := by
  decide +kernel

private theorem partP450k16h16_68 : entry false policyP450k16h16 16 16 66269 64086 4 526327415226 62500 93750 = true := by
  decide +kernel

private theorem partP450k16h16_69 : entry false policyP450k16h16 16 16 64086 61216 4 535195400722 62500 93750 = true := by
  decide +kernel

private theorem partP450k16h16_70 : entry false policyP450k16h16 16 16 61216 57401 4 546915380534 62500 93750 = true := by
  decide +kernel

private theorem partP450k16h16_71 : entry false policyP450k16h16 16 16 57401 52320 4 562605351422 62500 93750 = true := by
  decide +kernel

private theorem partP450k16h16_72 : entry false policyP450k16h16 16 16 52320 44917 4 723924 62500 93750 = true := by
  decide +kernel

private theorem partP450k16h16_73 : entry false policyP450k16h16 16 16 44917 32903 4 614044 62500 93750 = true := by
  decide +kernel

private theorem partP450k16h16_74 : entry false policyP450k16h16 16 16 32903 7369 4 666551001668 62500 93750 = true := by
  decide +kernel

private theorem chainP450k16h16_75 : ChainAt false policyP450k16h16 16 16 7369 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 7369) < 62500)

private theorem chainP450k16h16_72 : ChainAt false policyP450k16h16 16 16 52320 62500 93750 :=
  ChainAt.cons partP450k16h16_72 (ChainAt.cons partP450k16h16_73 (ChainAt.cons partP450k16h16_74 (chainP450k16h16_75)))

private theorem partP450k16h16_76 : entry false policyP450k16h16 16 16 77064 70616 5 4894917243 93750 125000 = true := by
  decide +kernel

private theorem partP450k16h16_77 : entry false policyP450k16h16 16 16 70616 65897 5 4894841611 93750 125000 = true := by
  decide +kernel

private theorem partP450k16h16_78 : entry false policyP450k16h16 16 16 65897 62479 5 4894780069 93750 125000 = true := by
  decide +kernel

private theorem partP450k16h16_79 : entry false policyP450k16h16 16 16 62479 59864 5 4894731081 93750 125000 = true := by
  decide +kernel

private theorem partP450k16h16_80 : entry false policyP450k16h16 16 16 59864 56152 5 685432 93750 125000 = true := by
  decide +kernel

private theorem partP450k16h16_81 : entry false policyP450k16h16 16 16 56152 49371 5 620972 93750 125000 = true := by
  decide +kernel

private theorem partP450k16h16_82 : entry false policyP450k16h16 16 16 49371 34559 5 429176895706 93750 125000 = true := by
  decide +kernel

private theorem chainP450k16h16_83 : ChainAt false policyP450k16h16 16 16 34559 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 34559) < 93750)

private theorem chainP450k16h16_64 : ChainAt false policyP450k16h16 16 16 77064 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partP450k16h16_65 (ChainAt.cons partP450k16h16_66 (ChainAt.cons partP450k16h16_67 (ChainAt.cons partP450k16h16_68 (ChainAt.cons partP450k16h16_69 (ChainAt.cons partP450k16h16_70 (ChainAt.cons partP450k16h16_71 (chainP450k16h16_72)))))))) (ChainAt.cons partP450k16h16_76 (ChainAt.cons partP450k16h16_77 (ChainAt.cons partP450k16h16_78 (ChainAt.cons partP450k16h16_79 (ChainAt.cons partP450k16h16_80 (ChainAt.cons partP450k16h16_81 (ChainAt.cons partP450k16h16_82 (chainP450k16h16_83))))))))

private theorem chainP450k16h16_58 : ChainAt false policyP450k16h16 16 16 96195 62500 125000 :=
  ChainAt.cons partP450k16h16_58 (ChainAt.cons partP450k16h16_59 (ChainAt.cons partP450k16h16_60 (ChainAt.cons partP450k16h16_61 (ChainAt.cons partP450k16h16_62 (ChainAt.cons partP450k16h16_63 (chainP450k16h16_64))))))

private theorem chainP450k16h16_22 : ChainAt false policyP450k16h16 16 16 137958 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partP450k16h16_23 (ChainAt.cons partP450k16h16_24 (ChainAt.cons partP450k16h16_25 (ChainAt.cons partP450k16h16_26 (chainP450k16h16_27))))) (ChainAt.cons partP450k16h16_54 (ChainAt.cons partP450k16h16_55 (ChainAt.cons partP450k16h16_56 (ChainAt.cons partP450k16h16_57 (chainP450k16h16_58)))))

private theorem chainP450k16h16_13 : ChainAt false policyP450k16h16 16 16 192679 0 125000 :=
  ChainAt.cons partP450k16h16_13 (ChainAt.cons partP450k16h16_14 (ChainAt.cons partP450k16h16_15 (ChainAt.cons partP450k16h16_16 (ChainAt.cons partP450k16h16_17 (ChainAt.cons partP450k16h16_18 (ChainAt.cons partP450k16h16_19 (ChainAt.cons partP450k16h16_20 (ChainAt.cons partP450k16h16_21 (chainP450k16h16_22)))))))))

private theorem partP450k16h16_84 : entry false policyP450k16h16 16 16 192679 175103 4 5051724759 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_85 : entry false policyP450k16h16 16 16 175103 160308 4 5051625391 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_86 : entry false policyP450k16h16 16 16 160308 148347 4 4851535559 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_87 : entry false policyP450k16h16 16 16 148347 134506 4 4853458207 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_88 : entry false policyP450k16h16 16 16 134506 122967 4 5053362141 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_89 : entry false policyP450k16h16 16 16 122967 115035 4 5053274929 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_90 : entry false policyP450k16h16 16 16 115035 109426 4 5075210371 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_91 : entry false policyP450k16h16 16 16 109426 105610 4 5075161917 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_92 : entry false policyP450k16h16 16 16 105610 102035 4 5075127405 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_93 : entry false policyP450k16h16 16 16 102035 98054 5 5075093779 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_94 : entry false policyP450k16h16 16 16 98054 93686 5 5075054661 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_95 : entry false policyP450k16h16 16 16 93686 88570 5 5075009393 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_96 : entry false policyP450k16h16 16 16 88570 83304 5 5074952623 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_97 : entry false policyP450k16h16 16 16 83304 77304 5 5074888855 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_98 : entry false policyP450k16h16 16 16 77304 70961 5 4894807037 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_99 : entry false policyP450k16h16 16 16 70961 63705 5 4894704729 125000 250000 = true := by
  decide +kernel

private theorem partP450k16h16_100 : entry false policyP450k16h16 16 16 63705 55079 5 4896545871 125000 250000 = true := by
  decide +kernel

private theorem chainP450k16h16_101 : ChainAt false policyP450k16h16 16 16 55079 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55079) < 125000)

private theorem chainP450k16h16_98 : ChainAt false policyP450k16h16 16 16 77304 125000 250000 :=
  ChainAt.cons partP450k16h16_98 (ChainAt.cons partP450k16h16_99 (ChainAt.cons partP450k16h16_100 (chainP450k16h16_101)))

private theorem chainP450k16h16_84 : ChainAt false policyP450k16h16 16 16 192679 125000 250000 :=
  ChainAt.cons partP450k16h16_84 (ChainAt.cons partP450k16h16_85 (ChainAt.cons partP450k16h16_86 (ChainAt.cons partP450k16h16_87 (ChainAt.cons partP450k16h16_88 (ChainAt.cons partP450k16h16_89 (ChainAt.cons partP450k16h16_90 (ChainAt.cons partP450k16h16_91 (ChainAt.cons partP450k16h16_92 (ChainAt.cons partP450k16h16_93 (ChainAt.cons partP450k16h16_94 (ChainAt.cons partP450k16h16_95 (ChainAt.cons partP450k16h16_96 (ChainAt.cons partP450k16h16_97 (chainP450k16h16_98))))))))))))))

private theorem chainP450k16h16_12 : ChainAt false policyP450k16h16 16 16 192679 0 250000 :=
  ChainAt.split (mid:=125000) (chainP450k16h16_13) (chainP450k16h16_84)

private theorem partP450k16h16_102 : entry false policyP450k16h16 16 16 233025 205335 4 1911559 250000 500000 = true := by
  decide +kernel

private theorem partP450k16h16_103 : entry false policyP450k16h16 16 16 205335 187753 4 5653749751 250000 500000 = true := by
  decide +kernel

private theorem partP450k16h16_104 : entry false policyP450k16h16 16 16 187753 177760 4 5453630297 250000 500000 = true := by
  decide +kernel

private theorem partP450k16h16_105 : entry false policyP450k16h16 16 16 177760 161176 4 5253556275 250000 500000 = true := by
  decide +kernel

private theorem partP450k16h16_106 : entry false policyP450k16h16 16 16 161176 146431 4 1415395 250000 500000 = true := by
  decide +kernel

private theorem partP450k16h16_107 : entry false policyP450k16h16 16 16 146431 131908 4 1274999 250000 500000 = true := by
  decide +kernel

private theorem partP450k16h16_108 : entry false policyP450k16h16 16 16 131908 116261 4 1105441 250000 500000 = true := by
  decide +kernel

private theorem partP450k16h16_109 : entry false policyP450k16h16 16 16 116261 94604 5 836929 250000 500000 = true := by
  decide +kernel

private theorem chainP450k16h16_110 : ChainAt false policyP450k16h16 16 16 94604 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 94604) < 250000)

private theorem chainP450k16h16_109 : ChainAt false policyP450k16h16 16 16 116261 250000 500000 :=
  ChainAt.cons partP450k16h16_109 (chainP450k16h16_110)

private theorem chainP450k16h16_5 : ChainAt false policyP450k16h16 16 16 233025 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP450k16h16_6 (ChainAt.cons partP450k16h16_7 (ChainAt.cons partP450k16h16_8 (ChainAt.cons partP450k16h16_9 (ChainAt.cons partP450k16h16_10 (ChainAt.cons partP450k16h16_11 (chainP450k16h16_12))))))) (ChainAt.cons partP450k16h16_102 (ChainAt.cons partP450k16h16_103 (ChainAt.cons partP450k16h16_104 (ChainAt.cons partP450k16h16_105 (ChainAt.cons partP450k16h16_106 (ChainAt.cons partP450k16h16_107 (ChainAt.cons partP450k16h16_108 (chainP450k16h16_109))))))))

private theorem partP450k16h16_111 : entry false policyP450k16h16 16 16 254000 219885 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP450k16h16_112 : entry false policyP450k16h16 16 16 219885 180575 4 1724835 500000 1000000 = true := by
  decide +kernel

private theorem chainP450k16h16_113 : ChainAt false policyP450k16h16 16 16 180575 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 180575) < 500000)

private theorem chainP450k16h16_0 : ChainAt false policyP450k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP450k16h16_1 (ChainAt.cons partP450k16h16_2 (ChainAt.cons partP450k16h16_3 (ChainAt.cons partP450k16h16_4 (chainP450k16h16_5))))) (ChainAt.cons partP450k16h16_111 (ChainAt.cons partP450k16h16_112 (chainP450k16h16_113)))

private theorem coverP450k16h16 : Covers false policyP450k16h16 16 16 :=
  chainP450k16h16_0

theorem rangeP450k16h16 : Section false 450 453 16 16 :=
  section_of (N:=450) (M:=453) (k:=16) (H:=16) (p:=12316) (u:=100114) (P:=30776) coverP450k16h16 tollP450k16h16 gainP450k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarForceCheck
