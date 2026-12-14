module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 590 to 603, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP590k19h19 : Mid.Policy := ⟨590, 603, 8, 5, 10790, 99856, false⟩

private theorem gainP590k19h19 : WorstPoint.Gram.checkGain false 19 38623 590 14 = true := by
  decide +kernel

private theorem tollP590k19h19 : WorstPoint.crestToll policyP590k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP590k19h19_0 : entry false policyP590k19h19 19 19 254000 175797 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_1 : entry false policyP590k19h19 19 19 175797 158467 4 1680639 0 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_2 : entry false policyP590k19h19 19 19 158467 150586 4 1595829 0 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_3 : entry false policyP590k19h19 19 19 150586 146794 4 1555729 0 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_4 : entry false policyP590k19h19 19 19 146794 144692 5 1536061 0 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_5 : entry false policyP590k19h19 19 19 144692 143649 5 1525049 0 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_6 : entry false policyP590k19h19 19 19 143649 143120 5 1519555 0 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_7 : entry false policyP590k19h19 19 19 143120 142843 5 1516761 0 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_9 : entry false policyP590k19h19 19 19 142843 133158 5 1515295 0 172652 = true := by
  decide +kernel

private theorem partP590k19h19_10 : entry false policyP590k19h19 19 19 133158 129002 5 1463145 0 172652 = true := by
  decide +kernel

private theorem partP590k19h19_11 : entry false policyP590k19h19 19 19 129002 127332 5 1440185 0 172652 = true := by
  decide +kernel

private theorem partP590k19h19_12 : entry false policyP590k19h19 19 19 127332 126611 5 1430857 0 172652 = true := by
  decide +kernel

private theorem partP590k19h19_13 : entry false policyP590k19h19 19 19 126611 126052 5 1426809 0 172652 = true := by
  decide +kernel

private theorem partP590k19h19_15 : entry false policyP590k19h19 19 19 126052 119045 5 1423665 0 86326 = true := by
  decide +kernel

private theorem partP590k19h19_16 : entry false policyP590k19h19 19 19 119045 112537 5 1383627 0 86326 = true := by
  decide +kernel

private theorem partP590k19h19_17 : entry false policyP590k19h19 19 19 112537 108078 5 1345373 0 86326 = true := by
  decide +kernel

private theorem partP590k19h19_18 : entry false policyP590k19h19 19 19 108078 105679 5 1318521 0 86326 = true := by
  decide +kernel

private theorem partP590k19h19_19 : entry false policyP590k19h19 19 19 105679 104420 5 1303845 0 86326 = true := by
  decide +kernel

private theorem partP590k19h19_20 : entry false policyP590k19h19 19 19 104420 103418 5 1296075 0 86326 = true := by
  decide +kernel

private theorem partP590k19h19_21 : entry false policyP590k19h19 19 19 103418 102927 5 1289859 0 86326 = true := by
  decide +kernel

private theorem partP590k19h19_22 : entry false policyP590k19h19 19 19 102927 102656 5 1286801 0 86326 = true := by
  decide +kernel

private theorem partP590k19h19_24 : entry false policyP590k19h19 19 19 102656 95180 5 597013882122 0 43163 = true := by
  decide +kernel

private theorem partP590k19h19_25 : entry false policyP590k19h19 19 19 95180 85679 4 668865906426 0 43163 = true := by
  decide +kernel

private theorem partP590k19h19_26 : entry false policyP590k19h19 19 19 85679 73715 4 707281881630 0 43163 = true := by
  decide +kernel

private theorem partP590k19h19_27 : entry false policyP590k19h19 19 19 73715 58764 4 756753846284 0 43163 = true := by
  decide +kernel

private theorem partP590k19h19_28 : entry false policyP590k19h19 19 19 58764 40006 4 820439793600 0 43163 = true := by
  decide +kernel

private theorem partP590k19h19_29 : entry false policyP590k19h19 19 19 40006 14753 4 803570 0 43163 = true := by
  decide +kernel

private theorem partP590k19h19_30 : entry false policyP590k19h19 19 19 14753 0 2 489358 0 43163 = true := by
  decide +kernel

private theorem chainP590k19h19_27 : ChainAt false policyP590k19h19 19 19 73715 0 43163 :=
  ChainAt.cons partP590k19h19_27 (ChainAt.cons partP590k19h19_28 (ChainAt.cons partP590k19h19_29 (ChainAt.endAt partP590k19h19_30)))

private theorem partP590k19h19_31 : entry false policyP590k19h19 19 19 102656 99129 5 437055669102 43163 86326 = true := by
  decide +kernel

private theorem partP590k19h19_32 : entry false policyP590k19h19 19 19 99129 94835 5 450441657512 43163 86326 = true := by
  decide +kernel

private theorem partP590k19h19_33 : entry false policyP590k19h19 19 19 94835 89595 5 466855642742 43163 86326 = true := by
  decide +kernel

private theorem partP590k19h19_34 : entry false policyP590k19h19 19 19 89595 83261 5 487061623638 43163 86326 = true := by
  decide +kernel

private theorem partP590k19h19_35 : entry false policyP590k19h19 19 19 83261 75515 5 511753598748 43163 86326 = true := by
  decide +kernel

private theorem partP590k19h19_36 : entry false policyP590k19h19 19 19 75515 66109 5 542361565142 43163 86326 = true := by
  decide +kernel

private theorem partP590k19h19_37 : entry false policyP590k19h19 19 19 66109 54656 5 580169518470 43163 86326 = true := by
  decide +kernel

private theorem partP590k19h19_38 : entry false policyP590k19h19 19 19 54656 39799 5 822398 43163 86326 = true := by
  decide +kernel

private theorem partP590k19h19_39 : entry false policyP590k19h19 19 19 39799 16961 5 636584 43163 86326 = true := by
  decide +kernel

private theorem chainP590k19h19_40 : ChainAt false policyP590k19h19 19 19 16961 43163 86326 :=
  ChainAt.close (by decide +kernel : min 86326 (Maple.exteriorCost 16961) < 43163)

private theorem chainP590k19h19_34 : ChainAt false policyP590k19h19 19 19 89595 43163 86326 :=
  ChainAt.cons partP590k19h19_34 (ChainAt.cons partP590k19h19_35 (ChainAt.cons partP590k19h19_36 (ChainAt.cons partP590k19h19_37 (ChainAt.cons partP590k19h19_38 (ChainAt.cons partP590k19h19_39 (chainP590k19h19_40))))))

private theorem chainP590k19h19_23 : ChainAt false policyP590k19h19 19 19 102656 0 86326 :=
  ChainAt.split (mid:=43163) (ChainAt.cons partP590k19h19_24 (ChainAt.cons partP590k19h19_25 (ChainAt.cons partP590k19h19_26 (chainP590k19h19_27)))) (ChainAt.cons partP590k19h19_31 (ChainAt.cons partP590k19h19_32 (ChainAt.cons partP590k19h19_33 (chainP590k19h19_34))))

private theorem partP590k19h19_41 : entry false policyP590k19h19 19 19 126052 117866 5 1340653 86326 172652 = true := by
  decide +kernel

private theorem partP590k19h19_42 : entry false policyP590k19h19 19 19 117866 113360 5 1282987 86326 172652 = true := by
  decide +kernel

private theorem partP590k19h19_43 : entry false policyP590k19h19 19 19 113360 110497 5 1249925 86326 172652 = true := by
  decide +kernel

private theorem partP590k19h19_44 : entry false policyP590k19h19 19 19 110497 108690 5 1228377 86326 172652 = true := by
  decide +kernel

private theorem partP590k19h19_45 : entry false policyP590k19h19 19 19 108690 107628 5 1214547 86326 172652 = true := by
  decide +kernel

private theorem partP590k19h19_46 : entry false policyP590k19h19 19 19 107628 107043 5 1206333 86326 172652 = true := by
  decide +kernel

private theorem partP590k19h19_47 : entry false policyP590k19h19 19 19 107043 106736 5 1201781 86326 172652 = true := by
  decide +kernel

private theorem partP590k19h19_49 : entry false policyP590k19h19 19 19 106736 104014 5 1199383 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_50 : entry false policyP590k19h19 19 19 104014 102316 5 1177875 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_51 : entry false policyP590k19h19 19 19 102316 101238 5 1164221 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_52 : entry false policyP590k19h19 19 19 101238 100562 5 1155453 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_53 : entry false policyP590k19h19 19 19 100562 100195 5 1149915 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_54 : entry false policyP590k19h19 19 19 100195 99940 5 289095435990 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_55 : entry false policyP590k19h19 19 19 99940 99614 5 290045434836 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_56 : entry false policyP590k19h19 19 19 99614 99226 5 291261433356 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_57 : entry false policyP590k19h19 19 19 99226 98769 5 292709431584 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_58 : entry false policyP590k19h19 19 19 98769 98246 5 294415429486 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_59 : entry false policyP590k19h19 19 19 98246 97594 5 296369427066 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_60 : entry false policyP590k19h19 19 19 97594 96808 5 298807424024 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_61 : entry false policyP590k19h19 19 19 96808 95861 5 301751420318 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_62 : entry false policyP590k19h19 19 19 95861 94643 5 305303415798 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_63 : entry false policyP590k19h19 19 19 94643 93156 5 309879409886 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_64 : entry false policyP590k19h19 19 19 93156 91335 5 315481402520 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_65 : entry false policyP590k19h19 19 19 91335 89165 5 322361393264 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_66 : entry false policyP590k19h19 19 19 89165 86513 5 330589381874 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_67 : entry false policyP590k19h19 19 19 86513 83221 5 340687367384 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_68 : entry false policyP590k19h19 19 19 83221 79197 5 353291348438 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_69 : entry false policyP590k19h19 19 19 79197 74290 5 368803323652 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_70 : entry false policyP590k19h19 19 19 74290 68154 5 387875290564 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_71 : entry false policyP590k19h19 19 19 68154 59949 5 831652 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_72 : entry false policyP590k19h19 19 19 59949 47567 5 722410 86326 129489 = true := by
  decide +kernel

private theorem partP590k19h19_73 : entry false policyP590k19h19 19 19 47567 24501 5 492822 86326 129489 = true := by
  decide +kernel

private theorem chainP590k19h19_74 : ChainAt false policyP590k19h19 19 19 24501 86326 129489 :=
  ChainAt.close (by decide +kernel : min 129489 (Maple.exteriorCost 24501) < 86326)

private theorem chainP590k19h19_67 : ChainAt false policyP590k19h19 19 19 86513 86326 129489 :=
  ChainAt.cons partP590k19h19_67 (ChainAt.cons partP590k19h19_68 (ChainAt.cons partP590k19h19_69 (ChainAt.cons partP590k19h19_70 (ChainAt.cons partP590k19h19_71 (ChainAt.cons partP590k19h19_72 (ChainAt.cons partP590k19h19_73 (chainP590k19h19_74)))))))

private theorem chainP590k19h19_53 : ChainAt false policyP590k19h19 19 19 100562 86326 129489 :=
  ChainAt.cons partP590k19h19_53 (ChainAt.cons partP590k19h19_54 (ChainAt.cons partP590k19h19_55 (ChainAt.cons partP590k19h19_56 (ChainAt.cons partP590k19h19_57 (ChainAt.cons partP590k19h19_58 (ChainAt.cons partP590k19h19_59 (ChainAt.cons partP590k19h19_60 (ChainAt.cons partP590k19h19_61 (ChainAt.cons partP590k19h19_62 (ChainAt.cons partP590k19h19_63 (ChainAt.cons partP590k19h19_64 (ChainAt.cons partP590k19h19_65 (ChainAt.cons partP590k19h19_66 (chainP590k19h19_67))))))))))))))

private theorem partP590k19h19_75 : entry false policyP590k19h19 19 19 106736 104080 5 1122103 129489 172652 = true := by
  decide +kernel

private theorem partP590k19h19_76 : entry false policyP590k19h19 19 19 104080 102159 5 1097019 129489 172652 = true := by
  decide +kernel

private theorem partP590k19h19_77 : entry false policyP590k19h19 19 19 102159 100921 5 1078395 129489 172652 = true := by
  decide +kernel

private theorem partP590k19h19_78 : entry false policyP590k19h19 19 19 100921 100085 5 1066165 129489 172652 = true := by
  decide +kernel

private theorem partP590k19h19_79 : entry false policyP590k19h19 19 19 100085 99582 5 1057799 129489 172652 = true := by
  decide +kernel

private theorem partP590k19h19_80 : entry false policyP590k19h19 19 19 99582 99234 5 1052723 129489 172652 = true := by
  decide +kernel

private theorem partP590k19h19_81 : entry false policyP590k19h19 19 19 99234 99006 5 1049193 129489 172652 = true := by
  decide +kernel

private theorem partP590k19h19_83 : entry false policyP590k19h19 19 19 99006 97279 5 138863185732 129489 151070 = true := by
  decide +kernel

private theorem partP590k19h19_84 : entry false policyP590k19h19 19 19 97279 95093 5 145201174254 129489 151070 = true := by
  decide +kernel

private theorem partP590k19h19_85 : entry false policyP590k19h19 19 19 95093 92268 5 153253159142 129489 151070 = true := by
  decide +kernel

private theorem partP590k19h19_86 : entry false policyP590k19h19 19 19 92268 88635 5 163701138542 129489 151070 = true := by
  decide +kernel

private theorem partP590k19h19_87 : entry false policyP590k19h19 19 19 88635 83952 5 177215110014 129489 151070 = true := by
  decide +kernel

private theorem partP590k19h19_88 : entry false policyP590k19h19 19 19 83952 77771 5 194759069120 129489 151070 = true := by
  decide +kernel

private theorem partP590k19h19_89 : entry false policyP590k19h19 19 19 77771 69478 5 218139005502 129489 151070 = true := by
  decide +kernel

private theorem partP590k19h19_90 : entry false policyP590k19h19 19 19 69478 57415 5 249922890308 129489 151070 = true := by
  decide +kernel

private theorem chainP590k19h19_91 : ChainAt false policyP590k19h19 19 19 57415 129489 151070 :=
  ChainAt.close (by decide +kernel : min 151070 (Maple.exteriorCost 57415) < 129489)

private theorem partP590k19h19_92 : entry false policyP590k19h19 19 19 99006 96642 5 988897 151070 172652 = true := by
  decide +kernel

private theorem partP590k19h19_93 : entry false policyP590k19h19 19 19 96642 94924 5 960633 151070 172652 = true := by
  decide +kernel

private theorem partP590k19h19_94 : entry false policyP590k19h19 19 19 94924 92732 5 77389016690 151070 172652 = true := by
  decide +kernel

private theorem partP590k19h19_95 : entry false policyP590k19h19 19 19 92732 89846 5 85424996418 151070 172652 = true := by
  decide +kernel

private theorem partP590k19h19_96 : entry false policyP590k19h19 19 19 89846 86033 5 96048967618 151070 172652 = true := by
  decide +kernel

private theorem partP590k19h19_97 : entry false policyP590k19h19 19 19 86033 80656 5 110166924990 151070 172652 = true := by
  decide +kernel

private theorem partP590k19h19_98 : entry false policyP590k19h19 19 19 80656 72904 5 130232852086 151070 172652 = true := by
  decide +kernel

private theorem partP590k19h19_99 : entry false policyP590k19h19 19 19 72904 56872 5 159500686946 151070 172652 = true := by
  decide +kernel

private theorem chainP590k19h19_100 : ChainAt false policyP590k19h19 19 19 56872 151070 172652 :=
  ChainAt.close (by decide +kernel : min 172652 (Maple.exteriorCost 56872) < 151070)

private theorem chainP590k19h19_82 : ChainAt false policyP590k19h19 19 19 99006 129489 172652 :=
  ChainAt.split (mid:=151070) (ChainAt.cons partP590k19h19_83 (ChainAt.cons partP590k19h19_84 (ChainAt.cons partP590k19h19_85 (ChainAt.cons partP590k19h19_86 (ChainAt.cons partP590k19h19_87 (ChainAt.cons partP590k19h19_88 (ChainAt.cons partP590k19h19_89 (ChainAt.cons partP590k19h19_90 (chainP590k19h19_91))))))))) (ChainAt.cons partP590k19h19_92 (ChainAt.cons partP590k19h19_93 (ChainAt.cons partP590k19h19_94 (ChainAt.cons partP590k19h19_95 (ChainAt.cons partP590k19h19_96 (ChainAt.cons partP590k19h19_97 (ChainAt.cons partP590k19h19_98 (ChainAt.cons partP590k19h19_99 (chainP590k19h19_100)))))))))

private theorem chainP590k19h19_79 : ChainAt false policyP590k19h19 19 19 100085 129489 172652 :=
  ChainAt.cons partP590k19h19_79 (ChainAt.cons partP590k19h19_80 (ChainAt.cons partP590k19h19_81 (chainP590k19h19_82)))

private theorem chainP590k19h19_48 : ChainAt false policyP590k19h19 19 19 106736 86326 172652 :=
  ChainAt.split (mid:=129489) (ChainAt.cons partP590k19h19_49 (ChainAt.cons partP590k19h19_50 (ChainAt.cons partP590k19h19_51 (ChainAt.cons partP590k19h19_52 (chainP590k19h19_53))))) (ChainAt.cons partP590k19h19_75 (ChainAt.cons partP590k19h19_76 (ChainAt.cons partP590k19h19_77 (ChainAt.cons partP590k19h19_78 (chainP590k19h19_79)))))

private theorem chainP590k19h19_14 : ChainAt false policyP590k19h19 19 19 126052 0 172652 :=
  ChainAt.split (mid:=86326) (ChainAt.cons partP590k19h19_15 (ChainAt.cons partP590k19h19_16 (ChainAt.cons partP590k19h19_17 (ChainAt.cons partP590k19h19_18 (ChainAt.cons partP590k19h19_19 (ChainAt.cons partP590k19h19_20 (ChainAt.cons partP590k19h19_21 (ChainAt.cons partP590k19h19_22 (chainP590k19h19_23))))))))) (ChainAt.cons partP590k19h19_41 (ChainAt.cons partP590k19h19_42 (ChainAt.cons partP590k19h19_43 (ChainAt.cons partP590k19h19_44 (ChainAt.cons partP590k19h19_45 (ChainAt.cons partP590k19h19_46 (ChainAt.cons partP590k19h19_47 (chainP590k19h19_48))))))))

private theorem chainP590k19h19_13 : ChainAt false policyP590k19h19 19 19 126611 0 172652 :=
  ChainAt.cons partP590k19h19_13 (chainP590k19h19_14)

private theorem partP590k19h19_101 : entry false policyP590k19h19 19 19 142843 133202 5 1360501 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_102 : entry false policyP590k19h19 19 19 133202 125855 5 1281153 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_103 : entry false policyP590k19h19 19 19 125855 120131 5 1215821 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_104 : entry false policyP590k19h19 19 19 120131 115646 5 1161291 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_105 : entry false policyP590k19h19 19 19 115646 111868 5 1115859 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_106 : entry false policyP590k19h19 19 19 111868 108606 5 1075387 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_107 : entry false policyP590k19h19 19 19 108606 105829 5 1038537 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_108 : entry false policyP590k19h19 19 19 105829 103504 5 1005537 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_109 : entry false policyP590k19h19 19 19 103504 101139 5 976577 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_110 : entry false policyP590k19h19 19 19 101139 98922 5 945677 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_111 : entry false policyP590k19h19 19 19 98922 96818 5 915183 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_112 : entry false policyP590k19h19 19 19 96818 94736 5 884639 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_113 : entry false policyP590k19h19 19 19 94736 92402 5 852597 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_114 : entry false policyP590k19h19 19 19 92402 89941 5 814059 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_115 : entry false policyP590k19h19 19 19 89941 86573 5 19682789300 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_116 : entry false policyP590k19h19 19 19 86573 79499 5 32040731834 172652 1000000 = true := by
  decide +kernel

private theorem partP590k19h19_117 : entry false policyP590k19h19 19 19 79499 62137 5 58226507056 172652 1000000 = true := by
  decide +kernel

private theorem chainP590k19h19_118 : ChainAt false policyP590k19h19 19 19 62137 172652 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62137) < 172652)

private theorem chainP590k19h19_105 : ChainAt false policyP590k19h19 19 19 115646 172652 1000000 :=
  ChainAt.cons partP590k19h19_105 (ChainAt.cons partP590k19h19_106 (ChainAt.cons partP590k19h19_107 (ChainAt.cons partP590k19h19_108 (ChainAt.cons partP590k19h19_109 (ChainAt.cons partP590k19h19_110 (ChainAt.cons partP590k19h19_111 (ChainAt.cons partP590k19h19_112 (ChainAt.cons partP590k19h19_113 (ChainAt.cons partP590k19h19_114 (ChainAt.cons partP590k19h19_115 (ChainAt.cons partP590k19h19_116 (ChainAt.cons partP590k19h19_117 (chainP590k19h19_118)))))))))))))

private theorem chainP590k19h19_8 : ChainAt false policyP590k19h19 19 19 142843 0 1000000 :=
  ChainAt.split (mid:=172652) (ChainAt.cons partP590k19h19_9 (ChainAt.cons partP590k19h19_10 (ChainAt.cons partP590k19h19_11 (ChainAt.cons partP590k19h19_12 (chainP590k19h19_13))))) (ChainAt.cons partP590k19h19_101 (ChainAt.cons partP590k19h19_102 (ChainAt.cons partP590k19h19_103 (ChainAt.cons partP590k19h19_104 (chainP590k19h19_105)))))

private theorem coverP590k19h19 : Covers false policyP590k19h19 19 19 :=
  ChainAt.cons partP590k19h19_0 (ChainAt.cons partP590k19h19_1 (ChainAt.cons partP590k19h19_2 (ChainAt.cons partP590k19h19_3 (ChainAt.cons partP590k19h19_4 (ChainAt.cons partP590k19h19_5 (ChainAt.cons partP590k19h19_6 (ChainAt.cons partP590k19h19_7 (chainP590k19h19_8))))))))

theorem rangeP590k19h19 : Section false 590 603 19 19 :=
  section_of (p:=10790) (u:=99856) (P:=38623) coverP590k19h19 tollP590k19h19 gainP590k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
