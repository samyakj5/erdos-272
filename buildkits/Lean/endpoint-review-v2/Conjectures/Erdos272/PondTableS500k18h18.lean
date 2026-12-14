module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 537, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k18h18 : Mid.Policy := ⟨500, 537, 37, 18, 13136, 104283, false⟩

private theorem gainS500k18h18 : WorstPoint.Gram.checkGain true 18 44474 500 38 = true := by
  decide +kernel

private theorem tollS500k18h18 : WorstPoint.crestToll policyS500k18h18 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k18h18_1 : entry true policyS500k18h18 18 18 254000 243081 5 1999 0 500000 = true := by
  decide +kernel

private theorem partS500k18h18_2 : entry true policyS500k18h18 18 18 243081 241453 5 1977131 0 500000 = true := by
  decide +kernel

private theorem partS500k18h18_4 : entry true policyS500k18h18 18 18 241453 227028 5 1970517 0 250000 = true := by
  decide +kernel

private theorem partS500k18h18_5 : entry true policyS500k18h18 18 18 227028 217062 5 1910901 0 250000 = true := by
  decide +kernel

private theorem partS500k18h18_6 : entry true policyS500k18h18 18 18 217062 212255 5 1868599 0 250000 = true := by
  decide +kernel

private theorem partS500k18h18_7 : entry true policyS500k18h18 18 18 212255 210672 5 1847847 0 250000 = true := by
  decide +kernel

private theorem partS500k18h18_9 : entry true policyS500k18h18 18 18 210672 200917 5 1840963 0 125000 = true := by
  decide +kernel

private theorem partS500k18h18_10 : entry true policyS500k18h18 18 18 200917 195017 5 1797953 0 125000 = true := by
  decide +kernel

private theorem partS500k18h18_11 : entry true policyS500k18h18 18 18 195017 191863 5 1771431 0 125000 = true := by
  decide +kernel

private theorem partS500k18h18_12 : entry true policyS500k18h18 18 18 191863 187281 5 1757089 0 125000 = true := by
  decide +kernel

private theorem partS500k18h18_13 : entry true policyS500k18h18 18 18 187281 185112 5 1736041 0 125000 = true := by
  decide +kernel

private theorem partS500k18h18_14 : entry true policyS500k18h18 18 18 185112 183598 5 1725987 0 125000 = true := by
  decide +kernel

private theorem partS500k18h18_15 : entry true policyS500k18h18 18 18 183598 181039 5 1718935 0 125000 = true := by
  decide +kernel

private theorem partS500k18h18_16 : entry true policyS500k18h18 18 18 181039 178895 5 1706949 0 125000 = true := by
  decide +kernel

private theorem partS500k18h18_18 : entry true policyS500k18h18 18 18 178895 169304 5 1696841 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_19 : entry true policyS500k18h18 18 18 169304 162287 5 1650865 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_20 : entry true policyS500k18h18 18 18 162287 157167 5 1616397 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_21 : entry true policyS500k18h18 18 18 157167 152539 5 1590773 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_22 : entry true policyS500k18h18 18 18 152539 149131 5 371177938426 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_23 : entry true policyS500k18h18 18 18 149131 144284 5 383085932784 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_24 : entry true policyS500k18h18 18 18 144284 138391 5 400129924518 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_25 : entry true policyS500k18h18 18 18 138391 130037 5 421025914062 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_26 : entry true policyS500k18h18 18 18 130037 119260 5 450985898410 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_27 : entry true policyS500k18h18 18 18 119260 102864 5 490245876606 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_28 : entry true policyS500k18h18 18 18 102864 80406 5 551371839268 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_29 : entry true policyS500k18h18 18 18 80406 53236 5 638085777324 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_30 : entry true policyS500k18h18 18 18 53236 21739 5 927918 0 62500 = true := by
  decide +kernel

private theorem partS500k18h18_31 : entry true policyS500k18h18 18 18 21739 0 3 594768 0 62500 = true := by
  decide +kernel

private theorem chainS500k18h18_27 : ChainAt true policyS500k18h18 18 18 119260 0 62500 :=
  ChainAt.cons partS500k18h18_27 (ChainAt.cons partS500k18h18_28 (ChainAt.cons partS500k18h18_29 (ChainAt.cons partS500k18h18_30 (ChainAt.endAt partS500k18h18_31))))

private theorem partS500k18h18_32 : entry true policyS500k18h18 18 18 178895 166243 5 1672061 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_33 : entry true policyS500k18h18 18 18 166243 156987 5 1604965 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_34 : entry true policyS500k18h18 18 18 156987 149859 5 1553875 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_35 : entry true policyS500k18h18 18 18 149859 144119 5 1513247 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_36 : entry true policyS500k18h18 18 18 144119 137314 5 175427655068 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_37 : entry true policyS500k18h18 18 18 137314 126682 5 198965637648 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_38 : entry true policyS500k18h18 18 18 126682 112448 5 236231608220 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_39 : entry true policyS500k18h18 18 18 112448 94280 5 287105563750 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_40 : entry true policyS500k18h18 18 18 94280 72442 5 353789495770 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_41 : entry true policyS500k18h18 18 18 72442 47453 5 951400 62500 125000 = true := by
  decide +kernel

private theorem partS500k18h18_42 : entry true policyS500k18h18 18 18 47453 12109 5 654284 62500 125000 = true := by
  decide +kernel

private theorem chainS500k18h18_43 : ChainAt true policyS500k18h18 18 18 12109 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 12109) < 62500)

private theorem chainS500k18h18_41 : ChainAt true policyS500k18h18 18 18 72442 62500 125000 :=
  ChainAt.cons partS500k18h18_41 (ChainAt.cons partS500k18h18_42 (chainS500k18h18_43))

private theorem chainS500k18h18_17 : ChainAt true policyS500k18h18 18 18 178895 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS500k18h18_18 (ChainAt.cons partS500k18h18_19 (ChainAt.cons partS500k18h18_20 (ChainAt.cons partS500k18h18_21 (ChainAt.cons partS500k18h18_22 (ChainAt.cons partS500k18h18_23 (ChainAt.cons partS500k18h18_24 (ChainAt.cons partS500k18h18_25 (ChainAt.cons partS500k18h18_26 (chainS500k18h18_27)))))))))) (ChainAt.cons partS500k18h18_32 (ChainAt.cons partS500k18h18_33 (ChainAt.cons partS500k18h18_34 (ChainAt.cons partS500k18h18_35 (ChainAt.cons partS500k18h18_36 (ChainAt.cons partS500k18h18_37 (ChainAt.cons partS500k18h18_38 (ChainAt.cons partS500k18h18_39 (ChainAt.cons partS500k18h18_40 (chainS500k18h18_41))))))))))

private theorem chainS500k18h18_13 : ChainAt true policyS500k18h18 18 18 187281 0 125000 :=
  ChainAt.cons partS500k18h18_13 (ChainAt.cons partS500k18h18_14 (ChainAt.cons partS500k18h18_15 (ChainAt.cons partS500k18h18_16 (chainS500k18h18_17))))

private theorem partS500k18h18_44 : entry true policyS500k18h18 18 18 210672 197529 5 1814891 125000 250000 = true := by
  decide +kernel

private theorem partS500k18h18_45 : entry true policyS500k18h18 18 18 197529 185995 5 1745963 125000 250000 = true := by
  decide +kernel

private theorem partS500k18h18_46 : entry true policyS500k18h18 18 18 185995 178881 5 1682735 125000 250000 = true := by
  decide +kernel

private theorem partS500k18h18_47 : entry true policyS500k18h18 18 18 178881 172003 5 1642301 125000 250000 = true := by
  decide +kernel

private theorem partS500k18h18_48 : entry true policyS500k18h18 18 18 172003 167242 5 1602053 125000 250000 = true := by
  decide +kernel

private theorem partS500k18h18_49 : entry true policyS500k18h18 18 18 167242 163621 5 1573475 125000 250000 = true := by
  decide +kernel

private theorem partS500k18h18_50 : entry true policyS500k18h18 18 18 163621 160558 5 1551319 125000 250000 = true := by
  decide +kernel

private theorem partS500k18h18_51 : entry true policyS500k18h18 18 18 160558 158562 5 1532275 125000 250000 = true := by
  decide +kernel

private theorem partS500k18h18_52 : entry true policyS500k18h18 18 18 158562 156613 5 1519713 125000 250000 = true := by
  decide +kernel

private theorem partS500k18h18_54 : entry true policyS500k18h18 18 18 156613 148189 5 1507323 125000 187500 = true := by
  decide +kernel

private theorem partS500k18h18_55 : entry true policyS500k18h18 18 18 148189 138584 5 1452301 125000 187500 = true := by
  decide +kernel

private theorem partS500k18h18_56 : entry true policyS500k18h18 18 18 138584 128392 5 1386302 125000 187500 = true := by
  decide +kernel

private theorem partS500k18h18_57 : entry true policyS500k18h18 18 18 128392 115776 5 8737320512 125000 187500 = true := by
  decide +kernel

private theorem partS500k18h18_58 : entry true policyS500k18h18 18 18 115776 100187 5 52567264080 125000 187500 = true := by
  decide +kernel

private theorem partS500k18h18_59 : entry true policyS500k18h18 18 18 100187 81826 5 107919178696 125000 187500 = true := by
  decide +kernel

private theorem partS500k18h18_60 : entry true policyS500k18h18 18 18 81826 57939 5 864686 125000 187500 = true := by
  decide +kernel

private theorem chainS500k18h18_61 : ChainAt true policyS500k18h18 18 18 57939 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 57939) < 125000)

private theorem partS500k18h18_62 : entry true policyS500k18h18 18 18 156613 142639 5 1450719 187500 250000 = true := by
  decide +kernel

private theorem partS500k18h18_63 : entry true policyS500k18h18 18 18 142639 131972 5 1340653 187500 250000 = true := by
  decide +kernel

private theorem partS500k18h18_64 : entry true policyS500k18h18 18 18 131972 120542 5 1247282 187500 250000 = true := by
  decide +kernel

private theorem partS500k18h18_65 : entry true policyS500k18h18 18 18 120542 106412 5 1134518 187500 250000 = true := by
  decide +kernel

private theorem partS500k18h18_66 : entry true policyS500k18h18 18 18 106412 87536 5 965848 187500 250000 = true := by
  decide +kernel

private theorem partS500k18h18_67 : entry true policyS500k18h18 18 18 87536 53760 6 582982 187500 250000 = true := by
  decide +kernel

private theorem chainS500k18h18_68 : ChainAt true policyS500k18h18 18 18 53760 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 53760) < 187500)

private theorem chainS500k18h18_53 : ChainAt true policyS500k18h18 18 18 156613 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partS500k18h18_54 (ChainAt.cons partS500k18h18_55 (ChainAt.cons partS500k18h18_56 (ChainAt.cons partS500k18h18_57 (ChainAt.cons partS500k18h18_58 (ChainAt.cons partS500k18h18_59 (ChainAt.cons partS500k18h18_60 (chainS500k18h18_61)))))))) (ChainAt.cons partS500k18h18_62 (ChainAt.cons partS500k18h18_63 (ChainAt.cons partS500k18h18_64 (ChainAt.cons partS500k18h18_65 (ChainAt.cons partS500k18h18_66 (ChainAt.cons partS500k18h18_67 (chainS500k18h18_68)))))))

private theorem chainS500k18h18_48 : ChainAt true policyS500k18h18 18 18 172003 125000 250000 :=
  ChainAt.cons partS500k18h18_48 (ChainAt.cons partS500k18h18_49 (ChainAt.cons partS500k18h18_50 (ChainAt.cons partS500k18h18_51 (ChainAt.cons partS500k18h18_52 (chainS500k18h18_53)))))

private theorem chainS500k18h18_8 : ChainAt true policyS500k18h18 18 18 210672 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS500k18h18_9 (ChainAt.cons partS500k18h18_10 (ChainAt.cons partS500k18h18_11 (ChainAt.cons partS500k18h18_12 (chainS500k18h18_13))))) (ChainAt.cons partS500k18h18_44 (ChainAt.cons partS500k18h18_45 (ChainAt.cons partS500k18h18_46 (ChainAt.cons partS500k18h18_47 (chainS500k18h18_48)))))

private theorem partS500k18h18_69 : entry true policyS500k18h18 18 18 241453 216440 5 1958703 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_70 : entry true policyS500k18h18 18 18 216440 203738 5 1813833 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_71 : entry true policyS500k18h18 18 18 203738 192991 5 1733745 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_72 : entry true policyS500k18h18 18 18 192991 187772 5 1661659 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_73 : entry true policyS500k18h18 18 18 187772 185358 5 1624981 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_74 : entry true policyS500k18h18 18 18 185358 183430 5 1607603 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_75 : entry true policyS500k18h18 18 18 183430 177649 5 1593523 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_76 : entry true policyS500k18h18 18 18 177649 169006 5 1550173 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_77 : entry true policyS500k18h18 18 18 169006 157313 5 1481781 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_78 : entry true policyS500k18h18 18 18 157313 145854 5 1380791 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_79 : entry true policyS500k18h18 18 18 145854 134122 5 1268981 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_80 : entry true policyS500k18h18 18 18 134122 121917 5 1134249 250000 500000 = true := by
  decide +kernel

private theorem partS500k18h18_81 : entry true policyS500k18h18 18 18 121917 101457 5 952966 250000 500000 = true := by
  decide +kernel

private theorem chainS500k18h18_82 : ChainAt true policyS500k18h18 18 18 101457 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 101457) < 250000)

private theorem chainS500k18h18_78 : ChainAt true policyS500k18h18 18 18 157313 250000 500000 :=
  ChainAt.cons partS500k18h18_78 (ChainAt.cons partS500k18h18_79 (ChainAt.cons partS500k18h18_80 (ChainAt.cons partS500k18h18_81 (chainS500k18h18_82))))

private theorem chainS500k18h18_3 : ChainAt true policyS500k18h18 18 18 241453 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k18h18_4 (ChainAt.cons partS500k18h18_5 (ChainAt.cons partS500k18h18_6 (ChainAt.cons partS500k18h18_7 (chainS500k18h18_8))))) (ChainAt.cons partS500k18h18_69 (ChainAt.cons partS500k18h18_70 (ChainAt.cons partS500k18h18_71 (ChainAt.cons partS500k18h18_72 (ChainAt.cons partS500k18h18_73 (ChainAt.cons partS500k18h18_74 (ChainAt.cons partS500k18h18_75 (ChainAt.cons partS500k18h18_76 (ChainAt.cons partS500k18h18_77 (chainS500k18h18_78))))))))))

private theorem partS500k18h18_83 : entry true policyS500k18h18 18 18 254000 222743 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS500k18h18_84 : entry true policyS500k18h18 18 18 222743 185244 5 1755927 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k18h18_85 : ChainAt true policyS500k18h18 18 18 185244 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 185244) < 500000)

private theorem chainS500k18h18_0 : ChainAt true policyS500k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k18h18_1 (ChainAt.cons partS500k18h18_2 (chainS500k18h18_3))) (ChainAt.cons partS500k18h18_83 (ChainAt.cons partS500k18h18_84 (chainS500k18h18_85)))

private theorem coverS500k18h18 : Covers true policyS500k18h18 18 18 :=
  chainS500k18h18_0

theorem rangeS500k18h18 : Section true 500 537 18 18 :=
  section_of (N:=500) (M:=537) (k:=18) (H:=18) (p:=13136) (u:=104283) (P:=44474) coverS500k18h18 tollS500k18h18 gainS500k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
