module

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 400 to 449, witness sizes 10 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS400k10h10 : Mid.Policy := ⟨400, 449, 39, 10, 11703, 94618, false⟩

private theorem gainS400k10h10 : WorstPoint.Gram.checkGain true 10 20679 400 50 = true := by
  decide +kernel

private theorem tollS400k10h10 : WorstPoint.crestToll policyS400k10h10 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS400k10h10_1 : entry true policyS400k10h10 10 10 254000 247570 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS400k10h10_3 : entry true policyS400k10h10 10 10 247570 231454 2 1995259 0 250000 = true := by
  decide +kernel

private theorem partS400k10h10_4 : entry true policyS400k10h10 10 10 231454 225197 2 1929389 0 250000 = true := by
  decide +kernel

private theorem partS400k10h10_5 : entry true policyS400k10h10 10 10 225197 222752 2 1903199 0 250000 = true := by
  decide +kernel

private theorem partS400k10h10_6 : entry true policyS400k10h10 10 10 222752 221124 2 1892867 0 250000 = true := by
  decide +kernel

private theorem partS400k10h10_8 : entry true policyS400k10h10 10 10 221124 211721 2 1885955 0 125000 = true := by
  decide +kernel

private theorem partS400k10h10_9 : entry true policyS400k10h10 10 10 211721 207224 2 1845529 0 125000 = true := by
  decide +kernel

private theorem partS400k10h10_10 : entry true policyS400k10h10 10 10 207224 204997 2 1825877 0 125000 = true := by
  decide +kernel

private theorem partS400k10h10_11 : entry true policyS400k10h10 10 10 204997 203173 2 1816065 0 125000 = true := by
  decide +kernel

private theorem partS400k10h10_13 : entry true policyS400k10h10 10 10 203173 193619 2 1807991 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_14 : entry true policyS400k10h10 10 10 193619 186718 2 4247769335 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_15 : entry true policyS400k10h10 10 10 186718 178130 2 4247737683 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_16 : entry true policyS400k10h10 10 10 178130 167634 2 4247697465 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_17 : entry true policyS400k10h10 10 10 167634 157424 2 4247646973 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_18 : entry true policyS400k10h10 10 10 157424 145131 2 4247596315 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_19 : entry true policyS400k10h10 10 10 145131 131872 2 4249533093 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_20 : entry true policyS400k10h10 10 10 131872 119159 2 4249461817 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_21 : entry true policyS400k10h10 10 10 119159 105638 2 4049389827 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_22 : entry true policyS400k10h10 10 10 105638 94486 2 3849308929 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_23 : entry true policyS400k10h10 10 10 94486 84721 3 3849238393 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_24 : entry true policyS400k10h10 10 10 84721 76289 3 4051173327 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_25 : entry true policyS400k10h10 10 10 76289 68488 3 4051113871 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_26 : entry true policyS400k10h10 10 10 68488 61827 3 4051055861 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_27 : entry true policyS400k10h10 10 10 61827 55950 3 4071003673 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_28 : entry true policyS400k10h10 10 10 55950 51230 3 4070955223 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_29 : entry true policyS400k10h10 10 10 51230 47007 3 4070914433 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_30 : entry true policyS400k10h10 10 10 47007 44069 3 4070876315 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_31 : entry true policyS400k10h10 10 10 44069 41699 3 4070848777 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_32 : entry true policyS400k10h10 10 10 41699 40125 3 4070825885 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_33 : entry true policyS400k10h10 10 10 40125 38939 3 3870810121 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_34 : entry true policyS400k10h10 10 10 38939 37822 3 3870798191 0 62500 = true := by
  decide +kernel

private theorem partS400k10h10_36 : entry true policyS400k10h10 10 10 37822 31743 3 3670786587 0 31250 = true := by
  decide +kernel

private theorem partS400k10h10_37 : entry true policyS400k10h10 10 10 31743 27516 3 3670721335 0 31250 = true := by
  decide +kernel

private theorem partS400k10h10_38 : entry true policyS400k10h10 10 10 27516 24643 3 3670672189 0 31250 = true := by
  decide +kernel

private theorem partS400k10h10_39 : entry true policyS400k10h10 10 10 24643 22732 3 3670636595 0 31250 = true := by
  decide +kernel

private theorem partS400k10h10_40 : entry true policyS400k10h10 10 10 22732 21409 3 3470611557 0 31250 = true := by
  decide +kernel

private theorem partS400k10h10_41 : entry true policyS400k10h10 10 10 21409 20251 3 3470593745 0 31250 = true := by
  decide +kernel

private theorem partS400k10h10_42 : entry true policyS400k10h10 10 10 20251 19290 3 3470577697 0 31250 = true := by
  decide +kernel

private theorem partS400k10h10_44 : entry true policyS400k10h10 10 10 19290 16094 3 3470564025 0 15625 = true := by
  decide +kernel

private theorem partS400k10h10_45 : entry true policyS400k10h10 10 10 16094 13952 3 3270515721 0 15625 = true := by
  decide +kernel

private theorem partS400k10h10_46 : entry true policyS400k10h10 10 10 13952 12085 3 3270480747 0 15625 = true := by
  decide +kernel

private theorem partS400k10h10_47 : entry true policyS400k10h10 10 10 12085 10805 3 3270447999 0 15625 = true := by
  decide +kernel

private theorem partS400k10h10_49 : entry true policyS400k10h10 10 10 10805 7832 3 3270424061 0 7812 = true := by
  decide +kernel

private theorem partS400k10h10_50 : entry true policyS400k10h10 10 10 7832 4403 3 269097225455952 0 7812 = true := by
  decide +kernel

private theorem partS400k10h10_51 : entry true policyS400k10h10 10 10 4403 0 2 270422 0 7812 = true := by
  decide +kernel

private theorem partS400k10h10_52 : entry true policyS400k10h10 10 10 10805 8462 4 3270356505 7812 15625 = true := by
  decide +kernel

private theorem partS400k10h10_53 : entry true policyS400k10h10 10 10 8462 1988 3 291070 7812 15625 = true := by
  decide +kernel

private theorem chainS400k10h10_54 : ChainAt true policyS400k10h10 10 10 1988 7812 15625 :=
  ChainAt.close (by decide +kernel : min 15625 (Maple.exteriorCost 1988) < 7812)

private theorem chainS400k10h10_48 : ChainAt true policyS400k10h10 10 10 10805 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons partS400k10h10_49 (ChainAt.cons partS400k10h10_50 (ChainAt.endAt partS400k10h10_51))) (ChainAt.cons partS400k10h10_52 (ChainAt.cons partS400k10h10_53 (chainS400k10h10_54)))

private theorem partS400k10h10_55 : entry true policyS400k10h10 10 10 19290 16488 3 3472469395 15625 31250 = true := by
  decide +kernel

private theorem partS400k10h10_56 : entry true policyS400k10h10 10 10 16488 14066 3 3472413601 15625 31250 = true := by
  decide +kernel

private theorem partS400k10h10_57 : entry true policyS400k10h10 10 10 14066 11866 3 3472357581 15625 31250 = true := by
  decide +kernel

private theorem partS400k10h10_58 : entry true policyS400k10h10 10 10 11866 7256 4 3472296303 15625 31250 = true := by
  decide +kernel

private theorem chainS400k10h10_59 : ChainAt true policyS400k10h10 10 10 7256 15625 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 7256) < 15625)

private theorem chainS400k10h10_43 : ChainAt true policyS400k10h10 10 10 19290 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partS400k10h10_44 (ChainAt.cons partS400k10h10_45 (ChainAt.cons partS400k10h10_46 (ChainAt.cons partS400k10h10_47 (chainS400k10h10_48))))) (ChainAt.cons partS400k10h10_55 (ChainAt.cons partS400k10h10_56 (ChainAt.cons partS400k10h10_57 (ChainAt.cons partS400k10h10_58 (chainS400k10h10_59)))))

private theorem chainS400k10h10_41 : ChainAt true policyS400k10h10 10 10 21409 0 31250 :=
  ChainAt.cons partS400k10h10_41 (ChainAt.cons partS400k10h10_42 (chainS400k10h10_43))

private theorem partS400k10h10_60 : entry true policyS400k10h10 10 10 37822 32415 3 4072670789 31250 62500 = true := by
  decide +kernel

private theorem partS400k10h10_61 : entry true policyS400k10h10 10 10 32415 28448 3 4072593633 31250 62500 = true := by
  decide +kernel

private theorem partS400k10h10_62 : entry true policyS400k10h10 10 10 28448 24871 3 3872528621 31250 62500 = true := by
  decide +kernel

private theorem partS400k10h10_63 : entry true policyS400k10h10 10 10 24871 20031 3 3872461043 31250 62500 = true := by
  decide +kernel

private theorem partS400k10h10_64 : entry true policyS400k10h10 10 10 20031 13574 3 3672343941 31250 62500 = true := by
  decide +kernel

private theorem chainS400k10h10_65 : ChainAt true policyS400k10h10 10 10 13574 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 13574) < 31250)

private theorem chainS400k10h10_35 : ChainAt true policyS400k10h10 10 10 37822 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS400k10h10_36 (ChainAt.cons partS400k10h10_37 (ChainAt.cons partS400k10h10_38 (ChainAt.cons partS400k10h10_39 (ChainAt.cons partS400k10h10_40 (chainS400k10h10_41)))))) (ChainAt.cons partS400k10h10_60 (ChainAt.cons partS400k10h10_61 (ChainAt.cons partS400k10h10_62 (ChainAt.cons partS400k10h10_63 (ChainAt.cons partS400k10h10_64 (chainS400k10h10_65))))))

private theorem chainS400k10h10_27 : ChainAt true policyS400k10h10 10 10 61827 0 62500 :=
  ChainAt.cons partS400k10h10_27 (ChainAt.cons partS400k10h10_28 (ChainAt.cons partS400k10h10_29 (ChainAt.cons partS400k10h10_30 (ChainAt.cons partS400k10h10_31 (ChainAt.cons partS400k10h10_32 (ChainAt.cons partS400k10h10_33 (ChainAt.cons partS400k10h10_34 (chainS400k10h10_35))))))))

private theorem chainS400k10h10_13 : ChainAt true policyS400k10h10 10 10 203173 0 62500 :=
  ChainAt.cons partS400k10h10_13 (ChainAt.cons partS400k10h10_14 (ChainAt.cons partS400k10h10_15 (ChainAt.cons partS400k10h10_16 (ChainAt.cons partS400k10h10_17 (ChainAt.cons partS400k10h10_18 (ChainAt.cons partS400k10h10_19 (ChainAt.cons partS400k10h10_20 (ChainAt.cons partS400k10h10_21 (ChainAt.cons partS400k10h10_22 (ChainAt.cons partS400k10h10_23 (ChainAt.cons partS400k10h10_24 (ChainAt.cons partS400k10h10_25 (ChainAt.cons partS400k10h10_26 (chainS400k10h10_27))))))))))))))

private theorem partS400k10h10_66 : entry true policyS400k10h10 10 10 203173 194690 2 1793249 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_67 : entry true policyS400k10h10 10 10 194690 189315 2 1751935 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_68 : entry true policyS400k10h10 10 10 189315 186104 2 1725203 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_69 : entry true policyS400k10h10 10 10 186104 182840 2 4247713263 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_70 : entry true policyS400k10h10 10 10 182840 178164 2 4247696639 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_71 : entry true policyS400k10h10 10 10 178164 172783 2 4247672509 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_72 : entry true policyS400k10h10 10 10 172783 168090 2 4247644265 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_73 : entry true policyS400k10h10 10 10 168090 161287 2 4247619195 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_74 : entry true policyS400k10h10 10 10 161287 152945 2 4247582079 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_75 : entry true policyS400k10h10 10 10 152945 144347 2 4249535231 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_76 : entry true policyS400k10h10 10 10 144347 135306 2 4249485241 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_77 : entry true policyS400k10h10 10 10 135306 121169 2 4249430599 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_78 : entry true policyS400k10h10 10 10 121169 106845 2 4249340205 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_79 : entry true policyS400k10h10 10 10 106845 95979 3 4249241113 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_80 : entry true policyS400k10h10 10 10 95979 84500 3 4249159573 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_81 : entry true policyS400k10h10 10 10 84500 75779 3 4251065715 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_82 : entry true policyS400k10h10 10 10 75779 69140 3 4250987533 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_83 : entry true policyS400k10h10 10 10 69140 65122 3 4250922837 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_84 : entry true policyS400k10h10 10 10 65122 62622 3 4250880963 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_85 : entry true policyS400k10h10 10 10 62622 60812 3 4270853701 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_86 : entry true policyS400k10h10 10 10 60812 59181 3 4270833283 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_87 : entry true policyS400k10h10 10 10 59181 57898 3 4270814361 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_88 : entry true policyS400k10h10 10 10 57898 56175 3 4270799097 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_89 : entry true policyS400k10h10 10 10 56175 53947 3 4270778031 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_90 : entry true policyS400k10h10 10 10 53947 51034 3 4270749721 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_91 : entry true policyS400k10h10 10 10 51034 47032 3 4270710613 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_92 : entry true policyS400k10h10 10 10 47032 40823 3 4270652091 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_93 : entry true policyS400k10h10 10 10 40823 31467 3 4272545119 62500 125000 = true := by
  decide +kernel

private theorem partS400k10h10_94 : entry true policyS400k10h10 10 10 31467 18652 3 4072272265 62500 125000 = true := by
  decide +kernel

private theorem chainS400k10h10_95 : ChainAt true policyS400k10h10 10 10 18652 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 18652) < 62500)

private theorem chainS400k10h10_94 : ChainAt true policyS400k10h10 10 10 31467 62500 125000 :=
  ChainAt.cons partS400k10h10_94 (chainS400k10h10_95)

private theorem chainS400k10h10_80 : ChainAt true policyS400k10h10 10 10 95979 62500 125000 :=
  ChainAt.cons partS400k10h10_80 (ChainAt.cons partS400k10h10_81 (ChainAt.cons partS400k10h10_82 (ChainAt.cons partS400k10h10_83 (ChainAt.cons partS400k10h10_84 (ChainAt.cons partS400k10h10_85 (ChainAt.cons partS400k10h10_86 (ChainAt.cons partS400k10h10_87 (ChainAt.cons partS400k10h10_88 (ChainAt.cons partS400k10h10_89 (ChainAt.cons partS400k10h10_90 (ChainAt.cons partS400k10h10_91 (ChainAt.cons partS400k10h10_92 (ChainAt.cons partS400k10h10_93 (chainS400k10h10_94))))))))))))))

private theorem chainS400k10h10_66 : ChainAt true policyS400k10h10 10 10 203173 62500 125000 :=
  ChainAt.cons partS400k10h10_66 (ChainAt.cons partS400k10h10_67 (ChainAt.cons partS400k10h10_68 (ChainAt.cons partS400k10h10_69 (ChainAt.cons partS400k10h10_70 (ChainAt.cons partS400k10h10_71 (ChainAt.cons partS400k10h10_72 (ChainAt.cons partS400k10h10_73 (ChainAt.cons partS400k10h10_74 (ChainAt.cons partS400k10h10_75 (ChainAt.cons partS400k10h10_76 (ChainAt.cons partS400k10h10_77 (ChainAt.cons partS400k10h10_78 (ChainAt.cons partS400k10h10_79 (chainS400k10h10_80))))))))))))))

private theorem chainS400k10h10_12 : ChainAt true policyS400k10h10 10 10 203173 0 125000 :=
  ChainAt.split (mid:=62500) (chainS400k10h10_13) (chainS400k10h10_66)

private theorem partS400k10h10_96 : entry true policyS400k10h10 10 10 221124 211366 2 1867603 125000 250000 = true := by
  decide +kernel

private theorem partS400k10h10_97 : entry true policyS400k10h10 10 10 211366 206144 2 1818445 125000 250000 = true := by
  decide +kernel

private theorem partS400k10h10_98 : entry true policyS400k10h10 10 10 206144 203905 2 1791493 125000 250000 = true := by
  decide +kernel

private theorem partS400k10h10_99 : entry true policyS400k10h10 10 10 203905 202356 2 1779791 125000 250000 = true := by
  decide +kernel

private theorem partS400k10h10_101 : entry true policyS400k10h10 10 10 202356 194550 2 1771641 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_102 : entry true policyS400k10h10 10 10 194550 189593 2 1729891 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_103 : entry true policyS400k10h10 10 10 189593 186589 2 1702755 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_104 : entry true policyS400k10h10 10 10 186589 184306 2 1686059 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_105 : entry true policyS400k10h10 10 10 184306 181030 2 4247677485 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_106 : entry true policyS400k10h10 10 10 181030 176712 2 4247658883 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_107 : entry true policyS400k10h10 10 10 176712 171933 2 4247633981 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_108 : entry true policyS400k10h10 10 10 171933 167091 2 4247605883 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_109 : entry true policyS400k10h10 10 10 167091 160732 2 4247576805 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_110 : entry true policyS400k10h10 10 10 160732 153891 2 4247537611 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_111 : entry true policyS400k10h10 10 10 153891 144976 2 4249494061 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_112 : entry true policyS400k10h10 10 10 144976 131012 2 4249434885 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_113 : entry true policyS400k10h10 10 10 131012 116298 2 4249335675 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_114 : entry true policyS400k10h10 10 10 116298 103545 2 4249220119 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_115 : entry true policyS400k10h10 10 10 103545 93413 3 4249107319 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_116 : entry true policyS400k10h10 10 10 93413 85638 3 4251005649 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_117 : entry true policyS400k10h10 10 10 85638 80464 3 4250917057 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_118 : entry true policyS400k10h10 10 10 80464 74450 3 4250850795 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_119 : entry true policyS400k10h10 10 10 74450 67902 3 4250762939 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_120 : entry true policyS400k10h10 10 10 67902 59576 3 4272645191 125000 187500 = true := by
  decide +kernel

private theorem partS400k10h10_121 : entry true policyS400k10h10 10 10 59576 43971 3 4272384637 125000 187500 = true := by
  decide +kernel

private theorem chainS400k10h10_122 : ChainAt true policyS400k10h10 10 10 43971 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 43971) < 125000)

private theorem chainS400k10h10_115 : ChainAt true policyS400k10h10 10 10 103545 125000 187500 :=
  ChainAt.cons partS400k10h10_115 (ChainAt.cons partS400k10h10_116 (ChainAt.cons partS400k10h10_117 (ChainAt.cons partS400k10h10_118 (ChainAt.cons partS400k10h10_119 (ChainAt.cons partS400k10h10_120 (ChainAt.cons partS400k10h10_121 (chainS400k10h10_122)))))))

private theorem chainS400k10h10_101 : ChainAt true policyS400k10h10 10 10 202356 125000 187500 :=
  ChainAt.cons partS400k10h10_101 (ChainAt.cons partS400k10h10_102 (ChainAt.cons partS400k10h10_103 (ChainAt.cons partS400k10h10_104 (ChainAt.cons partS400k10h10_105 (ChainAt.cons partS400k10h10_106 (ChainAt.cons partS400k10h10_107 (ChainAt.cons partS400k10h10_108 (ChainAt.cons partS400k10h10_109 (ChainAt.cons partS400k10h10_110 (ChainAt.cons partS400k10h10_111 (ChainAt.cons partS400k10h10_112 (ChainAt.cons partS400k10h10_113 (ChainAt.cons partS400k10h10_114 (chainS400k10h10_115))))))))))))))

private theorem partS400k10h10_123 : entry true policyS400k10h10 10 10 202356 194161 2 1750521 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_124 : entry true policyS400k10h10 10 10 194161 189319 2 1701819 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_125 : entry true policyS400k10h10 10 10 189319 185636 2 1672181 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_126 : entry true policyS400k10h10 10 10 185636 183058 2 1649175 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_127 : entry true policyS400k10h10 10 10 183058 180671 2 1632821 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_128 : entry true policyS400k10h10 10 10 180671 177890 2 4247621729 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_129 : entry true policyS400k10h10 10 10 177890 174209 2 4247603619 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_130 : entry true policyS400k10h10 10 10 174209 170153 2 4247579225 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_131 : entry true policyS400k10h10 10 10 170153 165389 2 4249551757 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_132 : entry true policyS400k10h10 10 10 165389 156482 2 4249518643 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_133 : entry true policyS400k10h10 10 10 156482 144011 2 4249453987 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_134 : entry true policyS400k10h10 10 10 144011 129386 2 4249356259 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_135 : entry true policyS400k10h10 10 10 129386 115586 2 4249227341 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_136 : entry true policyS400k10h10 10 10 115586 104435 3 4249084251 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_137 : entry true policyS400k10h10 10 10 104435 93521 3 4250942449 187500 250000 = true := by
  decide +kernel

private theorem partS400k10h10_138 : entry true policyS400k10h10 10 10 93521 79368 3 4250754335 187500 250000 = true := by
  decide +kernel

private theorem chainS400k10h10_139 : ChainAt true policyS400k10h10 10 10 79368 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 79368) < 187500)

private theorem chainS400k10h10_137 : ChainAt true policyS400k10h10 10 10 104435 187500 250000 :=
  ChainAt.cons partS400k10h10_137 (ChainAt.cons partS400k10h10_138 (chainS400k10h10_139))

private theorem chainS400k10h10_123 : ChainAt true policyS400k10h10 10 10 202356 187500 250000 :=
  ChainAt.cons partS400k10h10_123 (ChainAt.cons partS400k10h10_124 (ChainAt.cons partS400k10h10_125 (ChainAt.cons partS400k10h10_126 (ChainAt.cons partS400k10h10_127 (ChainAt.cons partS400k10h10_128 (ChainAt.cons partS400k10h10_129 (ChainAt.cons partS400k10h10_130 (ChainAt.cons partS400k10h10_131 (ChainAt.cons partS400k10h10_132 (ChainAt.cons partS400k10h10_133 (ChainAt.cons partS400k10h10_134 (ChainAt.cons partS400k10h10_135 (ChainAt.cons partS400k10h10_136 (chainS400k10h10_137))))))))))))))

private theorem chainS400k10h10_100 : ChainAt true policyS400k10h10 10 10 202356 125000 250000 :=
  ChainAt.split (mid:=187500) (chainS400k10h10_101) (chainS400k10h10_123)

private theorem chainS400k10h10_7 : ChainAt true policyS400k10h10 10 10 221124 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS400k10h10_8 (ChainAt.cons partS400k10h10_9 (ChainAt.cons partS400k10h10_10 (ChainAt.cons partS400k10h10_11 (chainS400k10h10_12))))) (ChainAt.cons partS400k10h10_96 (ChainAt.cons partS400k10h10_97 (ChainAt.cons partS400k10h10_98 (ChainAt.cons partS400k10h10_99 (chainS400k10h10_100)))))

private theorem partS400k10h10_140 : entry true policyS400k10h10 10 10 247570 218251 2 1991985 250000 500000 = true := by
  decide +kernel

private theorem partS400k10h10_141 : entry true policyS400k10h10 10 10 218251 212787 2 1824857 250000 500000 = true := by
  decide +kernel

private theorem partS400k10h10_142 : entry true policyS400k10h10 10 10 212787 211724 2 1791311 250000 500000 = true := by
  decide +kernel

private theorem partS400k10h10_144 : entry true policyS400k10h10 10 10 211724 203249 2 1784683 250000 375000 = true := by
  decide +kernel

private theorem partS400k10h10_145 : entry true policyS400k10h10 10 10 203249 200370 2 1730557 250000 375000 = true := by
  decide +kernel

private theorem partS400k10h10_146 : entry true policyS400k10h10 10 10 200370 198756 2 1711617 250000 375000 = true := by
  decide +kernel

private theorem partS400k10h10_148 : entry true policyS400k10h10 10 10 198756 191242 2 1700869 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_149 : entry true policyS400k10h10 10 10 191242 185827 2 1649499 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_150 : entry true policyS400k10h10 10 10 185827 181964 2 1611001 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_151 : entry true policyS400k10h10 10 10 181964 179310 2 1582695 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_152 : entry true policyS400k10h10 10 10 179310 176147 2 1562811 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_153 : entry true policyS400k10h10 10 10 176147 169559 2 4249542861 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_154 : entry true policyS400k10h10 10 10 169559 160570 2 4249490547 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_155 : entry true policyS400k10h10 10 10 160570 148249 2 4249414303 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_156 : entry true policyS400k10h10 10 10 148249 133728 2 4249297909 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_157 : entry true policyS400k10h10 10 10 133728 120505 2 4249133467 250000 312500 = true := by
  decide +kernel

private theorem partS400k10h10_158 : entry true policyS400k10h10 10 10 120505 103985 3 4248931245 250000 312500 = true := by
  decide +kernel

private theorem chainS400k10h10_159 : ChainAt true policyS400k10h10 10 10 103985 250000 312500 :=
  ChainAt.close (by decide +kernel : min 312500 (Maple.exteriorCost 103985) < 250000)

private theorem chainS400k10h10_150 : ChainAt true policyS400k10h10 10 10 185827 250000 312500 :=
  ChainAt.cons partS400k10h10_150 (ChainAt.cons partS400k10h10_151 (ChainAt.cons partS400k10h10_152 (ChainAt.cons partS400k10h10_153 (ChainAt.cons partS400k10h10_154 (ChainAt.cons partS400k10h10_155 (ChainAt.cons partS400k10h10_156 (ChainAt.cons partS400k10h10_157 (ChainAt.cons partS400k10h10_158 (chainS400k10h10_159)))))))))

private theorem partS400k10h10_160 : entry true policyS400k10h10 10 10 198756 189355 2 1664759 312500 375000 = true := by
  decide +kernel

private theorem partS400k10h10_161 : entry true policyS400k10h10 10 10 189355 180785 2 1589327 312500 375000 = true := by
  decide +kernel

private theorem partS400k10h10_162 : entry true policyS400k10h10 10 10 180785 171979 2 1514979 312500 375000 = true := by
  decide +kernel

private theorem partS400k10h10_163 : entry true policyS400k10h10 10 10 171979 160327 2 4249435679 312500 375000 = true := by
  decide +kernel

private theorem partS400k10h10_164 : entry true policyS400k10h10 10 10 160327 144157 2 4249309421 312500 375000 = true := by
  decide +kernel

private theorem partS400k10h10_165 : entry true policyS400k10h10 10 10 144157 123594 2 4249078251 312500 375000 = true := by
  decide +kernel

private theorem chainS400k10h10_166 : ChainAt true policyS400k10h10 10 10 123594 312500 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 123594) < 312500)

private theorem chainS400k10h10_162 : ChainAt true policyS400k10h10 10 10 180785 312500 375000 :=
  ChainAt.cons partS400k10h10_162 (ChainAt.cons partS400k10h10_163 (ChainAt.cons partS400k10h10_164 (ChainAt.cons partS400k10h10_165 (chainS400k10h10_166))))

private theorem chainS400k10h10_147 : ChainAt true policyS400k10h10 10 10 198756 250000 375000 :=
  ChainAt.split (mid:=312500) (ChainAt.cons partS400k10h10_148 (ChainAt.cons partS400k10h10_149 (chainS400k10h10_150))) (ChainAt.cons partS400k10h10_160 (ChainAt.cons partS400k10h10_161 (chainS400k10h10_162)))

private theorem partS400k10h10_167 : entry true policyS400k10h10 10 10 211724 197613 2 1729725 375000 500000 = true := by
  decide +kernel

private theorem partS400k10h10_168 : entry true policyS400k10h10 10 10 197613 189252 2 1606065 375000 500000 = true := by
  decide +kernel

private theorem partS400k10h10_169 : entry true policyS400k10h10 10 10 189252 180363 2 1523463 375000 500000 = true := by
  decide +kernel

private theorem partS400k10h10_170 : entry true policyS400k10h10 10 10 180363 169472 2 1424561 375000 500000 = true := by
  decide +kernel

private theorem partS400k10h10_171 : entry true policyS400k10h10 10 10 169472 152990 2 1278501 375000 500000 = true := by
  decide +kernel

private theorem partS400k10h10_172 : entry true policyS400k10h10 10 10 152990 123800 3 856687 375000 500000 = true := by
  decide +kernel

private theorem chainS400k10h10_173 : ChainAt true policyS400k10h10 10 10 123800 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 123800) < 375000)

private theorem chainS400k10h10_143 : ChainAt true policyS400k10h10 10 10 211724 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS400k10h10_144 (ChainAt.cons partS400k10h10_145 (ChainAt.cons partS400k10h10_146 (chainS400k10h10_147)))) (ChainAt.cons partS400k10h10_167 (ChainAt.cons partS400k10h10_168 (ChainAt.cons partS400k10h10_169 (ChainAt.cons partS400k10h10_170 (ChainAt.cons partS400k10h10_171 (ChainAt.cons partS400k10h10_172 (chainS400k10h10_173)))))))

private theorem chainS400k10h10_2 : ChainAt true policyS400k10h10 10 10 247570 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS400k10h10_3 (ChainAt.cons partS400k10h10_4 (ChainAt.cons partS400k10h10_5 (ChainAt.cons partS400k10h10_6 (chainS400k10h10_7))))) (ChainAt.cons partS400k10h10_140 (ChainAt.cons partS400k10h10_141 (ChainAt.cons partS400k10h10_142 (chainS400k10h10_143))))

private theorem partS400k10h10_174 : entry true policyS400k10h10 10 10 254000 224133 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS400k10h10_175 : entry true policyS400k10h10 10 10 224133 198284 2 1770591 500000 1000000 = true := by
  decide +kernel

private theorem partS400k10h10_176 : entry true policyS400k10h10 10 10 198284 173011 2 1420387 500000 1000000 = true := by
  decide +kernel

private theorem chainS400k10h10_177 : ChainAt true policyS400k10h10 10 10 173011 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 173011) < 500000)

private theorem chainS400k10h10_0 : ChainAt true policyS400k10h10 10 10 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS400k10h10_1 (chainS400k10h10_2)) (ChainAt.cons partS400k10h10_174 (ChainAt.cons partS400k10h10_175 (ChainAt.cons partS400k10h10_176 (chainS400k10h10_177))))

private theorem coverS400k10h10 : Covers true policyS400k10h10 10 10 :=
  chainS400k10h10_0

theorem rangeS400k10h10 : Section true 400 449 10 10 :=
  section_of (N:=400) (M:=449) (k:=10) (H:=10) (p:=11703) (u:=94618) (P:=20679) coverS400k10h10 tollS400k10h10 gainS400k10h10
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
