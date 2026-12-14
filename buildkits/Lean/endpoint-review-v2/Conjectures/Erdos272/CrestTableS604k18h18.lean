module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 604 to 631, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS604k18h18 : Mid.Policy := ⟨604, 631, 8, 5, 10774, 101895, false⟩

private theorem gainS604k18h18 : WorstPoint.Gram.checkGain true 18 45321 604 28 = true := by
  decide +kernel

private theorem tollS604k18h18 : WorstPoint.crestToll policyS604k18h18 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS604k18h18_0 : entry true policyS604k18h18 18 18 254000 164997 4 999 0 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_1 : entry true policyS604k18h18 18 18 164997 147775 4 1628305 0 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_2 : entry true policyS604k18h18 18 18 147775 139553 4 1541173 0 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_3 : entry true policyS604k18h18 18 18 139553 135437 5 1497783 0 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_4 : entry true policyS604k18h18 18 18 135437 133032 5 1475583 0 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_5 : entry true policyS604k18h18 18 18 133032 131762 5 1462455 0 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_6 : entry true policyS604k18h18 18 18 131762 130937 5 1455473 0 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_7 : entry true policyS604k18h18 18 18 130937 130487 5 1450921 0 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_8 : entry true policyS604k18h18 18 18 130487 130137 5 1448431 0 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_10 : entry true policyS604k18h18 18 18 130137 120705 5 1446493 0 153788 = true := by
  decide +kernel

private theorem partS604k18h18_11 : entry true policyS604k18h18 18 18 120705 111760 5 1393217 0 153788 = true := by
  decide +kernel

private theorem partS604k18h18_12 : entry true policyS604k18h18 18 18 111760 105480 5 1340733 0 153788 = true := by
  decide +kernel

private theorem partS604k18h18_13 : entry true policyS604k18h18 18 18 105480 101912 5 1302619 0 153788 = true := by
  decide +kernel

private theorem partS604k18h18_14 : entry true policyS604k18h18 18 18 101912 100023 5 1280459 0 153788 = true := by
  decide +kernel

private theorem partS604k18h18_15 : entry true policyS604k18h18 18 18 100023 98656 5 1268569 0 153788 = true := by
  decide +kernel

private theorem partS604k18h18_16 : entry true policyS604k18h18 18 18 98656 97969 5 1259895 0 153788 = true := by
  decide +kernel

private theorem partS604k18h18_17 : entry true policyS604k18h18 18 18 97969 97564 5 1255513 0 153788 = true := by
  decide +kernel

private theorem partS604k18h18_18 : entry true policyS604k18h18 18 18 97564 97334 5 1252921 0 153788 = true := by
  decide +kernel

private theorem partS604k18h18_20 : entry true policyS604k18h18 18 18 97334 92963 5 1251447 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_21 : entry true policyS604k18h18 18 18 92963 90618 5 1223105 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_22 : entry true policyS604k18h18 18 18 90618 88606 5 644397852020 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_23 : entry true policyS604k18h18 18 18 88606 86150 5 652371846552 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_24 : entry true policyS604k18h18 18 18 86150 83280 5 662149839712 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_25 : entry true policyS604k18h18 18 18 83280 79685 5 673637831478 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_26 : entry true policyS604k18h18 18 18 79685 75404 5 688119820770 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_27 : entry true policyS604k18h18 18 18 75404 70114 5 705505807406 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_28 : entry true policyS604k18h18 18 18 70114 63782 5 727205789876 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_29 : entry true policyS604k18h18 18 18 63782 55501 4 1013714 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_30 : entry true policyS604k18h18 18 18 55501 43224 4 945858 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_31 : entry true policyS604k18h18 18 18 43224 24602 4 835126 0 76894 = true := by
  decide +kernel

private theorem partS604k18h18_32 : entry true policyS604k18h18 18 18 24602 0 3 630912 0 76894 = true := by
  decide +kernel

private theorem chainS604k18h18_27 : ChainAt true policyS604k18h18 18 18 75404 0 76894 :=
  ChainAt.cons partS604k18h18_27 (ChainAt.cons partS604k18h18_28 (ChainAt.cons partS604k18h18_29 (ChainAt.cons partS604k18h18_30 (ChainAt.cons partS604k18h18_31 (ChainAt.endAt partS604k18h18_32)))))

private theorem partS604k18h18_33 : entry true policyS604k18h18 18 18 97334 94075 5 1140073 76894 153788 = true := by
  decide +kernel

private theorem partS604k18h18_34 : entry true policyS604k18h18 18 18 94075 92158 5 1113175 76894 153788 = true := by
  decide +kernel

private theorem partS604k18h18_35 : entry true policyS604k18h18 18 18 92158 90771 5 1096995 76894 153788 = true := by
  decide +kernel

private theorem partS604k18h18_36 : entry true policyS604k18h18 18 18 90771 89926 5 1085111 76894 153788 = true := by
  decide +kernel

private theorem partS604k18h18_37 : entry true policyS604k18h18 18 18 89926 89450 5 1077797 76894 153788 = true := by
  decide +kernel

private theorem partS604k18h18_38 : entry true policyS604k18h18 18 18 89450 89096 5 1073651 76894 153788 = true := by
  decide +kernel

private theorem partS604k18h18_40 : entry true policyS604k18h18 18 18 89096 86587 5 365469436022 76894 115341 = true := by
  decide +kernel

private theorem partS604k18h18_41 : entry true policyS604k18h18 18 18 86587 83505 5 375067423370 76894 115341 = true := by
  decide +kernel

private theorem partS604k18h18_42 : entry true policyS604k18h18 18 18 83505 79579 5 386917407104 76894 115341 = true := by
  decide +kernel

private theorem partS604k18h18_43 : entry true policyS604k18h18 18 18 79579 74710 5 402111385098 76894 115341 = true := by
  decide +kernel

private theorem partS604k18h18_44 : entry true policyS604k18h18 18 18 74710 68517 5 421113355494 76894 115341 = true := by
  decide +kernel

private theorem partS604k18h18_45 : entry true policyS604k18h18 18 18 68517 60641 5 445539313310 76894 115341 = true := by
  decide +kernel

private theorem partS604k18h18_46 : entry true policyS604k18h18 18 18 60641 49738 5 772730 76894 115341 = true := by
  decide +kernel

private theorem partS604k18h18_47 : entry true policyS604k18h18 18 18 49738 31461 5 609302 76894 115341 = true := by
  decide +kernel

private theorem chainS604k18h18_48 : ChainAt true policyS604k18h18 18 18 31461 76894 115341 :=
  ChainAt.close (by decide +kernel : min 115341 (Maple.exteriorCost 31461) < 76894)

private theorem chainS604k18h18_40 : ChainAt true policyS604k18h18 18 18 89096 76894 115341 :=
  ChainAt.cons partS604k18h18_40 (ChainAt.cons partS604k18h18_41 (ChainAt.cons partS604k18h18_42 (ChainAt.cons partS604k18h18_43 (ChainAt.cons partS604k18h18_44 (ChainAt.cons partS604k18h18_45 (ChainAt.cons partS604k18h18_46 (ChainAt.cons partS604k18h18_47 (chainS604k18h18_48))))))))

private theorem partS604k18h18_49 : entry true policyS604k18h18 18 18 89096 86110 5 979863 115341 153788 = true := by
  decide +kernel

private theorem partS604k18h18_50 : entry true policyS604k18h18 18 18 86110 84140 5 947107 115341 153788 = true := by
  decide +kernel

private theorem partS604k18h18_51 : entry true policyS604k18h18 18 18 84140 82623 5 924647 115341 153788 = true := by
  decide +kernel

private theorem partS604k18h18_52 : entry true policyS604k18h18 18 18 82623 80915 5 250841157680 115341 153788 = true := by
  decide +kernel

private theorem partS604k18h18_53 : entry true policyS604k18h18 18 18 80915 78770 5 257331143540 115341 153788 = true := by
  decide +kernel

private theorem partS604k18h18_54 : entry true policyS604k18h18 18 18 78770 75896 5 265513124850 115341 153788 = true := by
  decide +kernel

private theorem partS604k18h18_55 : entry true policyS604k18h18 18 18 75896 72001 5 821408 115341 153788 = true := by
  decide +kernel

private theorem partS604k18h18_56 : entry true policyS604k18h18 18 18 72001 65986 5 765702 115341 153788 = true := by
  decide +kernel

private theorem partS604k18h18_57 : entry true policyS604k18h18 18 18 65986 55306 5 665774 115341 153788 = true := by
  decide +kernel

private theorem partS604k18h18_58 : entry true policyS604k18h18 18 18 55306 30824 5 357178715396 115341 153788 = true := by
  decide +kernel

private theorem chainS604k18h18_59 : ChainAt true policyS604k18h18 18 18 30824 115341 153788 :=
  ChainAt.close (by decide +kernel : min 153788 (Maple.exteriorCost 30824) < 115341)

private theorem chainS604k18h18_49 : ChainAt true policyS604k18h18 18 18 89096 115341 153788 :=
  ChainAt.cons partS604k18h18_49 (ChainAt.cons partS604k18h18_50 (ChainAt.cons partS604k18h18_51 (ChainAt.cons partS604k18h18_52 (ChainAt.cons partS604k18h18_53 (ChainAt.cons partS604k18h18_54 (ChainAt.cons partS604k18h18_55 (ChainAt.cons partS604k18h18_56 (ChainAt.cons partS604k18h18_57 (ChainAt.cons partS604k18h18_58 (chainS604k18h18_59))))))))))

private theorem chainS604k18h18_39 : ChainAt true policyS604k18h18 18 18 89096 76894 153788 :=
  ChainAt.split (mid:=115341) (chainS604k18h18_40) (chainS604k18h18_49)

private theorem chainS604k18h18_19 : ChainAt true policyS604k18h18 18 18 97334 0 153788 :=
  ChainAt.split (mid:=76894) (ChainAt.cons partS604k18h18_20 (ChainAt.cons partS604k18h18_21 (ChainAt.cons partS604k18h18_22 (ChainAt.cons partS604k18h18_23 (ChainAt.cons partS604k18h18_24 (ChainAt.cons partS604k18h18_25 (ChainAt.cons partS604k18h18_26 (chainS604k18h18_27)))))))) (ChainAt.cons partS604k18h18_33 (ChainAt.cons partS604k18h18_34 (ChainAt.cons partS604k18h18_35 (ChainAt.cons partS604k18h18_36 (ChainAt.cons partS604k18h18_37 (ChainAt.cons partS604k18h18_38 (chainS604k18h18_39)))))))

private theorem chainS604k18h18_13 : ChainAt true policyS604k18h18 18 18 105480 0 153788 :=
  ChainAt.cons partS604k18h18_13 (ChainAt.cons partS604k18h18_14 (ChainAt.cons partS604k18h18_15 (ChainAt.cons partS604k18h18_16 (ChainAt.cons partS604k18h18_17 (ChainAt.cons partS604k18h18_18 (chainS604k18h18_19))))))

private theorem partS604k18h18_60 : entry true policyS604k18h18 18 18 130137 118937 5 1283965 153788 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_61 : entry true policyS604k18h18 18 18 118937 110288 5 1187039 153788 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_62 : entry true policyS604k18h18 18 18 110288 103147 5 1104125 153788 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_63 : entry true policyS604k18h18 18 18 103147 97090 5 1028479 153788 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_64 : entry true policyS604k18h18 18 18 97090 91557 5 957415 153788 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_65 : entry true policyS604k18h18 18 18 91557 86270 5 884857 153788 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_66 : entry true policyS604k18h18 18 18 86270 81051 5 805677 153788 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_67 : entry true policyS604k18h18 18 18 81051 75142 5 712479 153788 1000000 = true := by
  decide +kernel

private theorem partS604k18h18_68 : entry true policyS604k18h18 18 18 75142 62510 5 141640710740 153788 1000000 = true := by
  decide +kernel

private theorem chainS604k18h18_69 : ChainAt true policyS604k18h18 18 18 62510 153788 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 62510) < 153788)

private theorem chainS604k18h18_63 : ChainAt true policyS604k18h18 18 18 103147 153788 1000000 :=
  ChainAt.cons partS604k18h18_63 (ChainAt.cons partS604k18h18_64 (ChainAt.cons partS604k18h18_65 (ChainAt.cons partS604k18h18_66 (ChainAt.cons partS604k18h18_67 (ChainAt.cons partS604k18h18_68 (chainS604k18h18_69))))))

private theorem chainS604k18h18_9 : ChainAt true policyS604k18h18 18 18 130137 0 1000000 :=
  ChainAt.split (mid:=153788) (ChainAt.cons partS604k18h18_10 (ChainAt.cons partS604k18h18_11 (ChainAt.cons partS604k18h18_12 (chainS604k18h18_13)))) (ChainAt.cons partS604k18h18_60 (ChainAt.cons partS604k18h18_61 (ChainAt.cons partS604k18h18_62 (chainS604k18h18_63))))

private theorem coverS604k18h18 : Covers true policyS604k18h18 18 18 :=
  ChainAt.cons partS604k18h18_0 (ChainAt.cons partS604k18h18_1 (ChainAt.cons partS604k18h18_2 (ChainAt.cons partS604k18h18_3 (ChainAt.cons partS604k18h18_4 (ChainAt.cons partS604k18h18_5 (ChainAt.cons partS604k18h18_6 (ChainAt.cons partS604k18h18_7 (ChainAt.cons partS604k18h18_8 (chainS604k18h18_9)))))))))

theorem rangeS604k18h18 : Section true 604 631 18 18 :=
  section_of (p:=10774) (u:=101895) (P:=45321) coverS604k18h18 tollS604k18h18 gainS604k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
