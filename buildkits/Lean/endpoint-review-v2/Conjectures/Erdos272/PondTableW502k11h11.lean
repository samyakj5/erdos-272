module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 502 to 502, witness sizes 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW502k11h11 : Mid.Policy := ⟨502, 502, 37, 11, 8501, 94237, false⟩

private theorem gainW502k11h11 : WorstPoint.Gram.checkGain false 11 21740 502 1 = true := by
  decide +kernel

private theorem tollW502k11h11 : WorstPoint.crestToll policyW502k11h11 11 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW502k11h11_0 : entry false policyW502k11h11 11 11 254000 236509 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_1 : entry false policyW502k11h11 11 11 236509 218337 2 1950289 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_2 : entry false policyW502k11h11 11 11 218337 204236 2 1874063 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_3 : entry false policyW502k11h11 11 11 204236 193964 2 1812701 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_4 : entry false policyW502k11h11 11 11 193964 186799 2 1766655 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_5 : entry false policyW502k11h11 11 11 186799 182034 2 1733811 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_6 : entry false policyW502k11h11 11 11 182034 174198 2 1711619 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_7 : entry false policyW502k11h11 11 11 174198 168153 2 1674483 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_8 : entry false policyW502k11h11 11 11 168153 163058 2 1645261 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_9 : entry false policyW502k11h11 11 11 163058 159401 2 1620219 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_10 : entry false policyW502k11h11 11 11 159401 156613 2 1602005 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_11 : entry false policyW502k11h11 11 11 156613 154005 2 1587977 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_12 : entry false policyW502k11h11 11 11 154005 151701 2 1574741 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_13 : entry false policyW502k11h11 11 11 151701 149616 2 1562955 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_14 : entry false policyW502k11h11 11 11 149616 147451 2 1552211 0 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_16 : entry false policyW502k11h11 11 11 147451 133968 2 1540975 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_17 : entry false policyW502k11h11 11 11 133968 125194 2 1469067 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_18 : entry false policyW502k11h11 11 11 125194 119834 2 1420313 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_19 : entry false policyW502k11h11 11 11 119834 107482 2 1389683 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_20 : entry false policyW502k11h11 11 11 107482 97967 2 1316379 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_21 : entry false policyW502k11h11 11 11 97967 91878 3 1256989 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_22 : entry false policyW502k11h11 11 11 91878 86673 3 1217457 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_23 : entry false policyW502k11h11 11 11 86673 81682 3 1182613 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_24 : entry false policyW502k11h11 11 11 81682 77821 3 1148205 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_25 : entry false policyW502k11h11 11 11 77821 73457 3 1120859 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_26 : entry false policyW502k11h11 11 11 73457 68750 3 1089121 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_27 : entry false policyW502k11h11 11 11 68750 63643 3 1053811 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_28 : entry false policyW502k11h11 11 11 63643 58291 3 1014105 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_29 : entry false policyW502k11h11 11 11 58291 53222 3 970743 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_30 : entry false policyW502k11h11 11 11 53222 48762 3 927797 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_31 : entry false policyW502k11h11 11 11 48762 44880 3 888287 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_32 : entry false policyW502k11h11 11 11 44880 41394 3 852399 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_33 : entry false policyW502k11h11 11 11 41394 38401 3 818823 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_34 : entry false policyW502k11h11 11 11 38401 36075 3 788849 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_35 : entry false policyW502k11h11 11 11 36075 33968 3 764739 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_36 : entry false policyW502k11h11 11 11 33968 32324 3 742219 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_37 : entry false policyW502k11h11 11 11 32324 30637 3 724157 0 179768 = true := by
  decide +kernel

private theorem partW502k11h11_39 : entry false policyW502k11h11 11 11 30637 26056 3 705139 0 31638 = true := by
  decide +kernel

private theorem partW502k11h11_40 : entry false policyW502k11h11 11 11 26056 23292 3 650677 0 31638 = true := by
  decide +kernel

private theorem partW502k11h11_41 : entry false policyW502k11h11 11 11 23292 21590 3 615471 0 31638 = true := by
  decide +kernel

private theorem partW502k11h11_43 : entry false policyW502k11h11 11 11 21590 19237 3 592743 0 15819 = true := by
  decide +kernel

private theorem partW502k11h11_45 : entry false policyW502k11h11 11 11 19237 17231 3 559793 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_46 : entry false policyW502k11h11 11 11 17231 15983 3 530069 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_47 : entry false policyW502k11h11 11 11 15983 15225 3 510697 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_48 : entry false policyW502k11h11 11 11 15225 14822 3 498561 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_49 : entry false policyW502k11h11 11 11 14822 14571 3 491985 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_50 : entry false policyW502k11h11 11 11 14571 14443 3 487843 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_51 : entry false policyW502k11h11 11 11 14443 14389 3 485719 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_52 : entry false policyW502k11h11 11 11 14389 14365 3 484819 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_53 : entry false policyW502k11h11 11 11 14365 14356 3 484419 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_54 : entry false policyW502k11h11 11 11 14356 14352 3 484269 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_55 : entry false policyW502k11h11 11 11 14352 14351 3 484201 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_56 : entry false policyW502k11h11 11 11 14351 14350 3 484185 0 7909 = true := by
  decide +kernel

private theorem partW502k11h11_58 : entry false policyW502k11h11 11 11 14350 14043 3 484167 0 3954 = true := by
  decide +kernel

private theorem partW502k11h11_59 : entry false policyW502k11h11 11 11 14043 13675 4 479015 0 3954 = true := by
  decide +kernel

private theorem partW502k11h11_60 : entry false policyW502k11h11 11 11 13675 13131 4 472763 0 3954 = true := by
  decide +kernel

private theorem partW502k11h11_61 : entry false policyW502k11h11 11 11 13131 12430 4 463365 0 3954 = true := by
  decide +kernel

private theorem partW502k11h11_62 : entry false policyW502k11h11 11 11 12430 11529 4 450961 0 3954 = true := by
  decide +kernel

private theorem partW502k11h11_63 : entry false policyW502k11h11 11 11 11529 10343 4 434495 0 3954 = true := by
  decide +kernel

private theorem partW502k11h11_64 : entry false policyW502k11h11 11 11 10343 6646 3 1133269545072 0 3954 = true := by
  decide +kernel

private theorem partW502k11h11_65 : entry false policyW502k11h11 11 11 6646 0 2 1198287529380 0 3954 = true := by
  decide +kernel

private theorem partW502k11h11_66 : entry false policyW502k11h11 11 11 14350 13478 4 457917 3954 7909 = true := by
  decide +kernel

private theorem partW502k11h11_67 : entry false policyW502k11h11 11 11 13478 12218 4 441953 3954 7909 = true := by
  decide +kernel

private theorem partW502k11h11_68 : entry false policyW502k11h11 11 11 12218 10591 4 417779 3954 7909 = true := by
  decide +kernel

private theorem partW502k11h11_69 : entry false policyW502k11h11 11 11 10591 4507 3 1115729499968 3954 7909 = true := by
  decide +kernel

private theorem partW502k11h11_70 : entry false policyW502k11h11 11 11 4507 0 2 214260 3954 7909 = true := by
  decide +kernel

private theorem chainW502k11h11_57 : ChainAt false policyW502k11h11 11 11 14350 0 7909 :=
  ChainAt.split (mid:=3954) (ChainAt.cons partW502k11h11_58 (ChainAt.cons partW502k11h11_59 (ChainAt.cons partW502k11h11_60 (ChainAt.cons partW502k11h11_61 (ChainAt.cons partW502k11h11_62 (ChainAt.cons partW502k11h11_63 (ChainAt.cons partW502k11h11_64 (ChainAt.endAt partW502k11h11_65)))))))) (ChainAt.cons partW502k11h11_66 (ChainAt.cons partW502k11h11_67 (ChainAt.cons partW502k11h11_68 (ChainAt.cons partW502k11h11_69 (ChainAt.endAt partW502k11h11_70)))))

private theorem chainW502k11h11_55 : ChainAt false policyW502k11h11 11 11 14352 0 7909 :=
  ChainAt.cons partW502k11h11_55 (ChainAt.cons partW502k11h11_56 (chainW502k11h11_57))

private theorem partW502k11h11_71 : entry false policyW502k11h11 11 11 19237 17009 3 515563 7909 15819 = true := by
  decide +kernel

private theorem partW502k11h11_72 : entry false policyW502k11h11 11 11 17009 15628 3 478119 7909 15819 = true := by
  decide +kernel

private theorem partW502k11h11_73 : entry false policyW502k11h11 11 11 15628 14819 3 453285 7909 15819 = true := by
  decide +kernel

private theorem partW502k11h11_74 : entry false policyW502k11h11 11 11 14819 14014 4 438051 7909 15819 = true := by
  decide +kernel

private theorem partW502k11h11_75 : entry false policyW502k11h11 11 11 14014 12887 4 422319 7909 15819 = true := by
  decide +kernel

private theorem partW502k11h11_76 : entry false policyW502k11h11 11 11 12887 11187 4 399199 7909 15819 = true := by
  decide +kernel

private theorem partW502k11h11_77 : entry false policyW502k11h11 11 11 11187 5013 3 1096441457802 7909 15819 = true := by
  decide +kernel

private theorem partW502k11h11_78 : entry false policyW502k11h11 11 11 5013 0 2 151916 7909 15819 = true := by
  decide +kernel

private theorem chainW502k11h11_44 : ChainAt false policyW502k11h11 11 11 19237 0 15819 :=
  ChainAt.split (mid:=7909) (ChainAt.cons partW502k11h11_45 (ChainAt.cons partW502k11h11_46 (ChainAt.cons partW502k11h11_47 (ChainAt.cons partW502k11h11_48 (ChainAt.cons partW502k11h11_49 (ChainAt.cons partW502k11h11_50 (ChainAt.cons partW502k11h11_51 (ChainAt.cons partW502k11h11_52 (ChainAt.cons partW502k11h11_53 (ChainAt.cons partW502k11h11_54 (chainW502k11h11_55))))))))))) (ChainAt.cons partW502k11h11_71 (ChainAt.cons partW502k11h11_72 (ChainAt.cons partW502k11h11_73 (ChainAt.cons partW502k11h11_74 (ChainAt.cons partW502k11h11_75 (ChainAt.cons partW502k11h11_76 (ChainAt.cons partW502k11h11_77 (ChainAt.endAt partW502k11h11_78))))))))

private theorem partW502k11h11_79 : entry false policyW502k11h11 11 11 21590 18159 3 505563 15819 31638 = true := by
  decide +kernel

private theorem partW502k11h11_80 : entry false policyW502k11h11 11 11 18159 15969 3 442833 15819 31638 = true := by
  decide +kernel

private theorem partW502k11h11_81 : entry false policyW502k11h11 11 11 15969 13452 4 397129 15819 31638 = true := by
  decide +kernel

private theorem partW502k11h11_82 : entry false policyW502k11h11 11 11 13452 8411 4 336107 15819 31638 = true := by
  decide +kernel

private theorem partW502k11h11_83 : entry false policyW502k11h11 11 11 8411 0 2 1123109254746 15819 31638 = true := by
  decide +kernel

private theorem chainW502k11h11_42 : ChainAt false policyW502k11h11 11 11 21590 0 31638 :=
  ChainAt.split (mid:=15819) (ChainAt.cons partW502k11h11_43 (chainW502k11h11_44)) (ChainAt.cons partW502k11h11_79 (ChainAt.cons partW502k11h11_80 (ChainAt.cons partW502k11h11_81 (ChainAt.cons partW502k11h11_82 (ChainAt.endAt partW502k11h11_83)))))

private theorem chainW502k11h11_41 : ChainAt false policyW502k11h11 11 11 23292 0 31638 :=
  ChainAt.cons partW502k11h11_41 (chainW502k11h11_42)

private theorem partW502k11h11_84 : entry false policyW502k11h11 11 11 30637 24065 3 559289 31638 179768 = true := by
  decide +kernel

private theorem partW502k11h11_85 : entry false policyW502k11h11 11 11 24065 17850 3 436979 31638 179768 = true := by
  decide +kernel

private theorem partW502k11h11_86 : entry false policyW502k11h11 11 11 17850 6563 4 259327 31638 179768 = true := by
  decide +kernel

private theorem chainW502k11h11_87 : ChainAt false policyW502k11h11 11 11 6563 31638 179768 :=
  ChainAt.close (by decide +kernel : min 179768 (Maple.exteriorCost 6563) < 31638)

private theorem chainW502k11h11_86 : ChainAt false policyW502k11h11 11 11 17850 31638 179768 :=
  ChainAt.cons partW502k11h11_86 (chainW502k11h11_87)

private theorem chainW502k11h11_38 : ChainAt false policyW502k11h11 11 11 30637 0 179768 :=
  ChainAt.split (mid:=31638) (ChainAt.cons partW502k11h11_39 (ChainAt.cons partW502k11h11_40 (chainW502k11h11_41))) (ChainAt.cons partW502k11h11_84 (ChainAt.cons partW502k11h11_85 (chainW502k11h11_86)))

private theorem chainW502k11h11_27 : ChainAt false policyW502k11h11 11 11 68750 0 179768 :=
  ChainAt.cons partW502k11h11_27 (ChainAt.cons partW502k11h11_28 (ChainAt.cons partW502k11h11_29 (ChainAt.cons partW502k11h11_30 (ChainAt.cons partW502k11h11_31 (ChainAt.cons partW502k11h11_32 (ChainAt.cons partW502k11h11_33 (ChainAt.cons partW502k11h11_34 (ChainAt.cons partW502k11h11_35 (ChainAt.cons partW502k11h11_36 (ChainAt.cons partW502k11h11_37 (chainW502k11h11_38)))))))))))

private theorem partW502k11h11_88 : entry false policyW502k11h11 11 11 147451 121769 2 1389399 179768 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_89 : entry false policyW502k11h11 11 11 121769 98925 3 1164179 179768 1000000 = true := by
  decide +kernel

private theorem partW502k11h11_90 : entry false policyW502k11h11 11 11 98925 69040 3 887913 179768 1000000 = true := by
  decide +kernel

private theorem chainW502k11h11_91 : ChainAt false policyW502k11h11 11 11 69040 179768 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 69040) < 179768)

private theorem chainW502k11h11_15 : ChainAt false policyW502k11h11 11 11 147451 0 1000000 :=
  ChainAt.split (mid:=179768) (ChainAt.cons partW502k11h11_16 (ChainAt.cons partW502k11h11_17 (ChainAt.cons partW502k11h11_18 (ChainAt.cons partW502k11h11_19 (ChainAt.cons partW502k11h11_20 (ChainAt.cons partW502k11h11_21 (ChainAt.cons partW502k11h11_22 (ChainAt.cons partW502k11h11_23 (ChainAt.cons partW502k11h11_24 (ChainAt.cons partW502k11h11_25 (ChainAt.cons partW502k11h11_26 (chainW502k11h11_27)))))))))))) (ChainAt.cons partW502k11h11_88 (ChainAt.cons partW502k11h11_89 (ChainAt.cons partW502k11h11_90 (chainW502k11h11_91))))

private theorem chainW502k11h11_13 : ChainAt false policyW502k11h11 11 11 151701 0 1000000 :=
  ChainAt.cons partW502k11h11_13 (ChainAt.cons partW502k11h11_14 (chainW502k11h11_15))

private theorem coverW502k11h11 : Covers false policyW502k11h11 11 11 :=
  ChainAt.cons partW502k11h11_0 (ChainAt.cons partW502k11h11_1 (ChainAt.cons partW502k11h11_2 (ChainAt.cons partW502k11h11_3 (ChainAt.cons partW502k11h11_4 (ChainAt.cons partW502k11h11_5 (ChainAt.cons partW502k11h11_6 (ChainAt.cons partW502k11h11_7 (ChainAt.cons partW502k11h11_8 (ChainAt.cons partW502k11h11_9 (ChainAt.cons partW502k11h11_10 (ChainAt.cons partW502k11h11_11 (ChainAt.cons partW502k11h11_12 (chainW502k11h11_13)))))))))))))

theorem rangeW502k11h11 : Section false 502 502 11 11 :=
  section_of (N:=502) (M:=502) (k:=11) (H:=11) (p:=8501) (u:=94237) (P:=21740) coverW502k11h11 tollW502k11h11 gainW502k11h11
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
