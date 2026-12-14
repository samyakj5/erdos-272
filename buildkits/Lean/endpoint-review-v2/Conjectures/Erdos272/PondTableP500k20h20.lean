module

public import Conjectures.Erdos272.PondForceChain

/-! Refined column bounds for boards 500 to 537, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyP500k20h20 : Mid.Policy := ⟨500, 537, 37, 20, 13431, 101348, false⟩

private theorem gainP500k20h20 : WorstPoint.Gram.checkGain false 20 38169 500 38 = true := by
  decide +kernel

private theorem tollP500k20h20 : WorstPoint.crestToll policyP500k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP500k20h20_1 : entry false policyP500k20h20 20 20 254000 248379 5 1999 0 500000 = true := by
  decide +kernel

private theorem partP500k20h20_3 : entry false policyP500k20h20 20 20 248379 234995 5 1998507 0 250000 = true := by
  decide +kernel

private theorem partP500k20h20_4 : entry false policyP500k20h20 20 20 234995 230378 5 1944053 0 250000 = true := by
  decide +kernel

private theorem partP500k20h20_5 : entry false policyP500k20h20 20 20 230378 228412 5 1924911 0 250000 = true := by
  decide +kernel

private theorem partP500k20h20_6 : entry false policyP500k20h20 20 20 228412 223874 5 1916701 0 250000 = true := by
  decide +kernel

private theorem partP500k20h20_7 : entry false policyP500k20h20 20 20 223874 221885 5 1897615 0 250000 = true := by
  decide +kernel

private theorem partP500k20h20_9 : entry false policyP500k20h20 20 20 221885 213412 5 1889189 0 125000 = true := by
  decide +kernel

private theorem partP500k20h20_10 : entry false policyP500k20h20 20 20 213412 208821 5 1852863 0 125000 = true := by
  decide +kernel

private theorem partP500k20h20_11 : entry false policyP500k20h20 20 20 208821 206624 5 1832879 0 125000 = true := by
  decide +kernel

private theorem partP500k20h20_13 : entry false policyP500k20h20 20 20 206624 197753 5 1823239 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_14 : entry false policyP500k20h20 20 20 197753 192332 5 1783779 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_15 : entry false policyP500k20h20 20 20 192332 186381 5 231597990824 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_16 : entry false policyP500k20h20 20 20 186381 179142 5 251227983102 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_17 : entry false policyP500k20h20 20 20 179142 169406 5 275323973330 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_18 : entry false policyP500k20h20 20 20 169406 156537 5 308119959478 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_19 : entry false policyP500k20h20 20 20 156537 139249 5 352181939772 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_20 : entry false policyP500k20h20 20 20 139249 117619 5 412729910372 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_21 : entry false policyP500k20h20 20 20 117619 89060 5 490855867680 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_22 : entry false policyP500k20h20 20 20 89060 54685 5 598525797242 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_23 : entry false policyP500k20h20 20 20 54685 17872 5 940394 0 62500 = true := by
  decide +kernel

private theorem partP500k20h20_24 : entry false policyP500k20h20 20 20 17872 0 2 539746 0 62500 = true := by
  decide +kernel

private theorem chainP500k20h20_13 : ChainAt false policyP500k20h20 20 20 206624 0 62500 :=
  ChainAt.cons partP500k20h20_13 (ChainAt.cons partP500k20h20_14 (ChainAt.cons partP500k20h20_15 (ChainAt.cons partP500k20h20_16 (ChainAt.cons partP500k20h20_17 (ChainAt.cons partP500k20h20_18 (ChainAt.cons partP500k20h20_19 (ChainAt.cons partP500k20h20_20 (ChainAt.cons partP500k20h20_21 (ChainAt.cons partP500k20h20_22 (ChainAt.cons partP500k20h20_23 (ChainAt.endAt partP500k20h20_24)))))))))))

private theorem partP500k20h20_25 : entry false policyP500k20h20 20 20 206624 196830 5 1809767 62500 125000 = true := by
  decide +kernel

private theorem partP500k20h20_26 : entry false policyP500k20h20 20 20 196830 190474 5 1762455 62500 125000 = true := by
  decide +kernel

private theorem partP500k20h20_27 : entry false policyP500k20h20 20 20 190474 182996 5 16269747272 62500 125000 = true := by
  decide +kernel

private theorem partP500k20h20_28 : entry false policyP500k20h20 20 20 182996 172960 5 40473733662 62500 125000 = true := by
  decide +kernel

private theorem partP500k20h20_29 : entry false policyP500k20h20 20 20 172960 159909 5 73335714290 62500 125000 = true := by
  decide +kernel

private theorem partP500k20h20_30 : entry false policyP500k20h20 20 20 159909 143004 5 116749686946 62500 125000 = true := by
  decide +kernel

private theorem partP500k20h20_31 : entry false policyP500k20h20 20 20 143004 121985 5 174187647202 62500 125000 = true := by
  decide +kernel

private theorem partP500k20h20_32 : entry false policyP500k20h20 20 20 121985 94505 5 247645589002 62500 125000 = true := by
  decide +kernel

private theorem partP500k20h20_33 : entry false policyP500k20h20 20 20 94505 63505 5 347463491220 62500 125000 = true := by
  decide +kernel

private theorem partP500k20h20_34 : entry false policyP500k20h20 20 20 63505 29487 5 859182 62500 125000 = true := by
  decide +kernel

private theorem chainP500k20h20_35 : ChainAt false policyP500k20h20 20 20 29487 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 29487) < 62500)

private theorem chainP500k20h20_25 : ChainAt false policyP500k20h20 20 20 206624 62500 125000 :=
  ChainAt.cons partP500k20h20_25 (ChainAt.cons partP500k20h20_26 (ChainAt.cons partP500k20h20_27 (ChainAt.cons partP500k20h20_28 (ChainAt.cons partP500k20h20_29 (ChainAt.cons partP500k20h20_30 (ChainAt.cons partP500k20h20_31 (ChainAt.cons partP500k20h20_32 (ChainAt.cons partP500k20h20_33 (ChainAt.cons partP500k20h20_34 (chainP500k20h20_35))))))))))

private theorem chainP500k20h20_12 : ChainAt false policyP500k20h20 20 20 206624 0 125000 :=
  ChainAt.split (mid:=62500) (chainP500k20h20_13) (chainP500k20h20_25)

private theorem partP500k20h20_36 : entry false policyP500k20h20 20 20 221885 209211 5 1871375 125000 250000 = true := by
  decide +kernel

private theorem partP500k20h20_37 : entry false policyP500k20h20 20 20 209211 203513 5 1807379 125000 250000 = true := by
  decide +kernel

private theorem partP500k20h20_38 : entry false policyP500k20h20 20 20 203513 201236 5 1777733 125000 250000 = true := by
  decide +kernel

private theorem partP500k20h20_40 : entry false policyP500k20h20 20 20 201236 192783 5 1765723 125000 187500 = true := by
  decide +kernel

private theorem partP500k20h20_41 : entry false policyP500k20h20 20 20 192783 183373 5 1720277 125000 187500 = true := by
  decide +kernel

private theorem partP500k20h20_42 : entry false policyP500k20h20 20 20 183373 172746 5 1667966 125000 187500 = true := by
  decide +kernel

private theorem partP500k20h20_43 : entry false policyP500k20h20 20 20 172746 159259 5 1606458 125000 187500 = true := by
  decide +kernel

private theorem partP500k20h20_44 : entry false policyP500k20h20 20 20 159259 142760 5 1524112 125000 187500 = true := by
  decide +kernel

private theorem partP500k20h20_45 : entry false policyP500k20h20 20 20 142760 119784 5 1415458 125000 187500 = true := by
  decide +kernel

private theorem partP500k20h20_46 : entry false policyP500k20h20 20 20 119784 93130 5 33415277882 125000 187500 = true := by
  decide +kernel

private theorem partP500k20h20_47 : entry false policyP500k20h20 20 20 93130 63672 5 998358 125000 187500 = true := by
  decide +kernel

private theorem partP500k20h20_48 : entry false policyP500k20h20 20 20 63672 21296 5 237662777710 125000 187500 = true := by
  decide +kernel

private theorem chainP500k20h20_49 : ChainAt false policyP500k20h20 20 20 21296 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 21296) < 125000)

private theorem chainP500k20h20_40 : ChainAt false policyP500k20h20 20 20 201236 125000 187500 :=
  ChainAt.cons partP500k20h20_40 (ChainAt.cons partP500k20h20_41 (ChainAt.cons partP500k20h20_42 (ChainAt.cons partP500k20h20_43 (ChainAt.cons partP500k20h20_44 (ChainAt.cons partP500k20h20_45 (ChainAt.cons partP500k20h20_46 (ChainAt.cons partP500k20h20_47 (ChainAt.cons partP500k20h20_48 (chainP500k20h20_49)))))))))

private theorem partP500k20h20_50 : entry false policyP500k20h20 20 20 201236 187123 5 1743967 187500 250000 = true := by
  decide +kernel

private theorem partP500k20h20_51 : entry false policyP500k20h20 20 20 187123 176417 5 1658514 187500 250000 = true := by
  decide +kernel

private theorem partP500k20h20_52 : entry false policyP500k20h20 20 20 176417 163091 5 1589670 187500 250000 = true := by
  decide +kernel

private theorem partP500k20h20_53 : entry false policyP500k20h20 20 20 163091 145082 5 1498072 187500 250000 = true := by
  decide +kernel

private theorem partP500k20h20_54 : entry false policyP500k20h20 20 20 145082 122974 5 1360784 187500 250000 = true := by
  decide +kernel

private theorem partP500k20h20_55 : entry false policyP500k20h20 20 20 122974 97198 5 1159878 187500 250000 = true := by
  decide +kernel

private theorem partP500k20h20_56 : entry false policyP500k20h20 20 20 97198 63138 5 822486 187500 250000 = true := by
  decide +kernel

private theorem chainP500k20h20_57 : ChainAt false policyP500k20h20 20 20 63138 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 63138) < 187500)

private theorem chainP500k20h20_50 : ChainAt false policyP500k20h20 20 20 201236 187500 250000 :=
  ChainAt.cons partP500k20h20_50 (ChainAt.cons partP500k20h20_51 (ChainAt.cons partP500k20h20_52 (ChainAt.cons partP500k20h20_53 (ChainAt.cons partP500k20h20_54 (ChainAt.cons partP500k20h20_55 (ChainAt.cons partP500k20h20_56 (chainP500k20h20_57)))))))

private theorem chainP500k20h20_39 : ChainAt false policyP500k20h20 20 20 201236 125000 250000 :=
  ChainAt.split (mid:=187500) (chainP500k20h20_40) (chainP500k20h20_50)

private theorem chainP500k20h20_8 : ChainAt false policyP500k20h20 20 20 221885 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partP500k20h20_9 (ChainAt.cons partP500k20h20_10 (ChainAt.cons partP500k20h20_11 (chainP500k20h20_12)))) (ChainAt.cons partP500k20h20_36 (ChainAt.cons partP500k20h20_37 (ChainAt.cons partP500k20h20_38 (chainP500k20h20_39))))

private theorem partP500k20h20_58 : entry false policyP500k20h20 20 20 248379 224374 5 1996331 250000 500000 = true := by
  decide +kernel

private theorem partP500k20h20_59 : entry false policyP500k20h20 20 20 224374 213423 5 1861463 250000 500000 = true := by
  decide +kernel

private theorem partP500k20h20_60 : entry false policyP500k20h20 20 20 213423 210158 5 1795261 250000 500000 = true := by
  decide +kernel

private theorem partP500k20h20_62 : entry false policyP500k20h20 20 20 210158 201483 5 1774855 250000 375000 = true := by
  decide +kernel

private theorem partP500k20h20_63 : entry false policyP500k20h20 20 20 201483 192119 5 1718973 250000 375000 = true := by
  decide +kernel

private theorem partP500k20h20_64 : entry false policyP500k20h20 20 20 192119 186700 5 1655613 250000 375000 = true := by
  decide +kernel

private theorem partP500k20h20_65 : entry false policyP500k20h20 20 20 186700 182442 5 1617296 250000 375000 = true := by
  decide +kernel

private theorem partP500k20h20_66 : entry false policyP500k20h20 20 20 182442 175680 5 1586238 250000 375000 = true := by
  decide +kernel

private theorem partP500k20h20_67 : entry false policyP500k20h20 20 20 175680 164186 5 1534992 250000 375000 = true := by
  decide +kernel

private theorem partP500k20h20_68 : entry false policyP500k20h20 20 20 164186 150333 5 1441470 250000 375000 = true := by
  decide +kernel

private theorem partP500k20h20_69 : entry false policyP500k20h20 20 20 150333 133888 5 1314524 250000 375000 = true := by
  decide +kernel

private theorem partP500k20h20_70 : entry false policyP500k20h20 20 20 133888 109007 5 1131266 250000 375000 = true := by
  decide +kernel

private theorem chainP500k20h20_71 : ChainAt false policyP500k20h20 20 20 109007 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 109007) < 250000)

private theorem chainP500k20h20_68 : ChainAt false policyP500k20h20 20 20 164186 250000 375000 :=
  ChainAt.cons partP500k20h20_68 (ChainAt.cons partP500k20h20_69 (ChainAt.cons partP500k20h20_70 (chainP500k20h20_71)))

private theorem partP500k20h20_72 : entry false policyP500k20h20 20 20 210158 191617 5 1716785 375000 500000 = true := by
  decide +kernel

private theorem partP500k20h20_73 : entry false policyP500k20h20 20 20 191617 175402 5 1547701 375000 500000 = true := by
  decide +kernel

private theorem partP500k20h20_74 : entry false policyP500k20h20 20 20 175402 153813 5 1362398 375000 500000 = true := by
  decide +kernel

private theorem partP500k20h20_75 : entry false policyP500k20h20 20 20 153813 114739 5 908324 375000 500000 = true := by
  decide +kernel

private theorem chainP500k20h20_76 : ChainAt false policyP500k20h20 20 20 114739 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 114739) < 375000)

private theorem chainP500k20h20_61 : ChainAt false policyP500k20h20 20 20 210158 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partP500k20h20_62 (ChainAt.cons partP500k20h20_63 (ChainAt.cons partP500k20h20_64 (ChainAt.cons partP500k20h20_65 (ChainAt.cons partP500k20h20_66 (ChainAt.cons partP500k20h20_67 (chainP500k20h20_68))))))) (ChainAt.cons partP500k20h20_72 (ChainAt.cons partP500k20h20_73 (ChainAt.cons partP500k20h20_74 (ChainAt.cons partP500k20h20_75 (chainP500k20h20_76)))))

private theorem chainP500k20h20_2 : ChainAt false policyP500k20h20 20 20 248379 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partP500k20h20_3 (ChainAt.cons partP500k20h20_4 (ChainAt.cons partP500k20h20_5 (ChainAt.cons partP500k20h20_6 (ChainAt.cons partP500k20h20_7 (chainP500k20h20_8)))))) (ChainAt.cons partP500k20h20_58 (ChainAt.cons partP500k20h20_59 (ChainAt.cons partP500k20h20_60 (chainP500k20h20_61))))

private theorem partP500k20h20_77 : entry false policyP500k20h20 20 20 254000 229493 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partP500k20h20_78 : entry false policyP500k20h20 20 20 229493 203718 5 1824689 500000 1000000 = true := by
  decide +kernel

private theorem partP500k20h20_79 : entry false policyP500k20h20 20 20 203718 173717 5 1514401 500000 1000000 = true := by
  decide +kernel

private theorem chainP500k20h20_80 : ChainAt false policyP500k20h20 20 20 173717 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 173717) < 500000)

private theorem chainP500k20h20_0 : ChainAt false policyP500k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partP500k20h20_1 (chainP500k20h20_2)) (ChainAt.cons partP500k20h20_77 (ChainAt.cons partP500k20h20_78 (ChainAt.cons partP500k20h20_79 (chainP500k20h20_80))))

private theorem coverP500k20h20 : Covers false policyP500k20h20 20 20 :=
  chainP500k20h20_0

theorem rangeP500k20h20 : Section false 500 537 20 20 :=
  section_of (N:=500) (M:=537) (k:=20) (H:=20) (p:=13431) (u:=101348) (P:=38169) coverP500k20h20 tollP500k20h20 gainP500k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondForceCheck
