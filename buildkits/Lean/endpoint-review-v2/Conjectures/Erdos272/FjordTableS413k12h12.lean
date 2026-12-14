module

public import Conjectures.Erdos272.FjordChain

/-! Refined column bounds for boards 413 to 424, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordCheck


set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyS413k12h12 : Mid.Policy := ⟨413, 424, 39, 12, 12066, 98580, false⟩

private theorem gainS413k12h12 : WorstPoint.Gram.checkGain true 12 26537 413 12 = true := by
  decide +kernel

private theorem tollS413k12h12 : WorstPoint.crestToll policyS413k12h12 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS413k12h12_1 : entry true policyS413k12h12 12 12 254000 243288 2 1999 0 500000 = true := by
  decide +kernel

private theorem partS413k12h12_2 : entry true policyS413k12h12 12 12 243288 240960 2 1977971 0 500000 = true := by
  decide +kernel

private theorem partS413k12h12_4 : entry true policyS413k12h12 12 12 240960 227568 3 1968509 0 250000 = true := by
  decide +kernel

private theorem partS413k12h12_5 : entry true policyS413k12h12 12 12 227568 220715 3 1913165 0 250000 = true := by
  decide +kernel

private theorem partS413k12h12_6 : entry true policyS413k12h12 12 12 220715 217518 3 1884215 0 250000 = true := by
  decide +kernel

private theorem partS413k12h12_7 : entry true policyS413k12h12 12 12 217518 215080 3 1870555 0 250000 = true := by
  decide +kernel

private theorem partS413k12h12_8 : entry true policyS413k12h12 12 12 215080 213823 3 1860071 0 250000 = true := by
  decide +kernel

private theorem partS413k12h12_9 : entry true policyS413k12h12 12 12 213823 212799 3 1854641 0 250000 = true := by
  decide +kernel

private theorem partS413k12h12_11 : entry true policyS413k12h12 12 12 212799 196557 3 4849855055 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_12 : entry true policyS413k12h12 12 12 196557 180833 3 4849783239 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_13 : entry true policyS413k12h12 12 12 180833 167085 3 4649710629 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_14 : entry true policyS413k12h12 12 12 167085 156240 3 4649644691 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_15 : entry true policyS413k12h12 12 12 156240 146902 3 4449590539 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_16 : entry true policyS413k12h12 12 12 146902 140459 3 4449542561 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_17 : entry true policyS413k12h12 12 12 140459 134008 3 4449508565 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_18 : entry true policyS413k12h12 12 12 134008 128761 3 4449473735 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_19 : entry true policyS413k12h12 12 12 128761 124744 3 4451444783 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_20 : entry true policyS413k12h12 12 12 124744 116620 3 4451422217 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_21 : entry true policyS413k12h12 12 12 116620 107362 3 4451375439 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_22 : entry true policyS413k12h12 12 12 107362 99101 3 4251319897 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_23 : entry true policyS413k12h12 12 12 99101 92220 3 4251268465 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_24 : entry true policyS413k12h12 12 12 92220 87715 3 4251223961 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_25 : entry true policyS413k12h12 12 12 87715 84770 3 4271193941 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_26 : entry true policyS413k12h12 12 12 84770 81926 4 4271173883 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_27 : entry true policyS413k12h12 12 12 81926 79935 4 4271154181 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_28 : entry true policyS413k12h12 12 12 79935 78432 4 4271140183 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_29 : entry true policyS413k12h12 12 12 78432 77228 4 4271129501 0 125000 = true := by
  decide +kernel

private theorem partS413k12h12_31 : entry true policyS413k12h12 12 12 77228 68124 4 4071120669 0 62500 = true := by
  decide +kernel

private theorem partS413k12h12_32 : entry true policyS413k12h12 12 12 68124 60951 4 4073053097 0 62500 = true := by
  decide +kernel

private theorem partS413k12h12_33 : entry true policyS413k12h12 12 12 60951 55276 4 4072996605 0 62500 = true := by
  decide +kernel

private theorem partS413k12h12_34 : entry true policyS413k12h12 12 12 55276 50987 4 4072949507 0 62500 = true := by
  decide +kernel

private theorem partS413k12h12_35 : entry true policyS413k12h12 12 12 50987 47760 4 4272912487 0 62500 = true := by
  decide +kernel

private theorem partS413k12h12_36 : entry true policyS413k12h12 12 12 47760 45149 4 4092883257 0 62500 = true := by
  decide +kernel

private theorem partS413k12h12_37 : entry true policyS413k12h12 12 12 45149 43071 4 4092859025 0 62500 = true := by
  decide +kernel

private theorem partS413k12h12_38 : entry true policyS413k12h12 12 12 43071 41033 4 4092839237 0 62500 = true := by
  decide +kernel

private theorem partS413k12h12_39 : entry true policyS413k12h12 12 12 41033 39755 4 4092819359 0 62500 = true := by
  decide +kernel

private theorem partS413k12h12_41 : entry true policyS413k12h12 12 12 39755 33796 4 3892806441 0 31250 = true := by
  decide +kernel

private theorem partS413k12h12_42 : entry true policyS413k12h12 12 12 33796 29489 4 3892744241 0 31250 = true := by
  decide +kernel

private theorem partS413k12h12_43 : entry true policyS413k12h12 12 12 29489 26843 4 3892695789 0 31250 = true := by
  decide +kernel

private theorem partS413k12h12_44 : entry true policyS413k12h12 12 12 26843 25218 4 3892664247 0 31250 = true := by
  decide +kernel

private theorem partS413k12h12_45 : entry true policyS413k12h12 12 12 25218 23294 4 2918953933591222 0 31250 = true := by
  decide +kernel

private theorem partS413k12h12_46 : entry true policyS413k12h12 12 12 23294 19197 4 2552005104618048 0 31250 = true := by
  decide +kernel

private theorem partS413k12h12_47 : entry true policyS413k12h12 12 12 19197 9341 3 1692003384560906 0 31250 = true := by
  decide +kernel

private theorem partS413k12h12_48 : entry true policyS413k12h12 12 12 9341 0 2 391596 0 31250 = true := by
  decide +kernel

private theorem chainS413k12h12_41 : ChainAt true policyS413k12h12 12 12 39755 0 31250 :=
  ChainAt.cons partS413k12h12_41 (ChainAt.cons partS413k12h12_42 (ChainAt.cons partS413k12h12_43 (ChainAt.cons partS413k12h12_44 (ChainAt.cons partS413k12h12_45 (ChainAt.cons partS413k12h12_46 (ChainAt.cons partS413k12h12_47 (ChainAt.endAt partS413k12h12_48)))))))

private theorem partS413k12h12_49 : entry true policyS413k12h12 12 12 39755 34594 4 4294696285 31250 62500 = true := by
  decide +kernel

private theorem partS413k12h12_50 : entry true policyS413k12h12 12 12 34594 30377 4 4094626041 31250 62500 = true := by
  decide +kernel

private theorem partS413k12h12_51 : entry true policyS413k12h12 12 12 30377 27375 4 4094561431 31250 62500 = true := by
  decide +kernel

private theorem partS413k12h12_52 : entry true policyS413k12h12 12 12 27375 21782 4 1876003752507448 31250 62500 = true := by
  decide +kernel

private theorem partS413k12h12_53 : entry true policyS413k12h12 12 12 21782 5894 3 966001932388496 31250 62500 = true := by
  decide +kernel

private theorem chainS413k12h12_54 : ChainAt true policyS413k12h12 12 12 5894 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 5894) < 31250)

private theorem chainS413k12h12_49 : ChainAt true policyS413k12h12 12 12 39755 31250 62500 :=
  ChainAt.cons partS413k12h12_49 (ChainAt.cons partS413k12h12_50 (ChainAt.cons partS413k12h12_51 (ChainAt.cons partS413k12h12_52 (ChainAt.cons partS413k12h12_53 (chainS413k12h12_54)))))

private theorem chainS413k12h12_40 : ChainAt true policyS413k12h12 12 12 39755 0 62500 :=
  ChainAt.split (mid:=31250) (chainS413k12h12_41) (chainS413k12h12_49)

private theorem partS413k12h12_55 : entry true policyS413k12h12 12 12 77228 67080 4 4473001235 62500 125000 = true := by
  decide +kernel

private theorem partS413k12h12_56 : entry true policyS413k12h12 12 12 67080 58616 4 4672902075 62500 125000 = true := by
  decide +kernel

private theorem partS413k12h12_57 : entry true policyS413k12h12 12 12 58616 52318 4 4672808083 62500 125000 = true := by
  decide +kernel

private theorem partS413k12h12_58 : entry true policyS413k12h12 12 12 52318 45301 4 4674728573 62500 125000 = true := by
  decide +kernel

private theorem partS413k12h12_59 : entry true policyS413k12h12 12 12 45301 37485 4 4494624843 62500 125000 = true := by
  decide +kernel

private theorem partS413k12h12_60 : entry true policyS413k12h12 12 12 37485 27579 4 4294473979 62500 125000 = true := by
  decide +kernel

private theorem chainS413k12h12_61 : ChainAt true policyS413k12h12 12 12 27579 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 27579) < 62500)

private theorem chainS413k12h12_30 : ChainAt true policyS413k12h12 12 12 77228 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS413k12h12_31 (ChainAt.cons partS413k12h12_32 (ChainAt.cons partS413k12h12_33 (ChainAt.cons partS413k12h12_34 (ChainAt.cons partS413k12h12_35 (ChainAt.cons partS413k12h12_36 (ChainAt.cons partS413k12h12_37 (ChainAt.cons partS413k12h12_38 (ChainAt.cons partS413k12h12_39 (chainS413k12h12_40)))))))))) (ChainAt.cons partS413k12h12_55 (ChainAt.cons partS413k12h12_56 (ChainAt.cons partS413k12h12_57 (ChainAt.cons partS413k12h12_58 (ChainAt.cons partS413k12h12_59 (ChainAt.cons partS413k12h12_60 (chainS413k12h12_61)))))))

private theorem chainS413k12h12_27 : ChainAt true policyS413k12h12 12 12 81926 0 125000 :=
  ChainAt.cons partS413k12h12_27 (ChainAt.cons partS413k12h12_28 (ChainAt.cons partS413k12h12_29 (chainS413k12h12_30)))

private theorem chainS413k12h12_13 : ChainAt true policyS413k12h12 12 12 180833 0 125000 :=
  ChainAt.cons partS413k12h12_13 (ChainAt.cons partS413k12h12_14 (ChainAt.cons partS413k12h12_15 (ChainAt.cons partS413k12h12_16 (ChainAt.cons partS413k12h12_17 (ChainAt.cons partS413k12h12_18 (ChainAt.cons partS413k12h12_19 (ChainAt.cons partS413k12h12_20 (ChainAt.cons partS413k12h12_21 (ChainAt.cons partS413k12h12_22 (ChainAt.cons partS413k12h12_23 (ChainAt.cons partS413k12h12_24 (ChainAt.cons partS413k12h12_25 (ChainAt.cons partS413k12h12_26 (chainS413k12h12_27))))))))))))))

private theorem partS413k12h12_62 : entry true policyS413k12h12 12 12 212799 197365 3 4849830609 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_63 : entry true policyS413k12h12 12 12 197365 181120 3 4849749931 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_64 : entry true policyS413k12h12 12 12 181120 164857 3 4849659999 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_65 : entry true policyS413k12h12 12 12 164857 150485 3 4649563571 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_66 : entry true policyS413k12h12 12 12 150485 134130 3 4649472193 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_67 : entry true policyS413k12h12 12 12 134130 117003 3 4651359007 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_68 : entry true policyS413k12h12 12 12 117003 104451 3 4651226373 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_69 : entry true policyS413k12h12 12 12 104451 95314 3 4651116225 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_70 : entry true policyS413k12h12 12 12 95314 84365 4 4853026355 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_71 : entry true policyS413k12h12 12 12 84365 71377 4 4874902013 125000 250000 = true := by
  decide +kernel

private theorem partS413k12h12_72 : entry true policyS413k12h12 12 12 71377 54944 4 4874712129 125000 250000 = true := by
  decide +kernel

private theorem chainS413k12h12_73 : ChainAt true policyS413k12h12 12 12 54944 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 54944) < 125000)

private theorem chainS413k12h12_64 : ChainAt true policyS413k12h12 12 12 181120 125000 250000 :=
  ChainAt.cons partS413k12h12_64 (ChainAt.cons partS413k12h12_65 (ChainAt.cons partS413k12h12_66 (ChainAt.cons partS413k12h12_67 (ChainAt.cons partS413k12h12_68 (ChainAt.cons partS413k12h12_69 (ChainAt.cons partS413k12h12_70 (ChainAt.cons partS413k12h12_71 (ChainAt.cons partS413k12h12_72 (chainS413k12h12_73)))))))))

private theorem chainS413k12h12_10 : ChainAt true policyS413k12h12 12 12 212799 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS413k12h12_11 (ChainAt.cons partS413k12h12_12 (chainS413k12h12_13))) (ChainAt.cons partS413k12h12_62 (ChainAt.cons partS413k12h12_63 (chainS413k12h12_64)))

private theorem partS413k12h12_74 : entry true policyS413k12h12 12 12 240960 214150 3 1955987 250000 500000 = true := by
  decide +kernel

private theorem partS413k12h12_75 : entry true policyS413k12h12 12 12 214150 202179 3 1799761 250000 500000 = true := by
  decide +kernel

private theorem partS413k12h12_76 : entry true policyS413k12h12 12 12 202179 197091 3 1723551 250000 500000 = true := by
  decide +kernel

private theorem partS413k12h12_77 : entry true policyS413k12h12 12 12 197091 194763 3 1689677 250000 500000 = true := by
  decide +kernel

private theorem partS413k12h12_79 : entry true policyS413k12h12 12 12 194763 177700 3 4851678701 250000 375000 = true := by
  decide +kernel

private theorem partS413k12h12_80 : entry true policyS413k12h12 12 12 177700 153048 3 4851555415 250000 375000 = true := by
  decide +kernel

private theorem partS413k12h12_81 : entry true policyS413k12h12 12 12 153048 128080 3 4851345775 250000 375000 = true := by
  decide +kernel

private theorem partS413k12h12_82 : entry true policyS413k12h12 12 12 128080 101747 3 4851056917 250000 375000 = true := by
  decide +kernel

private theorem chainS413k12h12_83 : ChainAt true policyS413k12h12 12 12 101747 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 101747) < 250000)

private theorem partS413k12h12_84 : entry true policyS413k12h12 12 12 194763 172657 3 1578839 375000 500000 = true := by
  decide +kernel

private theorem partS413k12h12_85 : entry true policyS413k12h12 12 12 172657 146020 3 1325101 375000 500000 = true := by
  decide +kernel

private theorem chainS413k12h12_86 : ChainAt true policyS413k12h12 12 12 146020 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 146020) < 375000)

private theorem chainS413k12h12_78 : ChainAt true policyS413k12h12 12 12 194763 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS413k12h12_79 (ChainAt.cons partS413k12h12_80 (ChainAt.cons partS413k12h12_81 (ChainAt.cons partS413k12h12_82 (chainS413k12h12_83))))) (ChainAt.cons partS413k12h12_84 (ChainAt.cons partS413k12h12_85 (chainS413k12h12_86)))

private theorem chainS413k12h12_3 : ChainAt true policyS413k12h12 12 12 240960 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS413k12h12_4 (ChainAt.cons partS413k12h12_5 (ChainAt.cons partS413k12h12_6 (ChainAt.cons partS413k12h12_7 (ChainAt.cons partS413k12h12_8 (ChainAt.cons partS413k12h12_9 (chainS413k12h12_10))))))) (ChainAt.cons partS413k12h12_74 (ChainAt.cons partS413k12h12_75 (ChainAt.cons partS413k12h12_76 (ChainAt.cons partS413k12h12_77 (chainS413k12h12_78)))))

private theorem partS413k12h12_87 : entry true policyS413k12h12 12 12 254000 221739 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS413k12h12_88 : entry true policyS413k12h12 12 12 221739 186002 3 1745153 500000 1000000 = true := by
  decide +kernel

private theorem chainS413k12h12_89 : ChainAt true policyS413k12h12 12 12 186002 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 186002) < 500000)

private theorem chainS413k12h12_0 : ChainAt true policyS413k12h12 12 12 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS413k12h12_1 (ChainAt.cons partS413k12h12_2 (chainS413k12h12_3))) (ChainAt.cons partS413k12h12_87 (ChainAt.cons partS413k12h12_88 (chainS413k12h12_89)))

private theorem coverS413k12h12 : Covers true policyS413k12h12 12 12 :=
  chainS413k12h12_0

theorem rangeS413k12h12 : Section true 413 424 12 12 :=
  section_of (N:=413) (M:=424) (k:=12) (H:=12) (p:=12066) (u:=98580) (P:=26537) coverS413k12h12 tollS413k12h12 gainS413k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordCheck
