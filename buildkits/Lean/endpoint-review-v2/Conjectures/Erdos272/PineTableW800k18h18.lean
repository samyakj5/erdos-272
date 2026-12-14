module

public import Conjectures.Erdos272.PineChain

/-! Refined column bounds for boards 800 to 806, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PineCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW800k18h18 : Mid.Policy := ⟨800, 806, 3, 2, 7893, 96956, false⟩

private theorem gainW800k18h18 : WorstPoint.Gram.checkGain false 18 40525 800 7 = true := by
  decide +kernel

private theorem tollW800k18h18 : WorstPoint.hitToll policyW800k18h18 18 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW800k18h18_0 : entry false policyW800k18h18 18 18 254000 124673 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_1 : entry false policyW800k18h18 18 18 124673 96003 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_2 : entry false policyW800k18h18 18 18 96003 76734 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_3 : entry false policyW800k18h18 18 18 76734 66414 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_4 : entry false policyW800k18h18 18 18 66414 59877 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_5 : entry false policyW800k18h18 18 18 59877 55218 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_6 : entry false policyW800k18h18 18 18 55218 51955 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_7 : entry false policyW800k18h18 18 18 51955 49722 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_8 : entry false policyW800k18h18 18 18 49722 48157 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_9 : entry false policyW800k18h18 18 18 48157 47015 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_10 : entry false policyW800k18h18 18 18 47015 46202 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_11 : entry false policyW800k18h18 18 18 46202 45700 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_13 : entry false policyW800k18h18 18 18 45700 42667 5 1999 0 48005 = true := by
  decide +kernel

private theorem partW800k18h18_14 : entry false policyW800k18h18 18 18 42667 40830 5 1999 0 48005 = true := by
  decide +kernel

private theorem partW800k18h18_15 : entry false policyW800k18h18 18 18 40830 39771 5 1999 0 48005 = true := by
  decide +kernel

private theorem partW800k18h18_16 : entry false policyW800k18h18 18 18 39771 39154 5 1999 0 48005 = true := by
  decide +kernel

private theorem partW800k18h18_18 : entry false policyW800k18h18 18 18 39154 37477 5 1999 0 24002 = true := by
  decide +kernel

private theorem partW800k18h18_19 : entry false policyW800k18h18 18 18 37477 36350 5 1999 0 24002 = true := by
  decide +kernel

private theorem partW800k18h18_20 : entry false policyW800k18h18 18 18 36350 35708 5 1999 0 24002 = true := by
  decide +kernel

private theorem partW800k18h18_22 : entry false policyW800k18h18 18 18 35708 34602 5 1999 0 12001 = true := by
  decide +kernel

private theorem partW800k18h18_23 : entry false policyW800k18h18 18 18 34602 33965 5 1999 0 12001 = true := by
  decide +kernel

private theorem partW800k18h18_24 : entry false policyW800k18h18 18 18 33965 32931 4 1000 0 12001 = true := by
  decide +kernel

private theorem partW800k18h18_25 : entry false policyW800k18h18 18 18 32931 30736 4 1000 0 12001 = true := by
  decide +kernel

private theorem partW800k18h18_26 : entry false policyW800k18h18 18 18 30736 26186 4 1000 0 12001 = true := by
  decide +kernel

private theorem partW800k18h18_27 : entry false policyW800k18h18 18 18 26186 16095 4 1000 0 12001 = true := by
  decide +kernel

private theorem partW800k18h18_28 : entry false policyW800k18h18 18 18 16095 0 3 1000 0 12001 = true := by
  decide +kernel

private theorem chainW800k18h18_27 : ChainAt false policyW800k18h18 18 18 26186 0 12001 :=
  ChainAt.cons partW800k18h18_27 (ChainAt.endAt partW800k18h18_28)

private theorem partW800k18h18_29 : entry false policyW800k18h18 18 18 35708 34921 5 1999 12001 24002 = true := by
  decide +kernel

private theorem partW800k18h18_30 : entry false policyW800k18h18 18 18 34921 34461 5 1999 12001 24002 = true := by
  decide +kernel

private theorem partW800k18h18_31 : entry false policyW800k18h18 18 18 34461 34178 5 1999 12001 24002 = true := by
  decide +kernel

private theorem partW800k18h18_32 : entry false policyW800k18h18 18 18 34178 33666 4 1000 12001 24002 = true := by
  decide +kernel

private theorem partW800k18h18_33 : entry false policyW800k18h18 18 18 33666 32611 4 1000 12001 24002 = true := by
  decide +kernel

private theorem partW800k18h18_34 : entry false policyW800k18h18 18 18 32611 30454 4 1000 12001 24002 = true := by
  decide +kernel

private theorem partW800k18h18_35 : entry false policyW800k18h18 18 18 30454 25927 4 1000 12001 24002 = true := by
  decide +kernel

private theorem partW800k18h18_36 : entry false policyW800k18h18 18 18 25927 15853 4 1000 12001 24002 = true := by
  decide +kernel

private theorem partW800k18h18_37 : entry false policyW800k18h18 18 18 15853 0 3 1000 12001 24002 = true := by
  decide +kernel

private theorem chainW800k18h18_34 : ChainAt false policyW800k18h18 18 18 32611 12001 24002 :=
  ChainAt.cons partW800k18h18_34 (ChainAt.cons partW800k18h18_35 (ChainAt.cons partW800k18h18_36 (ChainAt.endAt partW800k18h18_37)))

private theorem chainW800k18h18_21 : ChainAt false policyW800k18h18 18 18 35708 0 24002 :=
  ChainAt.split (mid:=12001) (ChainAt.cons partW800k18h18_22 (ChainAt.cons partW800k18h18_23 (ChainAt.cons partW800k18h18_24 (ChainAt.cons partW800k18h18_25 (ChainAt.cons partW800k18h18_26 (chainW800k18h18_27)))))) (ChainAt.cons partW800k18h18_29 (ChainAt.cons partW800k18h18_30 (ChainAt.cons partW800k18h18_31 (ChainAt.cons partW800k18h18_32 (ChainAt.cons partW800k18h18_33 (chainW800k18h18_34))))))

private theorem partW800k18h18_38 : entry false policyW800k18h18 18 18 39154 38087 5 1999 24002 48005 = true := by
  decide +kernel

private theorem partW800k18h18_39 : entry false policyW800k18h18 18 18 38087 37443 5 1999 24002 48005 = true := by
  decide +kernel

private theorem partW800k18h18_40 : entry false policyW800k18h18 18 18 37443 36861 5 1999 24002 48005 = true := by
  decide +kernel

private theorem partW800k18h18_42 : entry false policyW800k18h18 18 18 36861 35858 5 1999 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_43 : entry false policyW800k18h18 18 18 35858 35209 5 1999 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_44 : entry false policyW800k18h18 18 18 35209 34790 5 1999 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_45 : entry false policyW800k18h18 18 18 34790 34548 5 1999 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_46 : entry false policyW800k18h18 18 18 34548 34384 5 1999 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_47 : entry false policyW800k18h18 18 18 34384 34285 5 1999 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_48 : entry false policyW800k18h18 18 18 34285 34111 4 1000 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_49 : entry false policyW800k18h18 18 18 34111 33772 4 1000 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_50 : entry false policyW800k18h18 18 18 33772 33103 4 1000 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_51 : entry false policyW800k18h18 18 18 33103 31728 4 1000 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_52 : entry false policyW800k18h18 18 18 31728 28840 4 1000 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_53 : entry false policyW800k18h18 18 18 28840 22826 4 1000 24002 36003 = true := by
  decide +kernel

private theorem partW800k18h18_54 : entry false policyW800k18h18 18 18 22826 8549 4 1000 24002 36003 = true := by
  decide +kernel

private theorem chainW800k18h18_55 : ChainAt false policyW800k18h18 18 18 8549 24002 36003 :=
  ChainAt.close (by decide +kernel : min 36003 (Maple.exteriorCost 8549) < 24002)

private theorem chainW800k18h18_47 : ChainAt false policyW800k18h18 18 18 34384 24002 36003 :=
  ChainAt.cons partW800k18h18_47 (ChainAt.cons partW800k18h18_48 (ChainAt.cons partW800k18h18_49 (ChainAt.cons partW800k18h18_50 (ChainAt.cons partW800k18h18_51 (ChainAt.cons partW800k18h18_52 (ChainAt.cons partW800k18h18_53 (ChainAt.cons partW800k18h18_54 (chainW800k18h18_55))))))))

private theorem partW800k18h18_56 : entry false policyW800k18h18 18 18 36861 35819 5 1999 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_57 : entry false policyW800k18h18 18 18 35819 35114 5 1999 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_58 : entry false policyW800k18h18 18 18 35114 34647 5 1999 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_59 : entry false policyW800k18h18 18 18 34647 34333 5 1999 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_60 : entry false policyW800k18h18 18 18 34333 34140 5 1999 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_61 : entry false policyW800k18h18 18 18 34140 33916 4 1000 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_62 : entry false policyW800k18h18 18 18 33916 33468 4 1000 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_63 : entry false policyW800k18h18 18 18 33468 32522 4 1000 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_64 : entry false policyW800k18h18 18 18 32522 30539 4 1000 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_65 : entry false policyW800k18h18 18 18 30539 26280 4 1000 36003 48005 = true := by
  decide +kernel

private theorem partW800k18h18_66 : entry false policyW800k18h18 18 18 26280 16587 4 1000 36003 48005 = true := by
  decide +kernel

private theorem chainW800k18h18_67 : ChainAt false policyW800k18h18 18 18 16587 36003 48005 :=
  ChainAt.close (by decide +kernel : min 48005 (Maple.exteriorCost 16587) < 36003)

private theorem chainW800k18h18_61 : ChainAt false policyW800k18h18 18 18 34140 36003 48005 :=
  ChainAt.cons partW800k18h18_61 (ChainAt.cons partW800k18h18_62 (ChainAt.cons partW800k18h18_63 (ChainAt.cons partW800k18h18_64 (ChainAt.cons partW800k18h18_65 (ChainAt.cons partW800k18h18_66 (chainW800k18h18_67))))))

private theorem chainW800k18h18_41 : ChainAt false policyW800k18h18 18 18 36861 24002 48005 :=
  ChainAt.split (mid:=36003) (ChainAt.cons partW800k18h18_42 (ChainAt.cons partW800k18h18_43 (ChainAt.cons partW800k18h18_44 (ChainAt.cons partW800k18h18_45 (ChainAt.cons partW800k18h18_46 (chainW800k18h18_47)))))) (ChainAt.cons partW800k18h18_56 (ChainAt.cons partW800k18h18_57 (ChainAt.cons partW800k18h18_58 (ChainAt.cons partW800k18h18_59 (ChainAt.cons partW800k18h18_60 (chainW800k18h18_61))))))

private theorem chainW800k18h18_17 : ChainAt false policyW800k18h18 18 18 39154 0 48005 :=
  ChainAt.split (mid:=24002) (ChainAt.cons partW800k18h18_18 (ChainAt.cons partW800k18h18_19 (ChainAt.cons partW800k18h18_20 (chainW800k18h18_21)))) (ChainAt.cons partW800k18h18_38 (ChainAt.cons partW800k18h18_39 (ChainAt.cons partW800k18h18_40 (chainW800k18h18_41))))

private theorem chainW800k18h18_13 : ChainAt false policyW800k18h18 18 18 45700 0 48005 :=
  ChainAt.cons partW800k18h18_13 (ChainAt.cons partW800k18h18_14 (ChainAt.cons partW800k18h18_15 (ChainAt.cons partW800k18h18_16 (chainW800k18h18_17))))

private theorem partW800k18h18_68 : entry false policyW800k18h18 18 18 45700 43682 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_69 : entry false policyW800k18h18 18 18 43682 42099 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_70 : entry false policyW800k18h18 18 18 42099 40814 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_71 : entry false policyW800k18h18 18 18 40814 39779 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_72 : entry false policyW800k18h18 18 18 39779 38922 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_73 : entry false policyW800k18h18 18 18 38922 38210 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_74 : entry false policyW800k18h18 18 18 38210 37559 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_75 : entry false policyW800k18h18 18 18 37559 37050 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_76 : entry false policyW800k18h18 18 18 37050 36468 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_77 : entry false policyW800k18h18 18 18 36468 35961 5 1999 48005 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_79 : entry false policyW800k18h18 18 18 35961 34777 5 1999 48005 61359 = true := by
  decide +kernel

private theorem partW800k18h18_80 : entry false policyW800k18h18 18 18 34777 33894 5 1999 48005 61359 = true := by
  decide +kernel

private theorem partW800k18h18_81 : entry false policyW800k18h18 18 18 33894 33237 5 1999 48005 61359 = true := by
  decide +kernel

private theorem partW800k18h18_82 : entry false policyW800k18h18 18 18 33237 31835 4 1000 48005 61359 = true := by
  decide +kernel

private theorem partW800k18h18_83 : entry false policyW800k18h18 18 18 31835 28743 4 1000 48005 61359 = true := by
  decide +kernel

private theorem partW800k18h18_84 : entry false policyW800k18h18 18 18 28743 21927 4 1000 48005 61359 = true := by
  decide +kernel

private theorem chainW800k18h18_85 : ChainAt false policyW800k18h18 18 18 21927 48005 61359 :=
  ChainAt.close (by decide +kernel : min 61359 (Maple.exteriorCost 21927) < 48005)

private theorem chainW800k18h18_82 : ChainAt false policyW800k18h18 18 18 33237 48005 61359 :=
  ChainAt.cons partW800k18h18_82 (ChainAt.cons partW800k18h18_83 (ChainAt.cons partW800k18h18_84 (chainW800k18h18_85)))

private theorem partW800k18h18_86 : entry false policyW800k18h18 18 18 35961 33264 5 1999 61359 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_87 : entry false policyW800k18h18 18 18 33264 30263 5 1999 61359 1000000 = true := by
  decide +kernel

private theorem partW800k18h18_88 : entry false policyW800k18h18 18 18 30263 23501 5 1000 61359 1000000 = true := by
  decide +kernel

private theorem chainW800k18h18_89 : ChainAt false policyW800k18h18 18 18 23501 61359 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 23501) < 61359)

private theorem chainW800k18h18_78 : ChainAt false policyW800k18h18 18 18 35961 48005 1000000 :=
  ChainAt.split (mid:=61359) (ChainAt.cons partW800k18h18_79 (ChainAt.cons partW800k18h18_80 (ChainAt.cons partW800k18h18_81 (chainW800k18h18_82)))) (ChainAt.cons partW800k18h18_86 (ChainAt.cons partW800k18h18_87 (ChainAt.cons partW800k18h18_88 (chainW800k18h18_89))))

private theorem chainW800k18h18_68 : ChainAt false policyW800k18h18 18 18 45700 48005 1000000 :=
  ChainAt.cons partW800k18h18_68 (ChainAt.cons partW800k18h18_69 (ChainAt.cons partW800k18h18_70 (ChainAt.cons partW800k18h18_71 (ChainAt.cons partW800k18h18_72 (ChainAt.cons partW800k18h18_73 (ChainAt.cons partW800k18h18_74 (ChainAt.cons partW800k18h18_75 (ChainAt.cons partW800k18h18_76 (ChainAt.cons partW800k18h18_77 (chainW800k18h18_78))))))))))

private theorem chainW800k18h18_12 : ChainAt false policyW800k18h18 18 18 45700 0 1000000 :=
  ChainAt.split (mid:=48005) (chainW800k18h18_13) (chainW800k18h18_68)

private theorem coverW800k18h18 : Covers false policyW800k18h18 18 18 :=
  ChainAt.cons partW800k18h18_0 (ChainAt.cons partW800k18h18_1 (ChainAt.cons partW800k18h18_2 (ChainAt.cons partW800k18h18_3 (ChainAt.cons partW800k18h18_4 (ChainAt.cons partW800k18h18_5 (ChainAt.cons partW800k18h18_6 (ChainAt.cons partW800k18h18_7 (ChainAt.cons partW800k18h18_8 (ChainAt.cons partW800k18h18_9 (ChainAt.cons partW800k18h18_10 (ChainAt.cons partW800k18h18_11 (chainW800k18h18_12))))))))))))

theorem rangeW800k18h18 : Section false 800 806 18 18 :=
  section_of (p:=7893) (u:=96956) (P:=40525) coverW800k18h18 tollW800k18h18 gainW800k18h18
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.PineCheck
