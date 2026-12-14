module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 574, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k20h20 : Mid.Policy := ⟨500, 574, 37, 20, 14554, 105466, false⟩

private theorem gainS500k20h20 : WorstPoint.Gram.checkGain true 20 49896 500 75 = true := by
  decide +kernel

private theorem tollS500k20h20 : WorstPoint.crestToll policyS500k20h20 21 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k20h20_1 : entry true policyS500k20h20 20 20 254000 250930 5 1000 0 500000 = true := by
  decide +kernel

private theorem partS500k20h20_3 : entry true policyS500k20h20 20 20 250930 247209 5 1999 0 250000 = true := by
  decide +kernel

private theorem partS500k20h20_5 : entry true policyS500k20h20 20 20 247209 239321 5 1993807 0 125000 = true := by
  decide +kernel

private theorem partS500k20h20_6 : entry true policyS500k20h20 20 20 239321 236474 5 1961819 0 125000 = true := by
  decide +kernel

private theorem partS500k20h20_7 : entry true policyS500k20h20 20 20 236474 234656 5 1950145 0 125000 = true := by
  decide +kernel

private theorem partS500k20h20_9 : entry true policyS500k20h20 20 20 234656 228189 5 1942655 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_10 : entry true policyS500k20h20 20 20 228189 221060 5 1915767 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_11 : entry true policyS500k20h20 20 20 221060 217595 5 1885683 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_12 : entry true policyS500k20h20 20 20 217595 213010 5 132184003066 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_13 : entry true policyS500k20h20 20 20 213010 207592 5 146697997818 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_14 : entry true policyS500k20h20 20 20 207592 200833 5 163957991448 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_15 : entry true policyS500k20h20 20 20 200833 192074 5 185655983230 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_16 : entry true policyS500k20h20 20 20 192074 179022 5 214061972110 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_17 : entry true policyS500k20h20 20 20 179022 162466 5 257011954450 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_18 : entry true policyS500k20h20 20 20 162466 140875 5 312619929902 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_19 : entry true policyS500k20h20 20 20 140875 112952 5 387173893506 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_20 : entry true policyS500k20h20 20 20 112952 76801 5 487373836706 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_21 : entry true policyS500k20h20 20 20 76801 36196 5 624387737906 0 62500 = true := by
  decide +kernel

private theorem partS500k20h20_22 : entry true policyS500k20h20 20 20 36196 0 4 766010 0 62500 = true := by
  decide +kernel

private theorem chainS500k20h20_13 : ChainAt true policyS500k20h20 20 20 213010 0 62500 :=
  ChainAt.cons partS500k20h20_13 (ChainAt.cons partS500k20h20_14 (ChainAt.cons partS500k20h20_15 (ChainAt.cons partS500k20h20_16 (ChainAt.cons partS500k20h20_17 (ChainAt.cons partS500k20h20_18 (ChainAt.cons partS500k20h20_19 (ChainAt.cons partS500k20h20_20 (ChainAt.cons partS500k20h20_21 (ChainAt.endAt partS500k20h20_22)))))))))

private theorem partS500k20h20_23 : entry true policyS500k20h20 20 20 234656 228899 5 1938349 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_24 : entry true policyS500k20h20 20 20 228899 220361 5 1912699 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_25 : entry true policyS500k20h20 20 20 220361 215429 5 1873962 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_26 : entry true policyS500k20h20 20 20 215429 209206 5 1851190 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_27 : entry true policyS500k20h20 20 20 209206 201462 5 1822018 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_28 : entry true policyS500k20h20 20 20 201462 192086 5 1784998 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_29 : entry true policyS500k20h20 20 20 192086 178274 5 1739038 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_30 : entry true policyS500k20h20 20 20 178274 160196 5 37569706402 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_31 : entry true policyS500k20h20 20 20 160196 137126 5 97019668810 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_32 : entry true policyS500k20h20 20 20 137126 107217 5 175093612626 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_33 : entry true policyS500k20h20 20 20 107217 71634 5 280393519942 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_34 : entry true policyS500k20h20 20 20 71634 33816 5 943492 62500 125000 = true := by
  decide +kernel

private theorem partS500k20h20_35 : entry true policyS500k20h20 20 20 33816 0 3 368078 62500 125000 = true := by
  decide +kernel

private theorem chainS500k20h20_27 : ChainAt true policyS500k20h20 20 20 209206 62500 125000 :=
  ChainAt.cons partS500k20h20_27 (ChainAt.cons partS500k20h20_28 (ChainAt.cons partS500k20h20_29 (ChainAt.cons partS500k20h20_30 (ChainAt.cons partS500k20h20_31 (ChainAt.cons partS500k20h20_32 (ChainAt.cons partS500k20h20_33 (ChainAt.cons partS500k20h20_34 (ChainAt.endAt partS500k20h20_35))))))))

private theorem chainS500k20h20_8 : ChainAt true policyS500k20h20 20 20 234656 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS500k20h20_9 (ChainAt.cons partS500k20h20_10 (ChainAt.cons partS500k20h20_11 (ChainAt.cons partS500k20h20_12 (chainS500k20h20_13))))) (ChainAt.cons partS500k20h20_23 (ChainAt.cons partS500k20h20_24 (ChainAt.cons partS500k20h20_25 (ChainAt.cons partS500k20h20_26 (chainS500k20h20_27)))))

private theorem partS500k20h20_36 : entry true policyS500k20h20 20 20 247209 235053 5 1992197 125000 250000 = true := by
  decide +kernel

private theorem partS500k20h20_37 : entry true policyS500k20h20 20 20 235053 232706 5 1935285 125000 250000 = true := by
  decide +kernel

private theorem partS500k20h20_39 : entry true policyS500k20h20 20 20 232706 226911 5 1924073 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_40 : entry true policyS500k20h20 20 20 226911 217740 5 1896061 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_41 : entry true policyS500k20h20 20 20 217740 210860 5 1850726 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_42 : entry true policyS500k20h20 20 20 210860 203065 5 1815854 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_43 : entry true policyS500k20h20 20 20 203065 192964 5 1775376 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_44 : entry true policyS500k20h20 20 20 192964 177987 5 1721262 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_45 : entry true policyS500k20h20 20 20 177987 158658 5 1637134 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_46 : entry true policyS500k20h20 20 20 158658 135323 5 1520318 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_47 : entry true policyS500k20h20 20 20 135323 104359 5 1363002 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_48 : entry true policyS500k20h20 20 20 104359 69384 5 67795178508 125000 187500 = true := by
  decide +kernel

private theorem partS500k20h20_49 : entry true policyS500k20h20 20 20 69384 25469 5 194860865366 125000 187500 = true := by
  decide +kernel

private theorem chainS500k20h20_50 : ChainAt true policyS500k20h20 20 20 25469 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 25469) < 125000)

private theorem chainS500k20h20_44 : ChainAt true policyS500k20h20 20 20 192964 125000 187500 :=
  ChainAt.cons partS500k20h20_44 (ChainAt.cons partS500k20h20_45 (ChainAt.cons partS500k20h20_46 (ChainAt.cons partS500k20h20_47 (ChainAt.cons partS500k20h20_48 (ChainAt.cons partS500k20h20_49 (chainS500k20h20_50))))))

private theorem partS500k20h20_51 : entry true policyS500k20h20 20 20 232706 218470 5 1917507 187500 250000 = true := by
  decide +kernel

private theorem partS500k20h20_52 : entry true policyS500k20h20 20 20 218470 210340 5 1841556 187500 250000 = true := by
  decide +kernel

private theorem partS500k20h20_53 : entry true policyS500k20h20 20 20 210340 200750 5 1796358 187500 250000 = true := by
  decide +kernel

private theorem partS500k20h20_54 : entry true policyS500k20h20 20 20 200750 186144 5 1741112 187500 250000 = true := by
  decide +kernel

private theorem partS500k20h20_55 : entry true policyS500k20h20 20 20 186144 168696 5 1652372 187500 250000 = true := by
  decide +kernel

private theorem partS500k20h20_56 : entry true policyS500k20h20 20 20 168696 147038 5 1537482 187500 250000 = true := by
  decide +kernel

private theorem partS500k20h20_57 : entry true policyS500k20h20 20 20 147038 118364 5 1376612 187500 250000 = true := by
  decide +kernel

private theorem partS500k20h20_58 : entry true policyS500k20h20 20 20 118364 85898 5 1111062 187500 250000 = true := by
  decide +kernel

private theorem partS500k20h20_59 : entry true policyS500k20h20 20 20 85898 35592 6 502446 187500 250000 = true := by
  decide +kernel

private theorem chainS500k20h20_60 : ChainAt true policyS500k20h20 20 20 35592 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 35592) < 187500)

private theorem chainS500k20h20_56 : ChainAt true policyS500k20h20 20 20 168696 187500 250000 :=
  ChainAt.cons partS500k20h20_56 (ChainAt.cons partS500k20h20_57 (ChainAt.cons partS500k20h20_58 (ChainAt.cons partS500k20h20_59 (chainS500k20h20_60))))

private theorem chainS500k20h20_38 : ChainAt true policyS500k20h20 20 20 232706 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partS500k20h20_39 (ChainAt.cons partS500k20h20_40 (ChainAt.cons partS500k20h20_41 (ChainAt.cons partS500k20h20_42 (ChainAt.cons partS500k20h20_43 (chainS500k20h20_44)))))) (ChainAt.cons partS500k20h20_51 (ChainAt.cons partS500k20h20_52 (ChainAt.cons partS500k20h20_53 (ChainAt.cons partS500k20h20_54 (ChainAt.cons partS500k20h20_55 (chainS500k20h20_56))))))

private theorem chainS500k20h20_4 : ChainAt true policyS500k20h20 20 20 247209 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS500k20h20_5 (ChainAt.cons partS500k20h20_6 (ChainAt.cons partS500k20h20_7 (chainS500k20h20_8)))) (ChainAt.cons partS500k20h20_36 (ChainAt.cons partS500k20h20_37 (chainS500k20h20_38)))

private theorem partS500k20h20_61 : entry true policyS500k20h20 20 20 250930 229602 5 1000 250000 500000 = true := by
  decide +kernel

private theorem partS500k20h20_62 : entry true policyS500k20h20 20 20 229602 220764 5 1891952 250000 500000 = true := by
  decide +kernel

private theorem partS500k20h20_63 : entry true policyS500k20h20 20 20 220764 217865 5 1840000 250000 500000 = true := by
  decide +kernel

private theorem partS500k20h20_65 : entry true policyS500k20h20 20 20 217865 210360 5 1822514 250000 375000 = true := by
  decide +kernel

private theorem partS500k20h20_66 : entry true policyS500k20h20 20 20 210360 204319 5 1776126 250000 375000 = true := by
  decide +kernel

private theorem partS500k20h20_67 : entry true policyS500k20h20 20 20 204319 194039 5 1737520 250000 375000 = true := by
  decide +kernel

private theorem partS500k20h20_68 : entry true policyS500k20h20 20 20 194039 183493 5 1668884 250000 375000 = true := by
  decide +kernel

private theorem partS500k20h20_69 : entry true policyS500k20h20 20 20 183493 170059 5 1593986 250000 375000 = true := by
  decide +kernel

private theorem partS500k20h20_70 : entry true policyS500k20h20 20 20 170059 149856 5 1490366 250000 375000 = true := by
  decide +kernel

private theorem partS500k20h20_71 : entry true policyS500k20h20 20 20 149856 126042 5 1309796 250000 375000 = true := by
  decide +kernel

private theorem partS500k20h20_72 : entry true policyS500k20h20 20 20 126042 89725 5 1021404 250000 375000 = true := by
  decide +kernel

private theorem chainS500k20h20_73 : ChainAt true policyS500k20h20 20 20 89725 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 89725) < 250000)

private theorem chainS500k20h20_71 : ChainAt true policyS500k20h20 20 20 149856 250000 375000 :=
  ChainAt.cons partS500k20h20_71 (ChainAt.cons partS500k20h20_72 (chainS500k20h20_73))

private theorem partS500k20h20_74 : entry true policyS500k20h20 20 20 217865 204074 5 1778886 375000 500000 = true := by
  decide +kernel

private theorem partS500k20h20_75 : entry true policyS500k20h20 20 20 204074 187927 5 1664772 375000 500000 = true := by
  decide +kernel

private theorem partS500k20h20_76 : entry true policyS500k20h20 20 20 187927 165122 5 1509542 375000 500000 = true := by
  decide +kernel

private theorem partS500k20h20_77 : entry true policyS500k20h20 20 20 165122 129601 5 1207164 375000 500000 = true := by
  decide +kernel

private theorem chainS500k20h20_78 : ChainAt true policyS500k20h20 20 20 129601 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 129601) < 375000)

private theorem chainS500k20h20_64 : ChainAt true policyS500k20h20 20 20 217865 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS500k20h20_65 (ChainAt.cons partS500k20h20_66 (ChainAt.cons partS500k20h20_67 (ChainAt.cons partS500k20h20_68 (ChainAt.cons partS500k20h20_69 (ChainAt.cons partS500k20h20_70 (chainS500k20h20_71))))))) (ChainAt.cons partS500k20h20_74 (ChainAt.cons partS500k20h20_75 (ChainAt.cons partS500k20h20_76 (ChainAt.cons partS500k20h20_77 (chainS500k20h20_78)))))

private theorem chainS500k20h20_2 : ChainAt true policyS500k20h20 20 20 250930 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k20h20_3 (chainS500k20h20_4)) (ChainAt.cons partS500k20h20_61 (ChainAt.cons partS500k20h20_62 (ChainAt.cons partS500k20h20_63 (chainS500k20h20_64))))

private theorem partS500k20h20_79 : entry true policyS500k20h20 20 20 254000 234616 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partS500k20h20_80 : entry true policyS500k20h20 20 20 234616 213869 5 1873250 500000 1000000 = true := by
  decide +kernel

private theorem partS500k20h20_81 : entry true policyS500k20h20 20 20 213869 186293 5 1654542 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k20h20_82 : ChainAt true policyS500k20h20 20 20 186293 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 186293) < 500000)

private theorem chainS500k20h20_0 : ChainAt true policyS500k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k20h20_1 (chainS500k20h20_2)) (ChainAt.cons partS500k20h20_79 (ChainAt.cons partS500k20h20_80 (ChainAt.cons partS500k20h20_81 (chainS500k20h20_82))))

private theorem coverS500k20h20 : Covers true policyS500k20h20 20 20 :=
  chainS500k20h20_0

theorem rangeS500k20h20 : Section true 500 574 20 20 :=
  section_of (N:=500) (M:=574) (k:=20) (H:=20) (p:=14554) (u:=105466) (P:=49896) coverS500k20h20 tollS500k20h20 gainS500k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
