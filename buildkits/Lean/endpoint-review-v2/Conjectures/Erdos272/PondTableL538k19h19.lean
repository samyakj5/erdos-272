module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 538 to 574, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL538k19h19 : Mid.Policy := ⟨538, 574, 37, 19, 12195, 104726, false⟩

private theorem gainL538k19h19 : WorstPoint.Gram.checkGain true 18 44446 538 37 = true := by
  decide +kernel

private theorem tollL538k19h19 : WorstPoint.crestToll policyL538k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL538k19h19_1 : entry false policyL538k19h19 19 19 254000 235844 5 1999 0 500000 = true := by
  decide +kernel

private theorem partL538k19h19_2 : entry false policyL538k19h19 19 19 235844 230844 5 1947553 0 500000 = true := by
  decide +kernel

private theorem partL538k19h19_3 : entry false policyL538k19h19 19 19 230844 228900 5 1926851 0 500000 = true := by
  decide +kernel

private theorem partL538k19h19_4 : entry false policyL538k19h19 19 19 228900 224464 5 1918741 0 500000 = true := by
  decide +kernel

private theorem partL538k19h19_5 : entry false policyL538k19h19 19 19 224464 222565 5 1900107 0 500000 = true := by
  decide +kernel

private theorem partL538k19h19_7 : entry false policyL538k19h19 19 19 222565 208261 5 1892073 0 250000 = true := by
  decide +kernel

private theorem partL538k19h19_8 : entry false policyL538k19h19 19 19 208261 201997 5 1830427 0 250000 = true := by
  decide +kernel

private theorem partL538k19h19_9 : entry false policyL538k19h19 19 19 201997 199110 5 1802765 0 250000 = true := by
  decide +kernel

private theorem partL538k19h19_10 : entry false policyL538k19h19 19 19 199110 197532 5 1789871 0 250000 = true := by
  decide +kernel

private theorem partL538k19h19_12 : entry false policyL538k19h19 19 19 197532 186842 5 1782785 0 125000 = true := by
  decide +kernel

private theorem partL538k19h19_13 : entry false policyL538k19h19 19 19 186842 178436 5 1734011 0 125000 = true := by
  decide +kernel

private theorem partL538k19h19_14 : entry false policyL538k19h19 19 19 178436 170538 5 1694669 0 125000 = true := by
  decide +kernel

private theorem partL538k19h19_15 : entry false policyL538k19h19 19 19 170538 164715 5 1656851 0 125000 = true := by
  decide +kernel

private theorem partL538k19h19_16 : entry false policyL538k19h19 19 19 164715 161311 5 1628405 0 125000 = true := by
  decide +kernel

private theorem partL538k19h19_17 : entry false policyL538k19h19 19 19 161311 157893 5 1611543 0 125000 = true := by
  decide +kernel

private theorem partL538k19h19_18 : entry false policyL538k19h19 19 19 157893 155850 5 1594433 0 125000 = true := by
  decide +kernel

private theorem partL538k19h19_19 : entry false policyL538k19h19 19 19 155850 154318 5 1584115 0 125000 = true := by
  decide +kernel

private theorem partL538k19h19_21 : entry false policyL538k19h19 19 19 154318 144329 5 1576335 0 62500 = true := by
  decide +kernel

private theorem partL538k19h19_22 : entry false policyL538k19h19 19 19 144329 137620 5 1524629 0 62500 = true := by
  decide +kernel

private theorem partL538k19h19_23 : entry false policyL538k19h19 19 19 137620 130082 5 440619929506 0 62500 = true := by
  decide +kernel

private theorem partL538k19h19_24 : entry false policyL538k19h19 19 19 130082 120424 5 467875915550 0 62500 = true := by
  decide +kernel

private theorem partL538k19h19_25 : entry false policyL538k19h19 19 19 120424 105521 5 503301896388 0 62500 = true := by
  decide +kernel

private theorem partL538k19h19_26 : entry false policyL538k19h19 19 19 105521 84571 5 559131863490 0 62500 = true := by
  decide +kernel

private theorem partL538k19h19_27 : entry false policyL538k19h19 19 19 84571 58651 5 640215808458 0 62500 = true := by
  decide +kernel

private theorem partL538k19h19_28 : entry false policyL538k19h19 19 19 58651 29135 5 745265718984 0 62500 = true := by
  decide +kernel

private theorem partL538k19h19_29 : entry false policyL538k19h19 19 19 29135 0 3 687760 0 62500 = true := by
  decide +kernel

private theorem chainL538k19h19_27 : ChainAt false policyL538k19h19 19 19 84571 0 62500 :=
  ChainAt.cons partL538k19h19_27 (ChainAt.cons partL538k19h19_28 (ChainAt.endAt partL538k19h19_29))

private theorem partL538k19h19_30 : entry false policyL538k19h19 19 19 154318 141221 5 1538801 62500 125000 = true := by
  decide +kernel

private theorem partL538k19h19_31 : entry false policyL538k19h19 19 19 141221 131785 5 1462353 62500 125000 = true := by
  decide +kernel

private theorem partL538k19h19_32 : entry false policyL538k19h19 19 19 131785 119505 5 234825639260 62500 125000 = true := by
  decide +kernel

private theorem partL538k19h19_33 : entry false policyL538k19h19 19 19 119505 103789 5 278617603484 62500 125000 = true := by
  decide +kernel

private theorem partL538k19h19_34 : entry false policyL538k19h19 19 19 103789 84223 5 335957550508 62500 125000 = true := by
  decide +kernel

private theorem partL538k19h19_35 : entry false policyL538k19h19 19 19 84223 61356 5 409539468620 62500 125000 = true := by
  decide +kernel

private theorem partL538k19h19_36 : entry false policyL538k19h19 19 19 61356 33375 5 835210 62500 125000 = true := by
  decide +kernel

private theorem partL538k19h19_37 : entry false policyL538k19h19 19 19 33375 0 4 666605019372 62500 125000 = true := by
  decide +kernel

private theorem chainL538k19h19_36 : ChainAt false policyL538k19h19 19 19 61356 62500 125000 :=
  ChainAt.cons partL538k19h19_36 (ChainAt.endAt partL538k19h19_37)

private theorem chainL538k19h19_20 : ChainAt false policyL538k19h19 19 19 154318 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL538k19h19_21 (ChainAt.cons partL538k19h19_22 (ChainAt.cons partL538k19h19_23 (ChainAt.cons partL538k19h19_24 (ChainAt.cons partL538k19h19_25 (ChainAt.cons partL538k19h19_26 (chainL538k19h19_27))))))) (ChainAt.cons partL538k19h19_30 (ChainAt.cons partL538k19h19_31 (ChainAt.cons partL538k19h19_32 (ChainAt.cons partL538k19h19_33 (ChainAt.cons partL538k19h19_34 (ChainAt.cons partL538k19h19_35 (chainL538k19h19_36)))))))

private theorem chainL538k19h19_13 : ChainAt false policyL538k19h19 19 19 186842 0 125000 :=
  ChainAt.cons partL538k19h19_13 (ChainAt.cons partL538k19h19_14 (ChainAt.cons partL538k19h19_15 (ChainAt.cons partL538k19h19_16 (ChainAt.cons partL538k19h19_17 (ChainAt.cons partL538k19h19_18 (ChainAt.cons partL538k19h19_19 (chainL538k19h19_20)))))))

private theorem partL538k19h19_38 : entry false policyL538k19h19 19 19 197532 179359 5 1745979 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_39 : entry false policyL538k19h19 19 19 179359 166456 5 1645053 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_40 : entry false policyL538k19h19 19 19 166456 156913 5 1568697 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_41 : entry false policyL538k19h19 19 19 156913 149774 5 1509239 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_42 : entry false policyL538k19h19 19 19 149774 140676 5 1462845 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_43 : entry false policyL538k19h19 19 19 140676 132231 5 1401003 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_44 : entry false policyL538k19h19 19 19 132231 126358 5 1340449 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_45 : entry false policyL538k19h19 19 19 126358 122205 5 1296265 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_46 : entry false policyL538k19h19 19 19 122205 118725 5 1263852 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_47 : entry false policyL538k19h19 19 19 118725 113700 5 1235868 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_48 : entry false policyL538k19h19 19 19 113700 106359 5 1193990 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_49 : entry false policyL538k19h19 19 19 106359 95835 5 1129212 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_50 : entry false policyL538k19h19 19 19 95835 80181 5 1026920 125000 250000 = true := by
  decide +kernel

private theorem partL538k19h19_51 : entry false policyL538k19h19 19 19 80181 56633 5 842706 125000 250000 = true := by
  decide +kernel

private theorem chainL538k19h19_52 : ChainAt false policyL538k19h19 19 19 56633 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 56633) < 125000)

private theorem chainL538k19h19_39 : ChainAt false policyL538k19h19 19 19 179359 125000 250000 :=
  ChainAt.cons partL538k19h19_39 (ChainAt.cons partL538k19h19_40 (ChainAt.cons partL538k19h19_41 (ChainAt.cons partL538k19h19_42 (ChainAt.cons partL538k19h19_43 (ChainAt.cons partL538k19h19_44 (ChainAt.cons partL538k19h19_45 (ChainAt.cons partL538k19h19_46 (ChainAt.cons partL538k19h19_47 (ChainAt.cons partL538k19h19_48 (ChainAt.cons partL538k19h19_49 (ChainAt.cons partL538k19h19_50 (ChainAt.cons partL538k19h19_51 (chainL538k19h19_52)))))))))))))

private theorem chainL538k19h19_11 : ChainAt false policyL538k19h19 19 19 197532 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL538k19h19_12 (chainL538k19h19_13)) (ChainAt.cons partL538k19h19_38 (chainL538k19h19_39))

private theorem partL538k19h19_53 : entry false policyL538k19h19 19 19 222565 198705 5 1850751 250000 500000 = true := by
  decide +kernel

private theorem partL538k19h19_54 : entry false policyL538k19h19 19 19 198705 184167 5 1700527 250000 500000 = true := by
  decide +kernel

private theorem partL538k19h19_55 : entry false policyL538k19h19 19 19 184167 172478 5 1598927 250000 500000 = true := by
  decide +kernel

private theorem partL538k19h19_56 : entry false policyL538k19h19 19 19 172478 155787 5 1509815 250000 500000 = true := by
  decide +kernel

private theorem partL538k19h19_57 : entry false policyL538k19h19 19 19 155787 138703 5 1366739 250000 500000 = true := by
  decide +kernel

private theorem partL538k19h19_58 : entry false policyL538k19h19 19 19 138703 121836 5 1190019 250000 500000 = true := by
  decide +kernel

private theorem partL538k19h19_59 : entry false policyL538k19h19 19 19 121836 103682 5 951516 250000 500000 = true := by
  decide +kernel

private theorem chainL538k19h19_60 : ChainAt false policyL538k19h19 19 19 103682 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 103682) < 250000)

private theorem chainL538k19h19_59 : ChainAt false policyL538k19h19 19 19 121836 250000 500000 :=
  ChainAt.cons partL538k19h19_59 (chainL538k19h19_60)

private theorem chainL538k19h19_6 : ChainAt false policyL538k19h19 19 19 222565 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL538k19h19_7 (ChainAt.cons partL538k19h19_8 (ChainAt.cons partL538k19h19_9 (ChainAt.cons partL538k19h19_10 (chainL538k19h19_11))))) (ChainAt.cons partL538k19h19_53 (ChainAt.cons partL538k19h19_54 (ChainAt.cons partL538k19h19_55 (ChainAt.cons partL538k19h19_56 (ChainAt.cons partL538k19h19_57 (ChainAt.cons partL538k19h19_58 (chainL538k19h19_59)))))))

private theorem partL538k19h19_61 : entry false policyL538k19h19 19 19 254000 215523 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL538k19h19_62 : entry false policyL538k19h19 19 19 215523 171339 5 1674605 500000 1000000 = true := by
  decide +kernel

private theorem chainL538k19h19_63 : ChainAt false policyL538k19h19 19 19 171339 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 171339) < 500000)

private theorem chainL538k19h19_0 : ChainAt false policyL538k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL538k19h19_1 (ChainAt.cons partL538k19h19_2 (ChainAt.cons partL538k19h19_3 (ChainAt.cons partL538k19h19_4 (ChainAt.cons partL538k19h19_5 (chainL538k19h19_6)))))) (ChainAt.cons partL538k19h19_61 (ChainAt.cons partL538k19h19_62 (chainL538k19h19_63)))

private theorem coverL538k19h19 : Covers false policyL538k19h19 19 19 :=
  chainL538k19h19_0

theorem rangeL538k19h19 : Section 538 574 19 19 :=
  section_of (N:=538) (M:=574) (k:=19) (H:=19) (p:=12195) (u:=104726) (P:=44446) coverL538k19h19 tollL538k19h19 gainL538k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
