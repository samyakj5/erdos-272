module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 500 to 537, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL500k20h20 : Mid.Policy := ⟨500, 537, 37, 20, 13431, 107297, false⟩

private theorem gainL500k20h20 : WorstPoint.Gram.checkGain true 19 47198 500 38 = true := by
  decide +kernel

private theorem tollL500k20h20 : WorstPoint.crestToll policyL500k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL500k20h20_1 : entry false policyL500k20h20 20 20 254000 250271 5 1999 0 500000 = true := by
  decide +kernel

private theorem partL500k20h20_3 : entry false policyL500k20h20 20 20 250271 237083 5 1999 0 250000 = true := by
  decide +kernel

private theorem partL500k20h20_4 : entry false policyL500k20h20 20 20 237083 233500 5 1952649 0 250000 = true := by
  decide +kernel

private theorem partL500k20h20_6 : entry false policyL500k20h20 20 20 233500 224465 5 1937875 0 125000 = true := by
  decide +kernel

private theorem partL500k20h20_7 : entry false policyL500k20h20 20 20 224465 215793 5 1900111 0 125000 = true := by
  decide +kernel

private theorem partL500k20h20_8 : entry false policyL500k20h20 20 20 215793 212039 5 1863143 0 125000 = true := by
  decide +kernel

private theorem partL500k20h20_9 : entry false policyL500k20h20 20 20 212039 210412 5 1846909 0 125000 = true := by
  decide +kernel

private theorem partL500k20h20_10 : entry false policyL500k20h20 20 20 210412 208857 5 1839829 0 125000 = true := by
  decide +kernel

private theorem partL500k20h20_12 : entry false policyL500k20h20 20 20 208857 201110 5 1833037 0 62500 = true := by
  decide +kernel

private theorem partL500k20h20_13 : entry false policyL500k20h20 20 20 201110 193514 5 202930001740 0 62500 = true := by
  decide +kernel

private theorem partL500k20h20_14 : entry false policyL500k20h20 20 20 193514 184194 5 227717992326 0 62500 = true := by
  decide +kernel

private theorem partL500k20h20_15 : entry false policyL500k20h20 20 20 184194 170484 5 258483980196 0 62500 = true := by
  decide +kernel

private theorem partL500k20h20_16 : entry false policyL500k20h20 20 20 170484 151726 5 304465961054 0 62500 = true := by
  decide +kernel

private theorem partL500k20h20_17 : entry false policyL500k20h20 20 20 151726 127201 5 368871931952 0 62500 = true := by
  decide +kernel

private theorem partL500k20h20_18 : entry false policyL500k20h20 20 20 127201 97130 5 455905887514 0 62500 = true := by
  decide +kernel

private theorem partL500k20h20_19 : entry false policyL500k20h20 20 20 97130 57847 5 567541819168 0 62500 = true := by
  decide +kernel

private theorem partL500k20h20_20 : entry false policyL500k20h20 20 20 57847 15700 5 723009690066 0 62500 = true := by
  decide +kernel

private theorem partL500k20h20_21 : entry false policyL500k20h20 20 20 15700 0 2 506200 0 62500 = true := by
  decide +kernel

private theorem chainL500k20h20_13 : ChainAt false policyL500k20h20 20 20 201110 0 62500 :=
  ChainAt.cons partL500k20h20_13 (ChainAt.cons partL500k20h20_14 (ChainAt.cons partL500k20h20_15 (ChainAt.cons partL500k20h20_16 (ChainAt.cons partL500k20h20_17 (ChainAt.cons partL500k20h20_18 (ChainAt.cons partL500k20h20_19 (ChainAt.cons partL500k20h20_20 (ChainAt.endAt partL500k20h20_21))))))))

private theorem partL500k20h20_22 : entry false policyL500k20h20 20 20 208857 199414 5 1820367 62500 125000 = true := by
  decide +kernel

private theorem partL500k20h20_23 : entry false policyL500k20h20 20 20 199414 189624 5 1775070 62500 125000 = true := by
  decide +kernel

private theorem partL500k20h20_24 : entry false policyL500k20h20 20 20 189624 175805 5 19007745756 62500 125000 = true := by
  decide +kernel

private theorem partL500k20h20_25 : entry false policyL500k20h20 20 20 175805 157522 5 63975719918 62500 125000 = true := by
  decide +kernel

private theorem partL500k20h20_26 : entry false policyL500k20h20 20 20 157522 133798 5 124775681652 62500 125000 = true := by
  decide +kernel

private theorem partL500k20h20_27 : entry false policyL500k20h20 20 20 133798 102779 5 206071623080 62500 125000 = true := by
  decide +kernel

private theorem partL500k20h20_28 : entry false policyL500k20h20 20 20 102779 66630 5 316929524004 62500 125000 = true := by
  decide +kernel

private theorem partL500k20h20_29 : entry false policyL500k20h20 20 20 66630 27188 5 892696 62500 125000 = true := by
  decide +kernel

private theorem chainL500k20h20_30 : ChainAt false policyL500k20h20 20 20 27188 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 27188) < 62500)

private theorem chainL500k20h20_23 : ChainAt false policyL500k20h20 20 20 199414 62500 125000 :=
  ChainAt.cons partL500k20h20_23 (ChainAt.cons partL500k20h20_24 (ChainAt.cons partL500k20h20_25 (ChainAt.cons partL500k20h20_26 (ChainAt.cons partL500k20h20_27 (ChainAt.cons partL500k20h20_28 (ChainAt.cons partL500k20h20_29 (chainL500k20h20_30)))))))

private theorem chainL500k20h20_11 : ChainAt false policyL500k20h20 20 20 208857 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL500k20h20_12 (chainL500k20h20_13)) (ChainAt.cons partL500k20h20_22 (chainL500k20h20_23))

private theorem partL500k20h20_31 : entry false policyL500k20h20 20 20 233500 222053 5 1927873 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_32 : entry false policyL500k20h20 20 20 222053 211471 5 1872205 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_33 : entry false policyL500k20h20 20 20 211471 206935 5 1818983 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_34 : entry false policyL500k20h20 20 20 206935 204574 5 1795605 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_35 : entry false policyL500k20h20 20 20 204574 202973 5 1783296 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_36 : entry false policyL500k20h20 20 20 202973 201006 5 1774892 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_37 : entry false policyL500k20h20 20 20 201006 199425 5 1764502 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_38 : entry false policyL500k20h20 20 20 199425 194144 5 1756100 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_39 : entry false policyL500k20h20 20 20 194144 188296 5 1727686 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_40 : entry false policyL500k20h20 20 20 188296 181603 5 1695568 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_41 : entry false policyL500k20h20 20 20 181603 172322 5 1657908 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_42 : entry false policyL500k20h20 20 20 172322 161246 5 1603946 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_43 : entry false policyL500k20h20 20 20 161246 147978 5 1536576 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_44 : entry false policyL500k20h20 20 20 147978 128923 5 1450888 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_45 : entry false policyL500k20h20 20 20 128923 106191 5 1843317630 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_46 : entry false policyL500k20h20 20 20 106191 77046 5 1127672 125000 250000 = true := by
  decide +kernel

private theorem partL500k20h20_47 : entry false policyL500k20h20 20 20 77046 36891 5 798358 125000 250000 = true := by
  decide +kernel

private theorem chainL500k20h20_48 : ChainAt false policyL500k20h20 20 20 36891 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 36891) < 125000)

private theorem chainL500k20h20_38 : ChainAt false policyL500k20h20 20 20 199425 125000 250000 :=
  ChainAt.cons partL500k20h20_38 (ChainAt.cons partL500k20h20_39 (ChainAt.cons partL500k20h20_40 (ChainAt.cons partL500k20h20_41 (ChainAt.cons partL500k20h20_42 (ChainAt.cons partL500k20h20_43 (ChainAt.cons partL500k20h20_44 (ChainAt.cons partL500k20h20_45 (ChainAt.cons partL500k20h20_46 (ChainAt.cons partL500k20h20_47 (chainL500k20h20_48))))))))))

private theorem chainL500k20h20_5 : ChainAt false policyL500k20h20 20 20 233500 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL500k20h20_6 (ChainAt.cons partL500k20h20_7 (ChainAt.cons partL500k20h20_8 (ChainAt.cons partL500k20h20_9 (ChainAt.cons partL500k20h20_10 (chainL500k20h20_11)))))) (ChainAt.cons partL500k20h20_31 (ChainAt.cons partL500k20h20_32 (ChainAt.cons partL500k20h20_33 (ChainAt.cons partL500k20h20_34 (ChainAt.cons partL500k20h20_35 (ChainAt.cons partL500k20h20_36 (ChainAt.cons partL500k20h20_37 (chainL500k20h20_38))))))))

private theorem partL500k20h20_49 : entry false policyL500k20h20 20 20 250271 226463 5 1999 250000 500000 = true := by
  decide +kernel

private theorem partL500k20h20_50 : entry false policyL500k20h20 20 20 226463 215937 5 1873727 250000 500000 = true := by
  decide +kernel

private theorem partL500k20h20_51 : entry false policyL500k20h20 20 20 215937 213041 5 1810755 250000 500000 = true := by
  decide +kernel

private theorem partL500k20h20_53 : entry false policyL500k20h20 20 20 213041 204935 5 1792891 250000 375000 = true := by
  decide +kernel

private theorem partL500k20h20_54 : entry false policyL500k20h20 20 20 204935 195544 5 1741513 250000 375000 = true := by
  decide +kernel

private theorem partL500k20h20_55 : entry false policyL500k20h20 20 20 195544 185661 5 1679184 250000 375000 = true := by
  decide +kernel

private theorem partL500k20h20_56 : entry false policyL500k20h20 20 20 185661 174796 5 1609798 250000 375000 = true := by
  decide +kernel

private theorem partL500k20h20_57 : entry false policyL500k20h20 20 20 174796 157101 5 1528102 250000 375000 = true := by
  decide +kernel

private theorem partL500k20h20_58 : entry false policyL500k20h20 20 20 157101 136249 5 1378852 250000 375000 = true := by
  decide +kernel

private theorem partL500k20h20_59 : entry false policyL500k20h20 20 20 136249 106684 5 1160732 250000 375000 = true := by
  decide +kernel

private theorem chainL500k20h20_60 : ChainAt false policyL500k20h20 20 20 106684 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 106684) < 250000)

private theorem chainL500k20h20_59 : ChainAt false policyL500k20h20 20 20 136249 250000 375000 :=
  ChainAt.cons partL500k20h20_59 (chainL500k20h20_60)

private theorem partL500k20h20_61 : entry false policyL500k20h20 20 20 213041 194567 5 1740475 375000 500000 = true := by
  decide +kernel

private theorem partL500k20h20_62 : entry false policyL500k20h20 20 20 194567 174365 5 1576932 375000 500000 = true := by
  decide +kernel

private theorem partL500k20h20_63 : entry false policyL500k20h20 20 20 174365 145982 5 1348584 375000 500000 = true := by
  decide +kernel

private theorem chainL500k20h20_64 : ChainAt false policyL500k20h20 20 20 145982 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 145982) < 375000)

private theorem chainL500k20h20_52 : ChainAt false policyL500k20h20 20 20 213041 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL500k20h20_53 (ChainAt.cons partL500k20h20_54 (ChainAt.cons partL500k20h20_55 (ChainAt.cons partL500k20h20_56 (ChainAt.cons partL500k20h20_57 (ChainAt.cons partL500k20h20_58 (chainL500k20h20_59))))))) (ChainAt.cons partL500k20h20_61 (ChainAt.cons partL500k20h20_62 (ChainAt.cons partL500k20h20_63 (chainL500k20h20_64))))

private theorem chainL500k20h20_2 : ChainAt false policyL500k20h20 20 20 250271 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL500k20h20_3 (ChainAt.cons partL500k20h20_4 (chainL500k20h20_5))) (ChainAt.cons partL500k20h20_49 (ChainAt.cons partL500k20h20_50 (ChainAt.cons partL500k20h20_51 (chainL500k20h20_52))))

private theorem partL500k20h20_65 : entry false policyL500k20h20 20 20 254000 231386 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL500k20h20_66 : entry false policyL500k20h20 20 20 231386 206697 5 1842961 500000 1000000 = true := by
  decide +kernel

private theorem partL500k20h20_67 : entry false policyL500k20h20 20 20 206697 176683 5 1559214 500000 1000000 = true := by
  decide +kernel

private theorem chainL500k20h20_68 : ChainAt false policyL500k20h20 20 20 176683 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 176683) < 500000)

private theorem chainL500k20h20_0 : ChainAt false policyL500k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL500k20h20_1 (chainL500k20h20_2)) (ChainAt.cons partL500k20h20_65 (ChainAt.cons partL500k20h20_66 (ChainAt.cons partL500k20h20_67 (chainL500k20h20_68))))

private theorem coverL500k20h20 : Covers false policyL500k20h20 20 20 :=
  chainL500k20h20_0

theorem rangeL500k20h20 : Section 500 537 20 20 :=
  section_of (N:=500) (M:=537) (k:=20) (H:=20) (p:=13431) (u:=107297) (P:=47198) coverL500k20h20 tollL500k20h20 gainL500k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
