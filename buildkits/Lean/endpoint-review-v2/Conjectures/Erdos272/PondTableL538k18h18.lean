module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 538 to 574, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL538k18h18 : Mid.Policy := ⟨538, 574, 37, 18, 11617, 103527, false⟩

private theorem gainL538k18h18 : WorstPoint.Gram.checkGain true 17 41694 538 37 = true := by
  decide +kernel

private theorem tollL538k18h18 : WorstPoint.crestToll policyL538k18h18 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL538k18h18_1 : entry false policyL538k18h18 18 18 254000 235370 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL538k18h18_2 : entry false policyL538k18h18 18 18 235370 230071 4 1945599 0 500000 = true := by
  decide +kernel

private theorem partL538k18h18_3 : entry false policyL538k18h18 18 18 230071 224837 4 1923631 0 500000 = true := by
  decide +kernel

private theorem partL538k18h18_4 : entry false policyL538k18h18 18 18 224837 222511 4 1901681 0 500000 = true := by
  decide +kernel

private theorem partL538k18h18_6 : entry false policyL538k18h18 18 18 222511 208429 4 1891845 0 250000 = true := by
  decide +kernel

private theorem partL538k18h18_7 : entry false policyL538k18h18 18 18 208429 201828 4 1831163 0 250000 = true := by
  decide +kernel

private theorem partL538k18h18_8 : entry false policyL538k18h18 18 18 201828 197169 4 1802013 0 250000 = true := by
  decide +kernel

private theorem partL538k18h18_9 : entry false policyL538k18h18 18 18 197169 194948 4 1781151 0 250000 = true := by
  decide +kernel

private theorem partL538k18h18_10 : entry false policyL538k18h18 18 18 194948 193398 5 1771119 0 250000 = true := by
  decide +kernel

private theorem partL538k18h18_12 : entry false policyL538k18h18 18 18 193398 181926 5 1764083 0 125000 = true := by
  decide +kernel

private theorem partL538k18h18_13 : entry false policyL538k18h18 18 18 181926 173038 4 1711113 0 125000 = true := by
  decide +kernel

private theorem partL538k18h18_14 : entry false policyL538k18h18 18 18 173038 166296 4 1668915 0 125000 = true := by
  decide +kernel

private theorem partL538k18h18_15 : entry false policyL538k18h18 18 18 166296 161327 4 1636179 0 125000 = true := by
  decide +kernel

private theorem partL538k18h18_16 : entry false policyL538k18h18 18 18 161327 157219 5 1611623 0 125000 = true := by
  decide +kernel

private theorem partL538k18h18_17 : entry false policyL538k18h18 18 18 157219 154204 5 1591037 0 125000 = true := by
  decide +kernel

private theorem partL538k18h18_18 : entry false policyL538k18h18 18 18 154204 151660 5 1575755 0 125000 = true := by
  decide +kernel

private theorem partL538k18h18_19 : entry false policyL538k18h18 18 18 151660 150053 5 1562743 0 125000 = true := by
  decide +kernel

private theorem partL538k18h18_21 : entry false policyL538k18h18 18 18 150053 139656 5 1554469 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_22 : entry false policyL538k18h18 18 18 139656 131160 5 1499825 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_23 : entry false policyL538k18h18 18 18 131160 124883 5 1453643 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_24 : entry false policyL538k18h18 18 18 124883 118969 5 1418553 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_25 : entry false policyL538k18h18 18 18 118969 112582 5 1384677 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_26 : entry false policyL538k18h18 18 18 112582 106875 5 1347131 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_27 : entry false policyL538k18h18 18 18 106875 102133 5 1312671 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_28 : entry false policyL538k18h18 18 18 102133 95984 5 583099866430 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_29 : entry false policyL538k18h18 18 18 95984 87655 5 606843851094 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_30 : entry false policyL538k18h18 18 18 87655 76645 5 639449828712 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_31 : entry false policyL538k18h18 18 18 76645 62568 5 683373795766 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_32 : entry false policyL538k18h18 18 18 62568 45072 5 740993746536 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_33 : entry false policyL538k18h18 18 18 45072 20717 5 854208 0 62500 = true := by
  decide +kernel

private theorem partL538k18h18_34 : entry false policyL538k18h18 18 18 20717 0 3 580738 0 62500 = true := by
  decide +kernel

private theorem chainL538k18h18_27 : ChainAt false policyL538k18h18 18 18 106875 0 62500 :=
  ChainAt.cons partL538k18h18_27 (ChainAt.cons partL538k18h18_28 (ChainAt.cons partL538k18h18_29 (ChainAt.cons partL538k18h18_30 (ChainAt.cons partL538k18h18_31 (ChainAt.cons partL538k18h18_32 (ChainAt.cons partL538k18h18_33 (ChainAt.endAt partL538k18h18_34)))))))

private theorem partL538k18h18_35 : entry false policyL538k18h18 18 18 150053 136133 5 1514369 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_36 : entry false policyL538k18h18 18 18 136133 122527 5 1431445 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_37 : entry false policyL538k18h18 18 18 122527 111541 5 1344933 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_38 : entry false policyL538k18h18 18 18 111541 103152 5 1270301 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_39 : entry false policyL538k18h18 18 18 103152 96815 5 1209843 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_40 : entry false policyL538k18h18 18 18 96815 91563 5 372735534562 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_41 : entry false policyL538k18h18 18 18 91563 84883 5 392577512846 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_42 : entry false policyL538k18h18 18 18 84883 76367 5 418091482838 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_43 : entry false policyL538k18h18 18 18 76367 66207 5 451075439852 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_44 : entry false policyL538k18h18 18 18 66207 52201 5 888248 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_45 : entry false policyL538k18h18 18 18 52201 30651 5 722320 62500 125000 = true := by
  decide +kernel

private theorem partL538k18h18_46 : entry false policyL538k18h18 18 18 30651 0 4 688710896434 62500 125000 = true := by
  decide +kernel

private theorem chainL538k18h18_41 : ChainAt false policyL538k18h18 18 18 91563 62500 125000 :=
  ChainAt.cons partL538k18h18_41 (ChainAt.cons partL538k18h18_42 (ChainAt.cons partL538k18h18_43 (ChainAt.cons partL538k18h18_44 (ChainAt.cons partL538k18h18_45 (ChainAt.endAt partL538k18h18_46)))))

private theorem chainL538k18h18_20 : ChainAt false policyL538k18h18 18 18 150053 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL538k18h18_21 (ChainAt.cons partL538k18h18_22 (ChainAt.cons partL538k18h18_23 (ChainAt.cons partL538k18h18_24 (ChainAt.cons partL538k18h18_25 (ChainAt.cons partL538k18h18_26 (chainL538k18h18_27))))))) (ChainAt.cons partL538k18h18_35 (ChainAt.cons partL538k18h18_36 (ChainAt.cons partL538k18h18_37 (ChainAt.cons partL538k18h18_38 (ChainAt.cons partL538k18h18_39 (ChainAt.cons partL538k18h18_40 (chainL538k18h18_41)))))))

private theorem chainL538k18h18_13 : ChainAt false policyL538k18h18 18 18 181926 0 125000 :=
  ChainAt.cons partL538k18h18_13 (ChainAt.cons partL538k18h18_14 (ChainAt.cons partL538k18h18_15 (ChainAt.cons partL538k18h18_16 (ChainAt.cons partL538k18h18_17 (ChainAt.cons partL538k18h18_18 (ChainAt.cons partL538k18h18_19 (chainL538k18h18_20)))))))

private theorem partL538k18h18_47 : entry false policyL538k18h18 18 18 193398 176661 5 1723629 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_48 : entry false policyL538k18h18 18 18 176661 163834 5 1629439 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_49 : entry false policyL538k18h18 18 18 163834 153412 5 1552633 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_50 : entry false policyL538k18h18 18 18 153412 143813 5 1486705 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_51 : entry false policyL538k18h18 18 18 143813 132684 5 1422695 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_52 : entry false policyL538k18h18 18 18 132684 123766 5 1343783 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_53 : entry false policyL538k18h18 18 18 123766 116532 5 1276157 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_54 : entry false policyL538k18h18 18 18 116532 110374 5 1217817 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_55 : entry false policyL538k18h18 18 18 110374 105867 5 1165213 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_56 : entry false policyL538k18h18 18 18 105867 101762 5 1124699 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_57 : entry false policyL538k18h18 18 18 101762 98108 5 1086081 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_58 : entry false policyL538k18h18 18 18 98108 94515 5 1050129 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_59 : entry false policyL538k18h18 18 18 94515 91452 5 1013119 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_60 : entry false policyL538k18h18 18 18 91452 88507 5 980075 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_61 : entry false policyL538k18h18 18 18 88507 84483 5 946818 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_62 : entry false policyL538k18h18 18 18 84483 77580 5 898606 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_63 : entry false policyL538k18h18 18 18 77580 66208 5 806164 125000 250000 = true := by
  decide +kernel

private theorem partL538k18h18_64 : entry false policyL538k18h18 18 18 66208 45736 5 262756866796 125000 250000 = true := by
  decide +kernel

private theorem chainL538k18h18_65 : ChainAt false policyL538k18h18 18 18 45736 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 45736) < 125000)

private theorem chainL538k18h18_62 : ChainAt false policyL538k18h18 18 18 84483 125000 250000 :=
  ChainAt.cons partL538k18h18_62 (ChainAt.cons partL538k18h18_63 (ChainAt.cons partL538k18h18_64 (chainL538k18h18_65)))

private theorem chainL538k18h18_48 : ChainAt false policyL538k18h18 18 18 176661 125000 250000 :=
  ChainAt.cons partL538k18h18_48 (ChainAt.cons partL538k18h18_49 (ChainAt.cons partL538k18h18_50 (ChainAt.cons partL538k18h18_51 (ChainAt.cons partL538k18h18_52 (ChainAt.cons partL538k18h18_53 (ChainAt.cons partL538k18h18_54 (ChainAt.cons partL538k18h18_55 (ChainAt.cons partL538k18h18_56 (ChainAt.cons partL538k18h18_57 (ChainAt.cons partL538k18h18_58 (ChainAt.cons partL538k18h18_59 (ChainAt.cons partL538k18h18_60 (ChainAt.cons partL538k18h18_61 (chainL538k18h18_62))))))))))))))

private theorem chainL538k18h18_11 : ChainAt false policyL538k18h18 18 18 193398 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL538k18h18_12 (chainL538k18h18_13)) (ChainAt.cons partL538k18h18_47 (chainL538k18h18_48))

private theorem partL538k18h18_66 : entry false policyL538k18h18 18 18 222511 198293 5 1850429 250000 500000 = true := by
  decide +kernel

private theorem partL538k18h18_67 : entry false policyL538k18h18 18 18 198293 184082 5 1697767 250000 500000 = true := by
  decide +kernel

private theorem partL538k18h18_68 : entry false policyL538k18h18 18 18 184082 171641 5 1598305 250000 500000 = true := by
  decide +kernel

private theorem partL538k18h18_69 : entry false policyL538k18h18 18 18 171641 153922 5 1503129 250000 500000 = true := by
  decide +kernel

private theorem partL538k18h18_70 : entry false policyL538k18h18 18 18 153922 134898 5 1349249 250000 500000 = true := by
  decide +kernel

private theorem partL538k18h18_71 : entry false policyL538k18h18 18 18 134898 113893 5 1144039 250000 500000 = true := by
  decide +kernel

private theorem partL538k18h18_72 : entry false policyL538k18h18 18 18 113893 88175 5 773867 250000 500000 = true := by
  decide +kernel

private theorem chainL538k18h18_73 : ChainAt false policyL538k18h18 18 18 88175 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 88175) < 250000)

private theorem chainL538k18h18_5 : ChainAt false policyL538k18h18 18 18 222511 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL538k18h18_6 (ChainAt.cons partL538k18h18_7 (ChainAt.cons partL538k18h18_8 (ChainAt.cons partL538k18h18_9 (ChainAt.cons partL538k18h18_10 (chainL538k18h18_11)))))) (ChainAt.cons partL538k18h18_66 (ChainAt.cons partL538k18h18_67 (ChainAt.cons partL538k18h18_68 (ChainAt.cons partL538k18h18_69 (ChainAt.cons partL538k18h18_70 (ChainAt.cons partL538k18h18_71 (ChainAt.cons partL538k18h18_72 (chainL538k18h18_73))))))))

private theorem partL538k18h18_74 : entry false policyL538k18h18 18 18 254000 215640 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL538k18h18_75 : entry false policyL538k18h18 18 18 215640 169973 5 1676001 500000 1000000 = true := by
  decide +kernel

private theorem chainL538k18h18_76 : ChainAt false policyL538k18h18 18 18 169973 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 169973) < 500000)

private theorem chainL538k18h18_0 : ChainAt false policyL538k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL538k18h18_1 (ChainAt.cons partL538k18h18_2 (ChainAt.cons partL538k18h18_3 (ChainAt.cons partL538k18h18_4 (chainL538k18h18_5))))) (ChainAt.cons partL538k18h18_74 (ChainAt.cons partL538k18h18_75 (chainL538k18h18_76)))

private theorem coverL538k18h18 : Covers false policyL538k18h18 18 18 :=
  chainL538k18h18_0

theorem rangeL538k18h18 : Section 538 574 18 18 :=
  section_of (N:=538) (M:=574) (k:=18) (H:=18) (p:=11617) (u:=103527) (P:=41694) coverL538k18h18 tollL538k18h18 gainL538k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
