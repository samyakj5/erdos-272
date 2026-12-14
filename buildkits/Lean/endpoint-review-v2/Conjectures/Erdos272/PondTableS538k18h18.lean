module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS538k18h18 : Mid.Policy := ⟨538, 574, 37, 18, 12195, 103093, false⟩

private theorem gainS538k18h18 : WorstPoint.Gram.checkGain true 18 44446 538 37 = true := by
  decide +kernel

private theorem tollS538k18h18 : WorstPoint.crestToll policyS538k18h18 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS538k18h18_1 : entry true policyS538k18h18 18 18 254000 229364 5 1999 0 500000 = true := by
  decide +kernel

private theorem partS538k18h18_2 : entry true policyS538k18h18 18 18 229364 218080 5 1920681 0 500000 = true := by
  decide +kernel

private theorem partS538k18h18_3 : entry true policyS538k18h18 18 18 218080 213363 5 1872963 0 500000 = true := by
  decide +kernel

private theorem partS538k18h18_4 : entry true policyS538k18h18 18 18 213363 211891 5 1852651 0 500000 = true := by
  decide +kernel

private theorem partS538k18h18_6 : entry true policyS538k18h18 18 18 211891 196880 5 1846267 0 250000 = true := by
  decide +kernel

private theorem partS538k18h18_7 : entry true policyS538k18h18 18 18 196880 190683 5 1779849 0 250000 = true := by
  decide +kernel

private theorem partS538k18h18_8 : entry true policyS538k18h18 18 18 190683 184642 5 1751693 0 250000 = true := by
  decide +kernel

private theorem partS538k18h18_9 : entry true policyS538k18h18 18 18 184642 177589 5 1723801 0 250000 = true := by
  decide +kernel

private theorem partS538k18h18_10 : entry true policyS538k18h18 18 18 177589 173380 5 1690655 0 250000 = true := by
  decide +kernel

private theorem partS538k18h18_11 : entry true policyS538k18h18 18 18 173380 170625 5 1670559 0 250000 = true := by
  decide +kernel

private theorem partS538k18h18_12 : entry true policyS538k18h18 18 18 170625 168536 5 1657273 0 250000 = true := by
  decide +kernel

private theorem partS538k18h18_14 : entry true policyS538k18h18 18 18 168536 157512 5 1647127 0 125000 = true := by
  decide +kernel

private theorem partS538k18h18_15 : entry true policyS538k18h18 18 18 157512 149291 5 1592513 0 125000 = true := by
  decide +kernel

private theorem partS538k18h18_16 : entry true policyS538k18h18 18 18 149291 142529 5 1550529 0 125000 = true := by
  decide +kernel

private theorem partS538k18h18_17 : entry true policyS538k18h18 18 18 142529 138038 5 1515123 0 125000 = true := by
  decide +kernel

private theorem partS538k18h18_18 : entry true policyS538k18h18 18 18 138038 135052 5 1491141 0 125000 = true := by
  decide +kernel

private theorem partS538k18h18_19 : entry true policyS538k18h18 18 18 135052 133171 5 1474979 0 125000 = true := by
  decide +kernel

private theorem partS538k18h18_21 : entry true policyS538k18h18 18 18 133171 123447 5 1464707 0 62500 = true := by
  decide +kernel

private theorem partS538k18h18_22 : entry true policyS538k18h18 18 18 123447 111924 5 492151902552 0 62500 = true := by
  decide +kernel

private theorem partS538k18h18_23 : entry true policyS538k18h18 18 18 111924 94668 5 534965878166 0 62500 = true := by
  decide +kernel

private theorem partS538k18h18_24 : entry true policyS538k18h18 18 18 94668 72387 5 600739836466 0 62500 = true := by
  decide +kernel

private theorem partS538k18h18_25 : entry true policyS538k18h18 18 18 72387 46103 5 688899770092 0 62500 = true := by
  decide +kernel

private theorem partS538k18h18_26 : entry true policyS538k18h18 18 18 46103 13869 5 863866 0 62500 = true := by
  decide +kernel

private theorem partS538k18h18_27 : entry true policyS538k18h18 18 18 13869 0 2 476068 0 62500 = true := by
  decide +kernel

private theorem partS538k18h18_28 : entry true policyS538k18h18 18 18 133171 116954 5 1413107 62500 125000 = true := by
  decide +kernel

private theorem partS538k18h18_29 : entry true policyS538k18h18 18 18 116954 102225 5 287823595486 62500 125000 = true := by
  decide +kernel

private theorem partS538k18h18_30 : entry true policyS538k18h18 18 18 102225 84097 5 341747544698 62500 125000 = true := by
  decide +kernel

private theorem partS538k18h18_31 : entry true policyS538k18h18 18 18 84097 62859 5 410021468018 62500 125000 = true := by
  decide +kernel

private theorem partS538k18h18_32 : entry true policyS538k18h18 18 18 62859 36946 5 852060 62500 125000 = true := by
  decide +kernel

private theorem partS538k18h18_33 : entry true policyS538k18h18 18 18 36946 0 4 456744 62500 125000 = true := by
  decide +kernel

private theorem chainS538k18h18_20 : ChainAt true policyS538k18h18 18 18 133171 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS538k18h18_21 (ChainAt.cons partS538k18h18_22 (ChainAt.cons partS538k18h18_23 (ChainAt.cons partS538k18h18_24 (ChainAt.cons partS538k18h18_25 (ChainAt.cons partS538k18h18_26 (ChainAt.endAt partS538k18h18_27))))))) (ChainAt.cons partS538k18h18_28 (ChainAt.cons partS538k18h18_29 (ChainAt.cons partS538k18h18_30 (ChainAt.cons partS538k18h18_31 (ChainAt.cons partS538k18h18_32 (ChainAt.endAt partS538k18h18_33))))))

private theorem partS538k18h18_34 : entry true policyS538k18h18 18 18 168536 151751 5 1581303 125000 250000 = true := by
  decide +kernel

private theorem partS538k18h18_35 : entry true policyS538k18h18 18 18 151751 136385 5 1475869 125000 250000 = true := by
  decide +kernel

private theorem partS538k18h18_36 : entry true policyS538k18h18 18 18 136385 122928 5 1370645 125000 250000 = true := by
  decide +kernel

private theorem partS538k18h18_37 : entry true policyS538k18h18 18 18 122928 113319 5 1269569 125000 250000 = true := by
  decide +kernel

private theorem partS538k18h18_38 : entry true policyS538k18h18 18 18 113319 106334 5 1190739 125000 250000 = true := by
  decide +kernel

private theorem partS538k18h18_39 : entry true policyS538k18h18 18 18 106334 97436 5 1128982 125000 250000 = true := by
  decide +kernel

private theorem partS538k18h18_40 : entry true policyS538k18h18 18 18 97436 84093 5 1043338 125000 250000 = true := by
  decide +kernel

private theorem partS538k18h18_41 : entry true policyS538k18h18 18 18 84093 64119 5 893740 125000 250000 = true := by
  decide +kernel

private theorem partS538k18h18_42 : entry true policyS538k18h18 18 18 64119 31129 5 259664811994 125000 250000 = true := by
  decide +kernel

private theorem chainS538k18h18_43 : ChainAt true policyS538k18h18 18 18 31129 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 31129) < 125000)

private theorem chainS538k18h18_13 : ChainAt true policyS538k18h18 18 18 168536 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS538k18h18_14 (ChainAt.cons partS538k18h18_15 (ChainAt.cons partS538k18h18_16 (ChainAt.cons partS538k18h18_17 (ChainAt.cons partS538k18h18_18 (ChainAt.cons partS538k18h18_19 (chainS538k18h18_20))))))) (ChainAt.cons partS538k18h18_34 (ChainAt.cons partS538k18h18_35 (ChainAt.cons partS538k18h18_36 (ChainAt.cons partS538k18h18_37 (ChainAt.cons partS538k18h18_38 (ChainAt.cons partS538k18h18_39 (ChainAt.cons partS538k18h18_40 (ChainAt.cons partS538k18h18_41 (ChainAt.cons partS538k18h18_42 (chainS538k18h18_43))))))))))

private theorem partS538k18h18_44 : entry true policyS538k18h18 18 18 211891 188975 5 1785727 250000 500000 = true := by
  decide +kernel

private theorem partS538k18h18_45 : entry true policyS538k18h18 18 18 188975 173247 5 1633541 250000 500000 = true := by
  decide +kernel

private theorem partS538k18h18_46 : entry true policyS538k18h18 18 18 173247 149922 5 1515919 250000 500000 = true := by
  decide +kernel

private theorem partS538k18h18_47 : entry true policyS538k18h18 18 18 149922 126758 5 1310453 250000 500000 = true := by
  decide +kernel

private theorem partS538k18h18_48 : entry true policyS538k18h18 18 18 126758 102603 5 1032381 250000 500000 = true := by
  decide +kernel

private theorem chainS538k18h18_49 : ChainAt true policyS538k18h18 18 18 102603 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 102603) < 250000)

private theorem chainS538k18h18_5 : ChainAt true policyS538k18h18 18 18 211891 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS538k18h18_6 (ChainAt.cons partS538k18h18_7 (ChainAt.cons partS538k18h18_8 (ChainAt.cons partS538k18h18_9 (ChainAt.cons partS538k18h18_10 (ChainAt.cons partS538k18h18_11 (ChainAt.cons partS538k18h18_12 (chainS538k18h18_13)))))))) (ChainAt.cons partS538k18h18_44 (ChainAt.cons partS538k18h18_45 (ChainAt.cons partS538k18h18_46 (ChainAt.cons partS538k18h18_47 (ChainAt.cons partS538k18h18_48 (chainS538k18h18_49))))))

private theorem partS538k18h18_50 : entry true policyS538k18h18 18 18 254000 209043 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS538k18h18_51 : entry true policyS538k18h18 18 18 209043 157713 5 1592103 500000 1000000 = true := by
  decide +kernel

private theorem chainS538k18h18_52 : ChainAt true policyS538k18h18 18 18 157713 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 157713) < 500000)

private theorem chainS538k18h18_0 : ChainAt true policyS538k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS538k18h18_1 (ChainAt.cons partS538k18h18_2 (ChainAt.cons partS538k18h18_3 (ChainAt.cons partS538k18h18_4 (chainS538k18h18_5))))) (ChainAt.cons partS538k18h18_50 (ChainAt.cons partS538k18h18_51 (chainS538k18h18_52)))

private theorem coverS538k18h18 : Covers true policyS538k18h18 18 18 :=
  chainS538k18h18_0

theorem rangeS538k18h18 : Section true 538 574 18 18 :=
  section_of (N:=538) (M:=574) (k:=18) (H:=18) (p:=12195) (u:=103093) (P:=44446) coverS538k18h18 tollS538k18h18 gainS538k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
