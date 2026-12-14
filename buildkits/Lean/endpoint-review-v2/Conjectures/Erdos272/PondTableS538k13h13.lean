module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS538k13h13 : Mid.Policy := ⟨538, 574, 37, 13, 9897, 96994, false⟩

private theorem gainS538k13h13 : WorstPoint.Gram.checkGain true 13 30443 538 37 = true := by
  decide +kernel

private theorem tollS538k13h13 : WorstPoint.crestToll policyS538k13h13 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS538k13h13_0 : entry true policyS538k13h13 13 13 254000 232418 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partS538k13h13_1 : entry true policyS538k13h13 13 13 232418 214695 2 1933393 0 1000000 = true := by
  decide +kernel

private theorem partS538k13h13_2 : entry true policyS538k13h13 13 13 214695 202906 2 1858409 0 1000000 = true := by
  decide +kernel

private theorem partS538k13h13_3 : entry true policyS538k13h13 13 13 202906 196104 2 1806805 0 1000000 = true := by
  decide +kernel

private theorem partS538k13h13_4 : entry true policyS538k13h13 13 13 196104 191180 2 1776347 0 1000000 = true := by
  decide +kernel

private theorem partS538k13h13_5 : entry true policyS538k13h13 13 13 191180 188702 2 1753967 0 1000000 = true := by
  decide +kernel

private theorem partS538k13h13_6 : entry true policyS538k13h13 13 13 188702 187039 2 1742595 0 1000000 = true := by
  decide +kernel

private theorem partS538k13h13_8 : entry true policyS538k13h13 13 13 187039 174316 3 1734923 0 249080 = true := by
  decide +kernel

private theorem partS538k13h13_9 : entry true policyS538k13h13 13 13 174316 161120 3 1675049 0 249080 = true := by
  decide +kernel

private theorem partS538k13h13_10 : entry true policyS538k13h13 13 13 161120 151227 3 1610593 0 249080 = true := by
  decide +kernel

private theorem partS538k13h13_11 : entry true policyS538k13h13 13 13 151227 144643 3 1560519 0 249080 = true := by
  decide +kernel

private theorem partS538k13h13_12 : entry true policyS538k13h13 13 13 144643 139750 3 1526281 0 249080 = true := by
  decide +kernel

private theorem partS538k13h13_13 : entry true policyS538k13h13 13 13 139750 136138 3 1500329 0 249080 = true := by
  decide +kernel

private theorem partS538k13h13_14 : entry true policyS538k13h13 13 13 136138 133406 3 1480877 0 249080 = true := by
  decide +kernel

private theorem partS538k13h13_16 : entry true policyS538k13h13 13 13 133406 118174 3 1465993 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_17 : entry true policyS538k13h13 13 13 118174 99250 3 1380059 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_18 : entry true policyS538k13h13 13 13 99250 82420 4 1265161 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_19 : entry true policyS538k13h13 13 13 82420 68476 4 1153357 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_20 : entry true policyS538k13h13 13 13 68476 58482 4 1051719 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_21 : entry true policyS538k13h13 13 13 58482 51302 4 972325 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_22 : entry true policyS538k13h13 13 13 51302 45167 4 910999 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_23 : entry true policyS538k13h13 13 13 45167 39941 4 855103 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_24 : entry true policyS538k13h13 13 13 39941 35310 4 804411 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_25 : entry true policyS538k13h13 13 13 35310 31896 4 756641 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_26 : entry true policyS538k13h13 13 13 31896 28800 4 719381 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_27 : entry true policyS538k13h13 13 13 28800 25973 4 683825 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_28 : entry true policyS538k13h13 13 13 25973 23845 4 649647 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_29 : entry true policyS538k13h13 13 13 23845 21682 4 622674 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_30 : entry true policyS538k13h13 13 13 21682 16010 4 593994 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_31 : entry true policyS538k13h13 13 13 16010 578 4 511124 0 124540 = true := by
  decide +kernel

private theorem partS538k13h13_32 : entry true policyS538k13h13 13 13 578 0 2 101168 0 124540 = true := by
  decide +kernel

private theorem chainS538k13h13_27 : ChainAt true policyS538k13h13 13 13 28800 0 124540 :=
  ChainAt.cons partS538k13h13_27 (ChainAt.cons partS538k13h13_28 (ChainAt.cons partS538k13h13_29 (ChainAt.cons partS538k13h13_30 (ChainAt.cons partS538k13h13_31 (ChainAt.endAt partS538k13h13_32)))))

private theorem partS538k13h13_33 : entry true policyS538k13h13 13 13 133406 104126 3 1349627 124540 249080 = true := by
  decide +kernel

private theorem partS538k13h13_34 : entry true policyS538k13h13 13 13 104126 80415 4 1109499 124540 249080 = true := by
  decide +kernel

private theorem partS538k13h13_35 : entry true policyS538k13h13 13 13 80415 53714 4 847681 124540 249080 = true := by
  decide +kernel

private theorem chainS538k13h13_36 : ChainAt true policyS538k13h13 13 13 53714 124540 249080 :=
  ChainAt.close (by decide +kernel : min 249080 (Maple.exteriorCost 53714) < 124540)

private theorem chainS538k13h13_15 : ChainAt true policyS538k13h13 13 13 133406 0 249080 :=
  ChainAt.split (mid:=124540) (ChainAt.cons partS538k13h13_16 (ChainAt.cons partS538k13h13_17 (ChainAt.cons partS538k13h13_18 (ChainAt.cons partS538k13h13_19 (ChainAt.cons partS538k13h13_20 (ChainAt.cons partS538k13h13_21 (ChainAt.cons partS538k13h13_22 (ChainAt.cons partS538k13h13_23 (ChainAt.cons partS538k13h13_24 (ChainAt.cons partS538k13h13_25 (ChainAt.cons partS538k13h13_26 (chainS538k13h13_27)))))))))))) (ChainAt.cons partS538k13h13_33 (ChainAt.cons partS538k13h13_34 (ChainAt.cons partS538k13h13_35 (chainS538k13h13_36))))

private theorem chainS538k13h13_13 : ChainAt true policyS538k13h13 13 13 139750 0 249080 :=
  ChainAt.cons partS538k13h13_13 (ChainAt.cons partS538k13h13_14 (chainS538k13h13_15))

private theorem partS538k13h13_37 : entry true policyS538k13h13 13 13 187039 163941 3 1620367 249080 1000000 = true := by
  decide +kernel

private theorem partS538k13h13_38 : entry true policyS538k13h13 13 13 163941 127020 3 1440487 249080 1000000 = true := by
  decide +kernel

private theorem partS538k13h13_39 : entry true policyS538k13h13 13 13 127020 87555 4 1039673 249080 1000000 = true := by
  decide +kernel

private theorem chainS538k13h13_40 : ChainAt true policyS538k13h13 13 13 87555 249080 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 87555) < 249080)

private theorem chainS538k13h13_7 : ChainAt true policyS538k13h13 13 13 187039 0 1000000 :=
  ChainAt.split (mid:=249080) (ChainAt.cons partS538k13h13_8 (ChainAt.cons partS538k13h13_9 (ChainAt.cons partS538k13h13_10 (ChainAt.cons partS538k13h13_11 (ChainAt.cons partS538k13h13_12 (chainS538k13h13_13)))))) (ChainAt.cons partS538k13h13_37 (ChainAt.cons partS538k13h13_38 (ChainAt.cons partS538k13h13_39 (chainS538k13h13_40))))

private theorem coverS538k13h13 : Covers true policyS538k13h13 13 13 :=
  ChainAt.cons partS538k13h13_0 (ChainAt.cons partS538k13h13_1 (ChainAt.cons partS538k13h13_2 (ChainAt.cons partS538k13h13_3 (ChainAt.cons partS538k13h13_4 (ChainAt.cons partS538k13h13_5 (ChainAt.cons partS538k13h13_6 (chainS538k13h13_7)))))))

theorem rangeS538k13h13 : Section true 538 574 13 13 :=
  section_of (N:=538) (M:=574) (k:=13) (H:=13) (p:=9897) (u:=96994) (P:=30443) coverS538k13h13 tollS538k13h13 gainS538k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
