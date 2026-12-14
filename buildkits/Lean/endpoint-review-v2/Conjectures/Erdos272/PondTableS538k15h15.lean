module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 538 to 574, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS538k15h15 : Mid.Policy := ⟨538, 574, 37, 15, 10843, 99465, false⟩

private theorem gainS538k15h15 : WorstPoint.Gram.checkGain true 15 36117 538 37 = true := by
  decide +kernel

private theorem tollS538k15h15 : WorstPoint.crestToll policyS538k15h15 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS538k15h15_0 : entry true policyS538k15h15 15 15 254000 249304 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_1 : entry true policyS538k15h15 15 15 249304 246206 3 1999 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_2 : entry true policyS538k15h15 15 15 246206 241988 3 1989767 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_3 : entry true policyS538k15h15 15 15 241988 237114 3 1972693 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_4 : entry true policyS538k15h15 15 15 237114 231074 3 1952777 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_5 : entry true policyS538k15h15 15 15 231074 226171 3 1927809 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_6 : entry true policyS538k15h15 15 15 226171 221479 3 1907299 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_7 : entry true policyS538k15h15 15 15 221479 217710 3 1887465 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_8 : entry true policyS538k15h15 15 15 217710 215372 3 1871379 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_9 : entry true policyS538k15h15 15 15 215372 213129 3 1861329 0 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_11 : entry true policyS538k15h15 15 15 213129 195927 3 1851637 0 307982 = true := by
  decide +kernel

private theorem partS538k15h15_12 : entry true policyS538k15h15 15 15 195927 185747 4 1775547 0 307982 = true := by
  decide +kernel

private theorem partS538k15h15_13 : entry true policyS538k15h15 15 15 185747 180590 4 1728937 0 307982 = true := by
  decide +kernel

private theorem partS538k15h15_14 : entry true policyS538k15h15 15 15 180590 173119 4 1704837 0 307982 = true := by
  decide +kernel

private theorem partS538k15h15_15 : entry true policyS538k15h15 15 15 173119 167635 4 1669305 0 307982 = true := by
  decide +kernel

private theorem partS538k15h15_16 : entry true policyS538k15h15 15 15 167635 163566 4 1642733 0 307982 = true := by
  decide +kernel

private theorem partS538k15h15_17 : entry true policyS538k15h15 15 15 163566 161357 4 1622733 0 307982 = true := by
  decide +kernel

private theorem partS538k15h15_18 : entry true policyS538k15h15 15 15 161357 159370 4 1611773 0 307982 = true := by
  decide +kernel

private theorem partS538k15h15_20 : entry true policyS538k15h15 15 15 159370 146360 4 1601849 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_21 : entry true policyS538k15h15 15 15 146360 136221 4 1535283 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_22 : entry true policyS538k15h15 15 15 136221 128568 4 1481327 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_23 : entry true policyS538k15h15 15 15 128568 122865 4 1439257 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_24 : entry true policyS538k15h15 15 15 122865 111394 4 1407087 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_25 : entry true policyS538k15h15 15 15 111394 99015 4 1340031 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_26 : entry true policyS538k15h15 15 15 99015 90106 4 1263667 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_27 : entry true policyS538k15h15 15 15 90106 84723 4 1205709 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_28 : entry true policyS538k15h15 15 15 84723 81260 4 1169291 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_29 : entry true policyS538k15h15 15 15 81260 79305 4 1145247 0 153991 = true := by
  decide +kernel

private theorem partS538k15h15_31 : entry true policyS538k15h15 15 15 79305 68863 5 1131447 0 76995 = true := by
  decide +kernel

private theorem partS538k15h15_32 : entry true policyS538k15h15 15 15 68863 61276 5 1054673 0 76995 = true := by
  decide +kernel

private theorem partS538k15h15_33 : entry true policyS538k15h15 15 15 61276 55468 5 995161 0 76995 = true := by
  decide +kernel

private theorem partS538k15h15_34 : entry true policyS538k15h15 15 15 55468 51639 5 947067 0 76995 = true := by
  decide +kernel

private theorem partS538k15h15_35 : entry true policyS538k15h15 15 15 51639 49169 5 913971 0 76995 = true := by
  decide +kernel

private theorem partS538k15h15_36 : entry true policyS538k15h15 15 15 49169 47675 5 891965 0 76995 = true := by
  decide +kernel

private theorem partS538k15h15_38 : entry true policyS538k15h15 15 15 47675 42780 5 820587698972 0 38497 = true := by
  decide +kernel

private theorem partS538k15h15_39 : entry true policyS538k15h15 15 15 42780 35252 4 890097722430 0 38497 = true := by
  decide +kernel

private theorem partS538k15h15_40 : entry true policyS538k15h15 15 15 35252 21646 4 756022 0 38497 = true := by
  decide +kernel

private theorem partS538k15h15_41 : entry true policyS538k15h15 15 15 21646 0 3 593504 0 38497 = true := by
  decide +kernel

private theorem partS538k15h15_42 : entry true policyS538k15h15 15 15 47675 40823 5 760783 38497 76995 = true := by
  decide +kernel

private theorem partS538k15h15_43 : entry true policyS538k15h15 15 15 40823 30644 4 674548 38497 76995 = true := by
  decide +kernel

private theorem partS538k15h15_44 : entry true policyS538k15h15 15 15 30644 9290 4 515880 38497 76995 = true := by
  decide +kernel

private theorem chainS538k15h15_45 : ChainAt true policyS538k15h15 15 15 9290 38497 76995 :=
  ChainAt.close (by decide +kernel : min 76995 (Maple.exteriorCost 9290) < 38497)

private theorem chainS538k15h15_37 : ChainAt true policyS538k15h15 15 15 47675 0 76995 :=
  ChainAt.split (mid:=38497) (ChainAt.cons partS538k15h15_38 (ChainAt.cons partS538k15h15_39 (ChainAt.cons partS538k15h15_40 (ChainAt.endAt partS538k15h15_41)))) (ChainAt.cons partS538k15h15_42 (ChainAt.cons partS538k15h15_43 (ChainAt.cons partS538k15h15_44 (chainS538k15h15_45))))

private theorem partS538k15h15_46 : entry true policyS538k15h15 15 15 79305 65832 5 981569 76995 153991 = true := by
  decide +kernel

private theorem partS538k15h15_47 : entry true policyS538k15h15 15 15 65832 53844 5 838009 76995 153991 = true := by
  decide +kernel

private theorem partS538k15h15_48 : entry true policyS538k15h15 15 15 53844 41801 5 677891 76995 153991 = true := by
  decide +kernel

private theorem partS538k15h15_49 : entry true policyS538k15h15 15 15 41801 25046 5 552670988372 76995 153991 = true := by
  decide +kernel

private theorem chainS538k15h15_50 : ChainAt true policyS538k15h15 15 15 25046 76995 153991 :=
  ChainAt.close (by decide +kernel : min 153991 (Maple.exteriorCost 25046) < 76995)

private theorem chainS538k15h15_30 : ChainAt true policyS538k15h15 15 15 79305 0 153991 :=
  ChainAt.split (mid:=76995) (ChainAt.cons partS538k15h15_31 (ChainAt.cons partS538k15h15_32 (ChainAt.cons partS538k15h15_33 (ChainAt.cons partS538k15h15_34 (ChainAt.cons partS538k15h15_35 (ChainAt.cons partS538k15h15_36 (chainS538k15h15_37))))))) (ChainAt.cons partS538k15h15_46 (ChainAt.cons partS538k15h15_47 (ChainAt.cons partS538k15h15_48 (ChainAt.cons partS538k15h15_49 (chainS538k15h15_50)))))

private theorem chainS538k15h15_27 : ChainAt true policyS538k15h15 15 15 90106 0 153991 :=
  ChainAt.cons partS538k15h15_27 (ChainAt.cons partS538k15h15_28 (ChainAt.cons partS538k15h15_29 (chainS538k15h15_30)))

private theorem partS538k15h15_51 : entry true policyS538k15h15 15 15 159370 135752 4 1501615 153991 307982 = true := by
  decide +kernel

private theorem partS538k15h15_52 : entry true policyS538k15h15 15 15 135752 111694 4 1330313 153991 307982 = true := by
  decide +kernel

private theorem partS538k15h15_53 : entry true policyS538k15h15 15 15 111694 89664 4 1119227 153991 307982 = true := by
  decide +kernel

private theorem partS538k15h15_54 : entry true policyS538k15h15 15 15 89664 66563 5 858465 153991 307982 = true := by
  decide +kernel

private theorem chainS538k15h15_55 : ChainAt true policyS538k15h15 15 15 66563 153991 307982 :=
  ChainAt.close (by decide +kernel : min 307982 (Maple.exteriorCost 66563) < 153991)

private theorem chainS538k15h15_19 : ChainAt true policyS538k15h15 15 15 159370 0 307982 :=
  ChainAt.split (mid:=153991) (ChainAt.cons partS538k15h15_20 (ChainAt.cons partS538k15h15_21 (ChainAt.cons partS538k15h15_22 (ChainAt.cons partS538k15h15_23 (ChainAt.cons partS538k15h15_24 (ChainAt.cons partS538k15h15_25 (ChainAt.cons partS538k15h15_26 (chainS538k15h15_27)))))))) (ChainAt.cons partS538k15h15_51 (ChainAt.cons partS538k15h15_52 (ChainAt.cons partS538k15h15_53 (ChainAt.cons partS538k15h15_54 (chainS538k15h15_55)))))

private theorem chainS538k15h15_13 : ChainAt true policyS538k15h15 15 15 185747 0 307982 :=
  ChainAt.cons partS538k15h15_13 (ChainAt.cons partS538k15h15_14 (ChainAt.cons partS538k15h15_15 (ChainAt.cons partS538k15h15_16 (ChainAt.cons partS538k15h15_17 (ChainAt.cons partS538k15h15_18 (chainS538k15h15_19))))))

private theorem partS538k15h15_56 : entry true policyS538k15h15 15 15 213129 179998 4 1772321 307982 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_57 : entry true policyS538k15h15 15 15 179998 142690 4 1512887 307982 1000000 = true := by
  decide +kernel

private theorem partS538k15h15_58 : entry true policyS538k15h15 15 15 142690 99005 4 1066607 307982 1000000 = true := by
  decide +kernel

private theorem chainS538k15h15_59 : ChainAt true policyS538k15h15 15 15 99005 307982 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 99005) < 307982)

private theorem chainS538k15h15_58 : ChainAt true policyS538k15h15 15 15 142690 307982 1000000 :=
  ChainAt.cons partS538k15h15_58 (chainS538k15h15_59)

private theorem chainS538k15h15_10 : ChainAt true policyS538k15h15 15 15 213129 0 1000000 :=
  ChainAt.split (mid:=307982) (ChainAt.cons partS538k15h15_11 (ChainAt.cons partS538k15h15_12 (chainS538k15h15_13))) (ChainAt.cons partS538k15h15_56 (ChainAt.cons partS538k15h15_57 (chainS538k15h15_58)))

private theorem coverS538k15h15 : Covers true policyS538k15h15 15 15 :=
  ChainAt.cons partS538k15h15_0 (ChainAt.cons partS538k15h15_1 (ChainAt.cons partS538k15h15_2 (ChainAt.cons partS538k15h15_3 (ChainAt.cons partS538k15h15_4 (ChainAt.cons partS538k15h15_5 (ChainAt.cons partS538k15h15_6 (ChainAt.cons partS538k15h15_7 (ChainAt.cons partS538k15h15_8 (ChainAt.cons partS538k15h15_9 (chainS538k15h15_10))))))))))

theorem rangeS538k15h15 : Section true 538 574 15 15 :=
  section_of (N:=538) (M:=574) (k:=15) (H:=15) (p:=10843) (u:=99465) (P:=36117) coverS538k15h15 tollS538k15h15 gainS538k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
