module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 537, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k19h19 : Mid.Policy := ⟨500, 537, 37, 19, 13431, 105552, false⟩

private theorem gainS500k19h19 : WorstPoint.Gram.checkGain true 19 47198 500 38 = true := by
  decide +kernel

private theorem tollS500k19h19 : WorstPoint.crestToll policyS500k19h19 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k19h19_1 : entry true policyS500k19h19 19 19 254000 243071 5 1999 0 500000 = true := by
  decide +kernel

private theorem partS500k19h19_2 : entry true policyS500k19h19 19 19 243071 241520 5 1977091 0 500000 = true := by
  decide +kernel

private theorem partS500k19h19_4 : entry true policyS500k19h19 19 19 241520 228018 5 1970789 0 250000 = true := by
  decide +kernel

private theorem partS500k19h19_5 : entry true policyS500k19h19 19 19 228018 218461 5 1915051 0 250000 = true := by
  decide +kernel

private theorem partS500k19h19_6 : entry true policyS500k19h19 19 19 218461 214592 5 1874595 0 250000 = true := by
  decide +kernel

private theorem partS500k19h19_8 : entry true policyS500k19h19 19 19 214592 204525 5 1857965 0 125000 = true := by
  decide +kernel

private theorem partS500k19h19_9 : entry true policyS500k19h19 19 19 204525 199475 5 1813979 0 125000 = true := by
  decide +kernel

private theorem partS500k19h19_10 : entry true policyS500k19h19 19 19 199475 196107 5 1791507 0 125000 = true := by
  decide +kernel

private theorem partS500k19h19_12 : entry true policyS500k19h19 19 19 196107 186427 5 1776361 0 62500 = true := by
  decide +kernel

private theorem partS500k19h19_13 : entry true policyS500k19h19 19 19 186427 174987 5 251075983162 0 62500 = true := by
  decide +kernel

private theorem partS500k19h19_14 : entry true policyS500k19h19 19 19 174987 158871 5 289265967522 0 62500 = true := by
  decide +kernel

private theorem partS500k19h19_15 : entry true policyS500k19h19 19 19 158871 137803 5 344129943474 0 62500 = true := by
  decide +kernel

private theorem partS500k19h19_16 : entry true policyS500k19h19 19 19 137803 111727 5 417867907740 0 62500 = true := by
  decide +kernel

private theorem partS500k19h19_17 : entry true policyS500k19h19 19 19 111727 76957 5 512629854652 0 62500 = true := by
  decide +kernel

private theorem partS500k19h19_18 : entry true policyS500k19h19 19 19 76957 37557 5 645885760530 0 62500 = true := by
  decide +kernel

private theorem partS500k19h19_19 : entry true policyS500k19h19 19 19 37557 0 4 780186 0 62500 = true := by
  decide +kernel

private theorem chainS500k19h19_13 : ChainAt true policyS500k19h19 19 19 186427 0 62500 :=
  ChainAt.cons partS500k19h19_13 (ChainAt.cons partS500k19h19_14 (ChainAt.cons partS500k19h19_15 (ChainAt.cons partS500k19h19_16 (ChainAt.cons partS500k19h19_17 (ChainAt.cons partS500k19h19_18 (ChainAt.endAt partS500k19h19_19))))))

private theorem partS500k19h19_20 : entry true policyS500k19h19 19 19 196107 181551 5 1758909 62500 125000 = true := by
  decide +kernel

private theorem partS500k19h19_21 : entry true policyS500k19h19 19 19 181551 166949 5 45177730954 62500 125000 = true := by
  decide +kernel

private theorem partS500k19h19_22 : entry true policyS500k19h19 19 19 166949 147506 5 93235702022 62500 125000 = true := by
  decide +kernel

private theorem partS500k19h19_23 : entry true policyS500k19h19 19 19 147506 123326 5 158753658322 62500 125000 = true := by
  decide +kernel

private theorem partS500k19h19_24 : entry true policyS500k19h19 19 19 123326 91804 5 242887593068 62500 125000 = true := by
  decide +kernel

private theorem partS500k19h19_25 : entry true policyS500k19h19 19 19 91804 56376 5 357523479738 62500 125000 = true := by
  decide +kernel

private theorem partS500k19h19_26 : entry true policyS500k19h19 19 19 56376 16436 5 776252 62500 125000 = true := by
  decide +kernel

private theorem chainS500k19h19_27 : ChainAt true policyS500k19h19 19 19 16436 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 16436) < 62500)

private theorem chainS500k19h19_21 : ChainAt true policyS500k19h19 19 19 181551 62500 125000 :=
  ChainAt.cons partS500k19h19_21 (ChainAt.cons partS500k19h19_22 (ChainAt.cons partS500k19h19_23 (ChainAt.cons partS500k19h19_24 (ChainAt.cons partS500k19h19_25 (ChainAt.cons partS500k19h19_26 (chainS500k19h19_27))))))

private theorem chainS500k19h19_11 : ChainAt true policyS500k19h19 19 19 196107 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS500k19h19_12 (chainS500k19h19_13)) (ChainAt.cons partS500k19h19_20 (chainS500k19h19_21))

private theorem partS500k19h19_28 : entry true policyS500k19h19 19 19 214592 201025 5 1834867 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_29 : entry true policyS500k19h19 19 19 201025 194579 5 1764605 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_30 : entry true policyS500k19h19 19 19 194579 186547 5 1730049 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_31 : entry true policyS500k19h19 19 19 186547 181435 5 1685824 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_32 : entry true policyS500k19h19 19 19 181435 173866 5 1656950 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_33 : entry true policyS500k19h19 19 19 173866 164468 5 1613072 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_34 : entry true policyS500k19h19 19 19 164468 153549 5 1556534 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_35 : entry true policyS500k19h19 19 19 153549 139191 5 1487594 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_36 : entry true policyS500k19h19 19 19 139191 119408 5 1390588 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_37 : entry true policyS500k19h19 19 19 119408 96382 5 1241422 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_38 : entry true policyS500k19h19 19 19 96382 65371 5 1032570 125000 250000 = true := by
  decide +kernel

private theorem partS500k19h19_39 : entry true policyS500k19h19 19 19 65371 20107 5 231188815486 125000 250000 = true := by
  decide +kernel

private theorem chainS500k19h19_40 : ChainAt true policyS500k19h19 19 19 20107 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 20107) < 125000)

private theorem chainS500k19h19_33 : ChainAt true policyS500k19h19 19 19 173866 125000 250000 :=
  ChainAt.cons partS500k19h19_33 (ChainAt.cons partS500k19h19_34 (ChainAt.cons partS500k19h19_35 (ChainAt.cons partS500k19h19_36 (ChainAt.cons partS500k19h19_37 (ChainAt.cons partS500k19h19_38 (ChainAt.cons partS500k19h19_39 (chainS500k19h19_40)))))))

private theorem chainS500k19h19_7 : ChainAt true policyS500k19h19 19 19 214592 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS500k19h19_8 (ChainAt.cons partS500k19h19_9 (ChainAt.cons partS500k19h19_10 (chainS500k19h19_11)))) (ChainAt.cons partS500k19h19_28 (ChainAt.cons partS500k19h19_29 (ChainAt.cons partS500k19h19_30 (ChainAt.cons partS500k19h19_31 (ChainAt.cons partS500k19h19_32 (chainS500k19h19_33))))))

private theorem partS500k19h19_41 : entry true policyS500k19h19 19 19 241520 218144 5 1959073 250000 500000 = true := by
  decide +kernel

private theorem partS500k19h19_42 : entry true policyS500k19h19 19 19 218144 206447 5 1824207 250000 500000 = true := by
  decide +kernel

private theorem partS500k19h19_43 : entry true policyS500k19h19 19 19 206447 196370 5 1751257 250000 500000 = true := by
  decide +kernel

private theorem partS500k19h19_44 : entry true policyS500k19h19 19 19 196370 191979 5 1684799 250000 500000 = true := by
  decide +kernel

private theorem partS500k19h19_45 : entry true policyS500k19h19 19 19 191979 189891 5 1654639 250000 500000 = true := by
  decide +kernel

private theorem partS500k19h19_47 : entry true policyS500k19h19 19 19 189891 180032 5 1640015 250000 375000 = true := by
  decide +kernel

private theorem partS500k19h19_48 : entry true policyS500k19h19 19 19 180032 168960 5 1568256 250000 375000 = true := by
  decide +kernel

private theorem partS500k19h19_49 : entry true policyS500k19h19 19 19 168960 151576 5 1481402 250000 375000 = true := by
  decide +kernel

private theorem partS500k19h19_50 : entry true policyS500k19h19 19 19 151576 131671 5 1326716 250000 375000 = true := by
  decide +kernel

private theorem partS500k19h19_51 : entry true policyS500k19h19 19 19 131671 101070 5 1102274 250000 375000 = true := by
  decide +kernel

private theorem chainS500k19h19_52 : ChainAt true policyS500k19h19 19 19 101070 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 101070) < 250000)

private theorem chainS500k19h19_50 : ChainAt true policyS500k19h19 19 19 151576 250000 375000 :=
  ChainAt.cons partS500k19h19_50 (ChainAt.cons partS500k19h19_51 (chainS500k19h19_52))

private theorem partS500k19h19_53 : entry true policyS500k19h19 19 19 189891 168696 5 1530087 375000 500000 = true := by
  decide +kernel

private theorem partS500k19h19_54 : entry true policyS500k19h19 19 19 168696 138607 5 1266504 375000 500000 = true := by
  decide +kernel

private theorem chainS500k19h19_55 : ChainAt true policyS500k19h19 19 19 138607 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 138607) < 375000)

private theorem chainS500k19h19_46 : ChainAt true policyS500k19h19 19 19 189891 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partS500k19h19_47 (ChainAt.cons partS500k19h19_48 (ChainAt.cons partS500k19h19_49 (chainS500k19h19_50)))) (ChainAt.cons partS500k19h19_53 (ChainAt.cons partS500k19h19_54 (chainS500k19h19_55)))

private theorem chainS500k19h19_3 : ChainAt true policyS500k19h19 19 19 241520 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k19h19_4 (ChainAt.cons partS500k19h19_5 (ChainAt.cons partS500k19h19_6 (chainS500k19h19_7)))) (ChainAt.cons partS500k19h19_41 (ChainAt.cons partS500k19h19_42 (ChainAt.cons partS500k19h19_43 (ChainAt.cons partS500k19h19_44 (ChainAt.cons partS500k19h19_45 (chainS500k19h19_46))))))

private theorem partS500k19h19_56 : entry true policyS500k19h19 19 19 254000 224186 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS500k19h19_57 : entry true policyS500k19h19 19 19 224186 195308 5 1771145 500000 1000000 = true := by
  decide +kernel

private theorem partS500k19h19_58 : entry true policyS500k19h19 19 19 195308 158153 5 1358453 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k19h19_59 : ChainAt true policyS500k19h19 19 19 158153 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 158153) < 500000)

private theorem chainS500k19h19_0 : ChainAt true policyS500k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k19h19_1 (ChainAt.cons partS500k19h19_2 (chainS500k19h19_3))) (ChainAt.cons partS500k19h19_56 (ChainAt.cons partS500k19h19_57 (ChainAt.cons partS500k19h19_58 (chainS500k19h19_59))))

private theorem coverS500k19h19 : Covers true policyS500k19h19 19 19 :=
  chainS500k19h19_0

theorem rangeS500k19h19 : Section true 500 537 19 19 :=
  section_of (N:=500) (M:=537) (k:=19) (H:=19) (p:=13431) (u:=105552) (P:=47198) coverS500k19h19 tollS500k19h19 gainS500k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
