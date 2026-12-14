module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 475 to 499, witness sizes 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyW475k12h12 : Mid.Policy := ⟨475, 499, 36, 12, 9819, 94662, false⟩

private theorem gainW475k12h12 : WorstPoint.Gram.checkGain false 12 22490 475 25 = true := by
  decide +kernel

private theorem tollW475k12h12 : WorstPoint.crestToll policyW475k12h12 12 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partW475k12h12_0 : entry false policyW475k12h12 12 12 254000 252358 2 1999 0 1000000 = true := by
  decide +kernel

private theorem partW475k12h12_2 : entry false policyW475k12h12 12 12 252358 226386 2 1999 0 500000 = true := by
  decide +kernel

private theorem partW475k12h12_3 : entry false policyW475k12h12 12 12 226386 217337 2 1908203 0 500000 = true := by
  decide +kernel

private theorem partW475k12h12_4 : entry false policyW475k12h12 12 12 217337 213880 2 1869779 0 500000 = true := by
  decide +kernel

private theorem partW475k12h12_5 : entry false policyW475k12h12 12 12 213880 212322 2 1854889 0 500000 = true := by
  decide +kernel

private theorem partW475k12h12_6 : entry false policyW475k12h12 12 12 212322 211065 2 1848139 0 500000 = true := by
  decide +kernel

private theorem partW475k12h12_8 : entry false policyW475k12h12 12 12 211065 197883 2 1842675 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_9 : entry false policyW475k12h12 12 12 197883 192662 2 1784363 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_10 : entry false policyW475k12h12 12 12 192662 189167 2 4847765579 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_11 : entry false policyW475k12h12 12 12 189167 185589 2 4847749581 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_12 : entry false policyW475k12h12 12 12 185589 182696 2 4847733049 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_13 : entry false policyW475k12h12 12 12 182696 176540 2 4849719569 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_14 : entry false policyW475k12h12 12 12 176540 169369 2 4849690517 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_15 : entry false policyW475k12h12 12 12 169369 162023 2 4849656029 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_16 : entry false policyW475k12h12 12 12 162023 156014 2 4849619933 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_17 : entry false policyW475k12h12 12 12 156014 151300 2 4649589595 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_18 : entry false policyW475k12h12 12 12 151300 146913 2 4649565543 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_19 : entry false policyW475k12h12 12 12 146913 144880 2 4649542819 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_20 : entry false policyW475k12h12 12 12 144880 143226 2 4649532175 0 250000 = true := by
  decide +kernel

private theorem partW475k12h12_22 : entry false policyW475k12h12 12 12 143226 129735 2 4249523059 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_23 : entry false policyW475k12h12 12 12 129735 120918 2 4049449799 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_24 : entry false policyW475k12h12 12 12 120918 109104 3 4049399981 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_25 : entry false policyW475k12h12 12 12 109104 94184 3 4049330285 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_26 : entry false policyW475k12h12 12 12 94184 80915 3 4051236629 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_27 : entry false policyW475k12h12 12 12 80915 70699 3 4051146875 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_28 : entry false policyW475k12h12 12 12 70699 64197 3 4251072823 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_29 : entry false policyW475k12h12 12 12 64197 59932 3 4251022737 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_30 : entry false policyW475k12h12 12 12 59932 57317 3 4270988513 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_31 : entry false policyW475k12h12 12 12 57317 55560 3 4070966711 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_32 : entry false policyW475k12h12 12 12 55560 53666 3 4070951919 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_33 : entry false policyW475k12h12 12 12 53666 51991 3 4070935709 0 125000 = true := by
  decide +kernel

private theorem partW475k12h12_35 : entry false policyW475k12h12 12 12 51991 42398 4 3870920933 0 55018 = true := by
  decide +kernel

private theorem partW475k12h12_36 : entry false policyW475k12h12 12 12 42398 33824 4 3870832503 0 55018 = true := by
  decide +kernel

private theorem partW475k12h12_37 : entry false policyW475k12h12 12 12 33824 27059 4 4072744727 0 55018 = true := by
  decide +kernel

private theorem partW475k12h12_38 : entry false policyW475k12h12 12 12 27059 21503 4 4092667079 0 55018 = true := by
  decide +kernel

private theorem partW475k12h12_39 : entry false policyW475k12h12 12 12 21503 15558 4 3892595451 0 55018 = true := by
  decide +kernel

private theorem partW475k12h12_40 : entry false policyW475k12h12 12 12 15558 9501 4 3692507621 0 55018 = true := by
  decide +kernel

private theorem partW475k12h12_41 : entry false policyW475k12h12 12 12 9501 0 3 394894 0 55018 = true := by
  decide +kernel

private theorem partW475k12h12_42 : entry false policyW475k12h12 12 12 51991 40289 4 4472754979 55018 125000 = true := by
  decide +kernel

private theorem partW475k12h12_43 : entry false policyW475k12h12 12 12 40289 25474 4 4474584903 55018 125000 = true := by
  decide +kernel

private theorem chainW475k12h12_44 : ChainAt false policyW475k12h12 12 12 25474 55018 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 25474) < 55018)

private theorem chainW475k12h12_34 : ChainAt false policyW475k12h12 12 12 51991 0 125000 :=
  ChainAt.split (mid:=55018) (ChainAt.cons partW475k12h12_35 (ChainAt.cons partW475k12h12_36 (ChainAt.cons partW475k12h12_37 (ChainAt.cons partW475k12h12_38 (ChainAt.cons partW475k12h12_39 (ChainAt.cons partW475k12h12_40 (ChainAt.endAt partW475k12h12_41))))))) (ChainAt.cons partW475k12h12_42 (ChainAt.cons partW475k12h12_43 (chainW475k12h12_44)))

private theorem chainW475k12h12_27 : ChainAt false policyW475k12h12 12 12 80915 0 125000 :=
  ChainAt.cons partW475k12h12_27 (ChainAt.cons partW475k12h12_28 (ChainAt.cons partW475k12h12_29 (ChainAt.cons partW475k12h12_30 (ChainAt.cons partW475k12h12_31 (ChainAt.cons partW475k12h12_32 (ChainAt.cons partW475k12h12_33 (chainW475k12h12_34)))))))

private theorem partW475k12h12_45 : entry false policyW475k12h12 12 12 143226 121591 3 4249422915 125000 250000 = true := by
  decide +kernel

private theorem partW475k12h12_46 : entry false policyW475k12h12 12 12 121591 100722 3 4451263423 125000 250000 = true := by
  decide +kernel

private theorem partW475k12h12_47 : entry false policyW475k12h12 12 12 100722 80489 3 4451080459 125000 250000 = true := by
  decide +kernel

private theorem partW475k12h12_48 : entry false policyW475k12h12 12 12 80489 60398 3 4450851333 125000 250000 = true := by
  decide +kernel

private theorem partW475k12h12_49 : entry false policyW475k12h12 12 12 60398 37930 4 424907 125000 250000 = true := by
  decide +kernel

private theorem chainW475k12h12_50 : ChainAt false policyW475k12h12 12 12 37930 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 37930) < 125000)

private theorem chainW475k12h12_21 : ChainAt false policyW475k12h12 12 12 143226 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partW475k12h12_22 (ChainAt.cons partW475k12h12_23 (ChainAt.cons partW475k12h12_24 (ChainAt.cons partW475k12h12_25 (ChainAt.cons partW475k12h12_26 (chainW475k12h12_27)))))) (ChainAt.cons partW475k12h12_45 (ChainAt.cons partW475k12h12_46 (ChainAt.cons partW475k12h12_47 (ChainAt.cons partW475k12h12_48 (ChainAt.cons partW475k12h12_49 (chainW475k12h12_50))))))

private theorem chainW475k12h12_13 : ChainAt false policyW475k12h12 12 12 182696 0 250000 :=
  ChainAt.cons partW475k12h12_13 (ChainAt.cons partW475k12h12_14 (ChainAt.cons partW475k12h12_15 (ChainAt.cons partW475k12h12_16 (ChainAt.cons partW475k12h12_17 (ChainAt.cons partW475k12h12_18 (ChainAt.cons partW475k12h12_19 (ChainAt.cons partW475k12h12_20 (chainW475k12h12_21))))))))

private theorem partW475k12h12_51 : entry false policyW475k12h12 12 12 211065 194432 2 1780557 250000 500000 = true := by
  decide +kernel

private theorem partW475k12h12_52 : entry false policyW475k12h12 12 12 194432 186773 2 1671583 250000 500000 = true := by
  decide +kernel

private theorem partW475k12h12_53 : entry false policyW475k12h12 12 12 186773 180274 2 4849622669 250000 500000 = true := by
  decide +kernel

private theorem partW475k12h12_54 : entry false policyW475k12h12 12 12 180274 166530 2 4849574925 250000 500000 = true := by
  decide +kernel

private theorem partW475k12h12_55 : entry false policyW475k12h12 12 12 166530 140599 2 4649465935 250000 500000 = true := by
  decide +kernel

private theorem partW475k12h12_56 : entry false policyW475k12h12 12 12 140599 119379 3 1211815 250000 500000 = true := by
  decide +kernel

private theorem partW475k12h12_57 : entry false policyW475k12h12 12 12 119379 91257 3 905081 250000 500000 = true := by
  decide +kernel

private theorem chainW475k12h12_58 : ChainAt false policyW475k12h12 12 12 91257 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 91257) < 250000)

private theorem chainW475k12h12_56 : ChainAt false policyW475k12h12 12 12 140599 250000 500000 :=
  ChainAt.cons partW475k12h12_56 (ChainAt.cons partW475k12h12_57 (chainW475k12h12_58))

private theorem chainW475k12h12_7 : ChainAt false policyW475k12h12 12 12 211065 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partW475k12h12_8 (ChainAt.cons partW475k12h12_9 (ChainAt.cons partW475k12h12_10 (ChainAt.cons partW475k12h12_11 (ChainAt.cons partW475k12h12_12 (chainW475k12h12_13)))))) (ChainAt.cons partW475k12h12_51 (ChainAt.cons partW475k12h12_52 (ChainAt.cons partW475k12h12_53 (ChainAt.cons partW475k12h12_54 (ChainAt.cons partW475k12h12_55 (chainW475k12h12_56))))))

private theorem partW475k12h12_59 : entry false policyW475k12h12 12 12 252358 205758 2 1999 500000 1000000 = true := by
  decide +kernel

private theorem partW475k12h12_60 : entry false policyW475k12h12 12 12 205758 167811 2 1545491 500000 1000000 = true := by
  decide +kernel

private theorem chainW475k12h12_61 : ChainAt false policyW475k12h12 12 12 167811 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 167811) < 500000)

private theorem chainW475k12h12_1 : ChainAt false policyW475k12h12 12 12 252358 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partW475k12h12_2 (ChainAt.cons partW475k12h12_3 (ChainAt.cons partW475k12h12_4 (ChainAt.cons partW475k12h12_5 (ChainAt.cons partW475k12h12_6 (chainW475k12h12_7)))))) (ChainAt.cons partW475k12h12_59 (ChainAt.cons partW475k12h12_60 (chainW475k12h12_61)))

private theorem coverW475k12h12 : Covers false policyW475k12h12 12 12 :=
  ChainAt.cons partW475k12h12_0 (chainW475k12h12_1)

theorem rangeW475k12h12 : Section false 475 499 12 12 :=
  section_of (N:=475) (M:=499) (k:=12) (H:=12) (p:=9819) (u:=94662) (P:=22490) coverW475k12h12 tollW475k12h12 gainW475k12h12
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
