module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 475 to 499, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS475k17h17 : Mid.Policy := ⟨475, 499, 36, 17, 12953, 104080, false⟩

private theorem gainS475k17h17 : WorstPoint.Gram.checkGain true 17 41288 475 25 = true := by
  decide +kernel

private theorem tollS475k17h17 : WorstPoint.crestToll policyS475k17h17 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS475k17h17_1 : entry true policyS475k17h17 17 17 254000 240501 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partS475k17h17_2 : entry true policyS475k17h17 17 17 240501 237779 4 6255972893 0 500000 = true := by
  decide +kernel

private theorem partS475k17h17_3 : entry true policyS475k17h17 17 17 237779 236373 4 6255961759 0 500000 = true := by
  decide +kernel

private theorem partS475k17h17_5 : entry true policyS475k17h17 17 17 236373 222045 4 5855955585 0 250000 = true := by
  decide +kernel

private theorem partS475k17h17_6 : entry true policyS475k17h17 17 17 222045 211217 4 5653895521 0 250000 = true := by
  decide +kernel

private theorem partS475k17h17_7 : entry true policyS475k17h17 17 17 211217 206398 4 5653848989 0 250000 = true := by
  decide +kernel

private theorem partS475k17h17_8 : entry true policyS475k17h17 17 17 206398 204031 4 5653827895 0 250000 = true := by
  decide +kernel

private theorem partS475k17h17_10 : entry true policyS475k17h17 17 17 204031 192210 4 5253817045 0 125000 = true := by
  decide +kernel

private theorem partS475k17h17_11 : entry true policyS475k17h17 17 17 192210 183539 4 5253763925 0 125000 = true := by
  decide +kernel

private theorem partS475k17h17_12 : entry true policyS475k17h17 17 17 183539 176273 5 5253723913 0 125000 = true := by
  decide +kernel

private theorem partS475k17h17_13 : entry true policyS475k17h17 17 17 176273 170784 5 5053689449 0 125000 = true := by
  decide +kernel

private theorem partS475k17h17_14 : entry true policyS475k17h17 17 17 170784 166047 5 5053663095 0 125000 = true := by
  decide +kernel

private theorem partS475k17h17_15 : entry true policyS475k17h17 17 17 166047 163271 5 5053640009 0 125000 = true := by
  decide +kernel

private theorem partS475k17h17_16 : entry true policyS475k17h17 17 17 163271 161172 5 5053626327 0 125000 = true := by
  decide +kernel

private theorem partS475k17h17_17 : entry true policyS475k17h17 17 17 161172 158738 5 5053615903 0 125000 = true := by
  decide +kernel

private theorem partS475k17h17_19 : entry true policyS475k17h17 17 17 158738 148383 5 5053603731 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_20 : entry true policyS475k17h17 17 17 148383 140230 5 4853550675 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_21 : entry true policyS475k17h17 17 17 140230 133725 5 4853507745 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_22 : entry true policyS475k17h17 17 17 133725 128555 5 4873472611 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_23 : entry true policyS475k17h17 17 17 128555 124723 5 4873444057 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_24 : entry true policyS475k17h17 17 17 124723 120825 5 4873422519 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_25 : entry true policyS475k17h17 17 17 120825 116122 5 487857883252 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_26 : entry true policyS475k17h17 17 17 116122 108266 5 505195873262 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_27 : entry true policyS475k17h17 17 17 108266 96830 5 534469855620 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_28 : entry true policyS475k17h17 17 17 96830 81662 5 577817827518 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_29 : entry true policyS475k17h17 17 17 81662 62300 5 636741784804 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_30 : entry true policyS475k17h17 17 17 62300 39287 5 714537717936 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_31 : entry true policyS475k17h17 17 17 39287 9347 4 797838 0 62500 = true := by
  decide +kernel

private theorem partS475k17h17_32 : entry true policyS475k17h17 17 17 9347 0 2 391720 0 62500 = true := by
  decide +kernel

private theorem chainS475k17h17_27 : ChainAt true policyS475k17h17 17 17 108266 0 62500 :=
  ChainAt.cons partS475k17h17_27 (ChainAt.cons partS475k17h17_28 (ChainAt.cons partS475k17h17_29 (ChainAt.cons partS475k17h17_30 (ChainAt.cons partS475k17h17_31 (ChainAt.endAt partS475k17h17_32)))))

private theorem partS475k17h17_33 : entry true policyS475k17h17 17 17 158738 144973 5 5053568733 62500 125000 = true := by
  decide +kernel

private theorem partS475k17h17_34 : entry true policyS475k17h17 17 17 144973 133943 5 5053489747 62500 125000 = true := by
  decide +kernel

private theorem partS475k17h17_35 : entry true policyS475k17h17 17 17 133943 122389 5 5073422985 62500 125000 = true := by
  decide +kernel

private theorem partS475k17h17_36 : entry true policyS475k17h17 17 17 122389 113697 5 5075349097 62500 125000 = true := by
  decide +kernel

private theorem partS475k17h17_37 : entry true policyS475k17h17 17 17 113697 106104 5 285897571222 62500 125000 = true := by
  decide +kernel

private theorem partS475k17h17_38 : entry true policyS475k17h17 17 17 106104 96086 5 313505544998 62500 125000 = true := by
  decide +kernel

private theorem partS475k17h17_39 : entry true policyS475k17h17 17 17 96086 83012 5 350471506630 62500 125000 = true := by
  decide +kernel

private theorem partS475k17h17_40 : entry true policyS475k17h17 17 17 83012 67554 5 399693448288 62500 125000 = true := by
  decide +kernel

private theorem partS475k17h17_41 : entry true policyS475k17h17 17 17 67554 48239 5 902328 62500 125000 = true := by
  decide +kernel

private theorem partS475k17h17_42 : entry true policyS475k17h17 17 17 48239 19286 5 666144 62500 125000 = true := by
  decide +kernel

private theorem chainS475k17h17_43 : ChainAt true policyS475k17h17 17 17 19286 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 19286) < 62500)

private theorem chainS475k17h17_41 : ChainAt true policyS475k17h17 17 17 67554 62500 125000 :=
  ChainAt.cons partS475k17h17_41 (ChainAt.cons partS475k17h17_42 (chainS475k17h17_43))

private theorem chainS475k17h17_18 : ChainAt true policyS475k17h17 17 17 158738 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS475k17h17_19 (ChainAt.cons partS475k17h17_20 (ChainAt.cons partS475k17h17_21 (ChainAt.cons partS475k17h17_22 (ChainAt.cons partS475k17h17_23 (ChainAt.cons partS475k17h17_24 (ChainAt.cons partS475k17h17_25 (ChainAt.cons partS475k17h17_26 (chainS475k17h17_27))))))))) (ChainAt.cons partS475k17h17_33 (ChainAt.cons partS475k17h17_34 (ChainAt.cons partS475k17h17_35 (ChainAt.cons partS475k17h17_36 (ChainAt.cons partS475k17h17_37 (ChainAt.cons partS475k17h17_38 (ChainAt.cons partS475k17h17_39 (ChainAt.cons partS475k17h17_40 (chainS475k17h17_41)))))))))

private theorem chainS475k17h17_13 : ChainAt true policyS475k17h17 17 17 176273 0 125000 :=
  ChainAt.cons partS475k17h17_13 (ChainAt.cons partS475k17h17_14 (ChainAt.cons partS475k17h17_15 (ChainAt.cons partS475k17h17_16 (ChainAt.cons partS475k17h17_17 (chainS475k17h17_18)))))

private theorem partS475k17h17_44 : entry true policyS475k17h17 17 17 204031 186442 4 5455785905 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_45 : entry true policyS475k17h17 17 17 186442 173924 5 5253690489 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_46 : entry true policyS475k17h17 17 17 173924 162879 5 5253618667 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_47 : entry true policyS475k17h17 17 17 162879 155123 5 5253551983 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_48 : entry true policyS475k17h17 17 17 155123 148730 5 5053502821 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_49 : entry true policyS475k17h17 17 17 148730 139197 5 5255461163 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_50 : entry true policyS475k17h17 17 17 139197 129817 5 5255395885 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_51 : entry true policyS475k17h17 17 17 129817 122605 5 5275327783 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_52 : entry true policyS475k17h17 17 17 122605 117317 5 5275272293 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_53 : entry true policyS475k17h17 17 17 117317 112950 5 5275229591 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_54 : entry true policyS475k17h17 17 17 112950 109516 5 5275192853 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_55 : entry true policyS475k17h17 17 17 109516 106678 5 5275162915 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_56 : entry true policyS475k17h17 17 17 106678 104530 5 5275137401 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_57 : entry true policyS475k17h17 17 17 104530 101322 5 1112310 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_58 : entry true policyS475k17h17 17 17 101322 96734 5 1081834 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_59 : entry true policyS475k17h17 17 17 96734 89368 5 1036182 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_60 : entry true policyS475k17h17 17 17 89368 77926 5 956704 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_61 : entry true policyS475k17h17 17 17 77926 59594 5 811162 125000 250000 = true := by
  decide +kernel

private theorem partS475k17h17_62 : entry true policyS475k17h17 17 17 59594 24662 5 262500644008 125000 250000 = true := by
  decide +kernel

private theorem chainS475k17h17_63 : ChainAt true policyS475k17h17 17 17 24662 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 24662) < 125000)

private theorem chainS475k17h17_61 : ChainAt true policyS475k17h17 17 17 77926 125000 250000 :=
  ChainAt.cons partS475k17h17_61 (ChainAt.cons partS475k17h17_62 (chainS475k17h17_63))

private theorem chainS475k17h17_47 : ChainAt true policyS475k17h17 17 17 162879 125000 250000 :=
  ChainAt.cons partS475k17h17_47 (ChainAt.cons partS475k17h17_48 (ChainAt.cons partS475k17h17_49 (ChainAt.cons partS475k17h17_50 (ChainAt.cons partS475k17h17_51 (ChainAt.cons partS475k17h17_52 (ChainAt.cons partS475k17h17_53 (ChainAt.cons partS475k17h17_54 (ChainAt.cons partS475k17h17_55 (ChainAt.cons partS475k17h17_56 (ChainAt.cons partS475k17h17_57 (ChainAt.cons partS475k17h17_58 (ChainAt.cons partS475k17h17_59 (ChainAt.cons partS475k17h17_60 (chainS475k17h17_61))))))))))))))

private theorem chainS475k17h17_9 : ChainAt true policyS475k17h17 17 17 204031 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS475k17h17_10 (ChainAt.cons partS475k17h17_11 (ChainAt.cons partS475k17h17_12 (chainS475k17h17_13)))) (ChainAt.cons partS475k17h17_44 (ChainAt.cons partS475k17h17_45 (ChainAt.cons partS475k17h17_46 (chainS475k17h17_47))))

private theorem partS475k17h17_64 : entry true policyS475k17h17 17 17 236373 210547 4 1930473 250000 500000 = true := by
  decide +kernel

private theorem partS475k17h17_65 : entry true policyS475k17h17 17 17 210547 194552 4 5855783157 250000 500000 = true := by
  decide +kernel

private theorem partS475k17h17_66 : entry true policyS475k17h17 17 17 194552 184657 5 5653678057 250000 500000 = true := by
  decide +kernel

private theorem partS475k17h17_67 : entry true policyS475k17h17 17 17 184657 174334 5 5455607959 250000 500000 = true := by
  decide +kernel

private theorem partS475k17h17_68 : entry true policyS475k17h17 17 17 174334 158951 5 5455529939 250000 500000 = true := by
  decide +kernel

private theorem partS475k17h17_69 : entry true policyS475k17h17 17 17 158951 141657 5 5455401083 250000 500000 = true := by
  decide +kernel

private theorem partS475k17h17_70 : entry true policyS475k17h17 17 17 141657 127291 5 1223689 250000 500000 = true := by
  decide +kernel

private theorem partS475k17h17_71 : entry true policyS475k17h17 17 17 127291 110965 5 1040405 250000 500000 = true := by
  decide +kernel

private theorem partS475k17h17_72 : entry true policyS475k17h17 17 17 110965 88775 5 664500 250000 500000 = true := by
  decide +kernel

private theorem chainS475k17h17_73 : ChainAt true policyS475k17h17 17 17 88775 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 88775) < 250000)

private theorem chainS475k17h17_72 : ChainAt true policyS475k17h17 17 17 110965 250000 500000 :=
  ChainAt.cons partS475k17h17_72 (chainS475k17h17_73)

private theorem chainS475k17h17_4 : ChainAt true policyS475k17h17 17 17 236373 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS475k17h17_5 (ChainAt.cons partS475k17h17_6 (ChainAt.cons partS475k17h17_7 (ChainAt.cons partS475k17h17_8 (chainS475k17h17_9))))) (ChainAt.cons partS475k17h17_64 (ChainAt.cons partS475k17h17_65 (ChainAt.cons partS475k17h17_66 (ChainAt.cons partS475k17h17_67 (ChainAt.cons partS475k17h17_68 (ChainAt.cons partS475k17h17_69 (ChainAt.cons partS475k17h17_70 (ChainAt.cons partS475k17h17_71 (chainS475k17h17_72)))))))))

private theorem partS475k17h17_74 : entry true policyS475k17h17 17 17 254000 223690 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS475k17h17_75 : entry true policyS475k17h17 17 17 223690 189579 4 1765949 500000 1000000 = true := by
  decide +kernel

private theorem partS475k17h17_76 : entry true policyS475k17h17 17 17 189579 141740 5 1187387 500000 1000000 = true := by
  decide +kernel

private theorem chainS475k17h17_77 : ChainAt true policyS475k17h17 17 17 141740 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 141740) < 500000)

private theorem chainS475k17h17_0 : ChainAt true policyS475k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS475k17h17_1 (ChainAt.cons partS475k17h17_2 (ChainAt.cons partS475k17h17_3 (chainS475k17h17_4)))) (ChainAt.cons partS475k17h17_74 (ChainAt.cons partS475k17h17_75 (ChainAt.cons partS475k17h17_76 (chainS475k17h17_77))))

private theorem coverS475k17h17 : Covers true policyS475k17h17 17 17 :=
  chainS475k17h17_0

theorem rangeS475k17h17 : Section true 475 499 17 17 :=
  section_of (N:=475) (M:=499) (k:=17) (H:=17) (p:=12953) (u:=104080) (P:=41288) coverS475k17h17 tollS475k17h17 gainS475k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
