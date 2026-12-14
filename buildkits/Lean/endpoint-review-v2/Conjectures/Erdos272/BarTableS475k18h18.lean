module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 475 to 499, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS475k18h18 : Mid.Policy := ⟨475, 499, 36, 18, 13596, 105450, false⟩

private theorem gainS475k18h18 : WorstPoint.Gram.checkGain true 18 44024 475 25 = true := by
  decide +kernel

private theorem tollS475k18h18 : WorstPoint.crestToll policyS475k18h18 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS475k18h18_1 : entry true policyS475k18h18 18 18 254000 242002 5 6454006455 0 500000 = true := by
  decide +kernel

private theorem partS475k18h18_2 : entry true policyS475k18h18 18 18 242002 239667 5 6455979203 0 500000 = true := by
  decide +kernel

private theorem partS475k18h18_4 : entry true policyS475k18h18 18 18 239667 224127 5 6055969287 0 250000 = true := by
  decide +kernel

private theorem partS475k18h18_5 : entry true policyS475k18h18 18 18 224127 213011 5 6053904737 0 250000 = true := by
  decide +kernel

private theorem partS475k18h18_6 : entry true policyS475k18h18 18 18 213011 208785 5 5855856981 0 250000 = true := by
  decide +kernel

private theorem partS475k18h18_7 : entry true policyS475k18h18 18 18 208785 207257 5 5855838575 0 250000 = true := by
  decide +kernel

private theorem partS475k18h18_8 : entry true policyS475k18h18 18 18 207257 205777 5 5855831875 0 250000 = true := by
  decide +kernel

private theorem partS475k18h18_10 : entry true policyS475k18h18 18 18 205777 194928 5 5655825161 0 125000 = true := by
  decide +kernel

private theorem partS475k18h18_11 : entry true policyS475k18h18 18 18 194928 188642 5 5455776483 0 125000 = true := by
  decide +kernel

private theorem partS475k18h18_12 : entry true policyS475k18h18 18 18 188642 182663 5 5455747773 0 125000 = true := by
  decide +kernel

private theorem partS475k18h18_13 : entry true policyS475k18h18 18 18 182663 178001 5 5455720019 0 125000 = true := by
  decide +kernel

private theorem partS475k18h18_14 : entry true policyS475k18h18 18 18 178001 173235 5 5253697861 0 125000 = true := by
  decide +kernel

private theorem partS475k18h18_15 : entry true policyS475k18h18 18 18 173235 170492 5 5253675115 0 125000 = true := by
  decide +kernel

private theorem partS475k18h18_16 : entry true policyS475k18h18 18 18 170492 168142 5 5253661881 0 125000 = true := by
  decide +kernel

private theorem partS475k18h18_17 : entry true policyS475k18h18 18 18 168142 166258 5 5255650461 0 125000 = true := by
  decide +kernel

private theorem partS475k18h18_19 : entry true policyS475k18h18 18 18 166258 157205 5 5255641245 0 62500 = true := by
  decide +kernel

private theorem partS475k18h18_20 : entry true policyS475k18h18 18 18 157205 147285 5 347027937990 0 62500 = true := by
  decide +kernel

private theorem partS475k18h18_21 : entry true policyS475k18h18 18 18 147285 134343 5 381495921604 0 62500 = true := by
  decide +kernel

private theorem partS475k18h18_22 : entry true policyS475k18h18 18 18 134343 117713 5 427261898374 0 62500 = true := by
  decide +kernel

private theorem partS475k18h18_23 : entry true policyS475k18h18 18 18 117713 94110 5 487479864852 0 62500 = true := by
  decide +kernel

private theorem partS475k18h18_24 : entry true policyS475k18h18 18 18 94110 63833 5 575923808018 0 62500 = true := by
  decide +kernel

private theorem partS475k18h18_25 : entry true policyS475k18h18 18 18 63833 29679 5 695175710782 0 62500 = true := by
  decide +kernel

private theorem partS475k18h18_26 : entry true policyS475k18h18 18 18 29679 0 3 694104 0 62500 = true := by
  decide +kernel

private theorem partS475k18h18_27 : entry true policyS475k18h18 18 18 166258 154077 5 5255610299 62500 125000 = true := by
  decide +kernel

private theorem partS475k18h18_28 : entry true policyS475k18h18 18 18 154077 142837 5 133617671046 62500 125000 = true := by
  decide +kernel

private theorem partS475k18h18_29 : entry true policyS475k18h18 18 18 142837 128523 5 171925643944 62500 125000 = true := by
  decide +kernel

private theorem partS475k18h18_30 : entry true policyS475k18h18 18 18 128523 107749 5 221643605434 62500 125000 = true := by
  decide +kernel

private theorem partS475k18h18_31 : entry true policyS475k18h18 18 18 107749 82495 5 295795539172 62500 125000 = true := by
  decide +kernel

private theorem partS475k18h18_32 : entry true policyS475k18h18 18 18 82495 53642 5 389441433522 62500 125000 = true := by
  decide +kernel

private theorem partS475k18h18_33 : entry true policyS475k18h18 18 18 53642 17967 5 741472 62500 125000 = true := by
  decide +kernel

private theorem chainS475k18h18_34 : ChainAt true policyS475k18h18 18 18 17967 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 17967) < 62500)

private theorem chainS475k18h18_18 : ChainAt true policyS475k18h18 18 18 166258 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS475k18h18_19 (ChainAt.cons partS475k18h18_20 (ChainAt.cons partS475k18h18_21 (ChainAt.cons partS475k18h18_22 (ChainAt.cons partS475k18h18_23 (ChainAt.cons partS475k18h18_24 (ChainAt.cons partS475k18h18_25 (ChainAt.endAt partS475k18h18_26)))))))) (ChainAt.cons partS475k18h18_27 (ChainAt.cons partS475k18h18_28 (ChainAt.cons partS475k18h18_29 (ChainAt.cons partS475k18h18_30 (ChainAt.cons partS475k18h18_31 (ChainAt.cons partS475k18h18_32 (ChainAt.cons partS475k18h18_33 (chainS475k18h18_34))))))))

private theorem chainS475k18h18_13 : ChainAt true policyS475k18h18 18 18 182663 0 125000 :=
  ChainAt.cons partS475k18h18_13 (ChainAt.cons partS475k18h18_14 (ChainAt.cons partS475k18h18_15 (ChainAt.cons partS475k18h18_16 (ChainAt.cons partS475k18h18_17 (chainS475k18h18_18)))))

private theorem partS475k18h18_35 : entry true policyS475k18h18 18 18 205777 191984 5 5655795235 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_36 : entry true policyS475k18h18 18 18 191984 179943 5 5655721561 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_37 : entry true policyS475k18h18 18 18 179943 170033 5 5453653863 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_38 : entry true policyS475k18h18 18 18 170033 162617 5 5455595757 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_39 : entry true policyS475k18h18 18 18 162617 156753 5 5255550361 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_40 : entry true policyS475k18h18 18 18 156753 152557 5 5255513471 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_41 : entry true policyS475k18h18 18 18 152557 146997 5 5455486593 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_42 : entry true policyS475k18h18 18 18 146997 140379 5 1444308 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_43 : entry true policyS475k18h18 18 18 140379 132089 5 1398926 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_44 : entry true policyS475k18h18 18 18 132089 122167 5 1339402 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_45 : entry true policyS475k18h18 18 18 122167 109462 5 1263550 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_46 : entry true policyS475k18h18 18 18 109462 91898 5 1157160 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_47 : entry true policyS475k18h18 18 18 91898 67005 5 984980 125000 250000 = true := by
  decide +kernel

private theorem partS475k18h18_48 : entry true policyS475k18h18 18 18 67005 29141 5 221850843702 125000 250000 = true := by
  decide +kernel

private theorem chainS475k18h18_49 : ChainAt true policyS475k18h18 18 18 29141 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 29141) < 125000)

private theorem chainS475k18h18_38 : ChainAt true policyS475k18h18 18 18 170033 125000 250000 :=
  ChainAt.cons partS475k18h18_38 (ChainAt.cons partS475k18h18_39 (ChainAt.cons partS475k18h18_40 (ChainAt.cons partS475k18h18_41 (ChainAt.cons partS475k18h18_42 (ChainAt.cons partS475k18h18_43 (ChainAt.cons partS475k18h18_44 (ChainAt.cons partS475k18h18_45 (ChainAt.cons partS475k18h18_46 (ChainAt.cons partS475k18h18_47 (ChainAt.cons partS475k18h18_48 (chainS475k18h18_49)))))))))))

private theorem chainS475k18h18_9 : ChainAt true policyS475k18h18 18 18 205777 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS475k18h18_10 (ChainAt.cons partS475k18h18_11 (ChainAt.cons partS475k18h18_12 (chainS475k18h18_13)))) (ChainAt.cons partS475k18h18_35 (ChainAt.cons partS475k18h18_36 (ChainAt.cons partS475k18h18_37 (chainS475k18h18_38))))

private theorem partS475k18h18_50 : entry true policyS475k18h18 18 18 239667 216810 5 1948841 250000 500000 = true := by
  decide +kernel

private theorem partS475k18h18_51 : entry true policyS475k18h18 18 18 216810 201764 5 6055822147 250000 500000 = true := by
  decide +kernel

private theorem partS475k18h18_52 : entry true policyS475k18h18 18 18 201764 189933 5 6055726879 250000 500000 = true := by
  decide +kernel

private theorem partS475k18h18_53 : entry true policyS475k18h18 18 18 189933 183751 5 5855646165 250000 500000 = true := by
  decide +kernel

private theorem partS475k18h18_54 : entry true policyS475k18h18 18 18 183751 175814 5 5655601535 250000 500000 = true := by
  decide +kernel

private theorem partS475k18h18_55 : entry true policyS475k18h18 18 18 175814 163703 5 5655541687 250000 500000 = true := by
  decide +kernel

private theorem partS475k18h18_56 : entry true policyS475k18h18 18 18 163703 149798 5 5655442991 250000 500000 = true := by
  decide +kernel

private theorem partS475k18h18_57 : entry true policyS475k18h18 18 18 149798 136458 5 5655314875 250000 500000 = true := by
  decide +kernel

private theorem partS475k18h18_58 : entry true policyS475k18h18 18 18 136458 119057 5 1163278 250000 500000 = true := by
  decide +kernel

private theorem partS475k18h18_59 : entry true policyS475k18h18 18 18 119057 89395 5 898590 250000 500000 = true := by
  decide +kernel

private theorem chainS475k18h18_60 : ChainAt true policyS475k18h18 18 18 89395 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 89395) < 250000)

private theorem chainS475k18h18_59 : ChainAt true policyS475k18h18 18 18 119057 250000 500000 :=
  ChainAt.cons partS475k18h18_59 (chainS475k18h18_60)

private theorem chainS475k18h18_3 : ChainAt true policyS475k18h18 18 18 239667 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS475k18h18_4 (ChainAt.cons partS475k18h18_5 (ChainAt.cons partS475k18h18_6 (ChainAt.cons partS475k18h18_7 (ChainAt.cons partS475k18h18_8 (chainS475k18h18_9)))))) (ChainAt.cons partS475k18h18_50 (ChainAt.cons partS475k18h18_51 (ChainAt.cons partS475k18h18_52 (ChainAt.cons partS475k18h18_53 (ChainAt.cons partS475k18h18_54 (ChainAt.cons partS475k18h18_55 (ChainAt.cons partS475k18h18_56 (ChainAt.cons partS475k18h18_57 (ChainAt.cons partS475k18h18_58 (chainS475k18h18_59))))))))))

private theorem partS475k18h18_61 : entry true policyS475k18h18 18 18 254000 223652 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS475k18h18_62 : entry true policyS475k18h18 18 18 223652 192767 5 1765549 500000 1000000 = true := by
  decide +kernel

private theorem partS475k18h18_63 : entry true policyS475k18h18 18 18 192767 151378 5 1295299 500000 1000000 = true := by
  decide +kernel

private theorem chainS475k18h18_64 : ChainAt true policyS475k18h18 18 18 151378 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 151378) < 500000)

private theorem chainS475k18h18_0 : ChainAt true policyS475k18h18 18 18 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS475k18h18_1 (ChainAt.cons partS475k18h18_2 (chainS475k18h18_3))) (ChainAt.cons partS475k18h18_61 (ChainAt.cons partS475k18h18_62 (ChainAt.cons partS475k18h18_63 (chainS475k18h18_64))))

private theorem coverS475k18h18 : Covers true policyS475k18h18 18 18 :=
  chainS475k18h18_0

theorem rangeS475k18h18 : Section true 475 499 18 18 :=
  section_of (N:=475) (M:=499) (k:=18) (H:=18) (p:=13596) (u:=105450) (P:=44024) coverS475k18h18 tollS475k18h18 gainS475k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
