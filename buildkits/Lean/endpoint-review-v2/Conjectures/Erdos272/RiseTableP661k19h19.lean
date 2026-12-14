module

public import Conjectures.Erdos272.RiseForceChain

/-! Refined column bounds for boards 661 to 689, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP661k19h19 : Mid.Policy := ⟨661, 689, 8, 5, 10134, 98523, false⟩

private theorem gainP661k19h19 : WorstPoint.Gram.checkGain false 19 39715 661 29 = true := by
  decide +kernel

private theorem tollP661k19h19 : WorstPoint.hitToll policyP661k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partP661k19h19_0 : entry false policyP661k19h19 19 19 254000 160425 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_1 : entry false policyP661k19h19 19 19 160425 138183 4 1605325 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_2 : entry false policyP661k19h19 19 19 138183 127695 4 1490121 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_3 : entry false policyP661k19h19 19 19 127695 122796 5 1432579 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_4 : entry false policyP661k19h19 19 19 122796 114741 5 1404893 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_5 : entry false policyP661k19h19 19 19 114741 107965 5 1358139 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_6 : entry false policyP661k19h19 19 19 107965 103031 5 1317523 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_7 : entry false policyP661k19h19 19 19 103031 99484 5 1287139 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_8 : entry false policyP661k19h19 19 19 99484 96911 5 1264845 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_9 : entry false policyP661k19h19 19 19 96911 95132 5 1248423 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_10 : entry false policyP661k19h19 19 19 95132 93991 5 1236941 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_11 : entry false policyP661k19h19 19 19 93991 93288 5 1229521 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_12 : entry false policyP661k19h19 19 19 93288 92608 5 1224925 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_13 : entry false policyP661k19h19 19 19 92608 91988 5 1220465 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_14 : entry false policyP661k19h19 19 19 91988 91570 5 1216383 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_15 : entry false policyP661k19h19 19 19 91570 91319 5 1213623 0 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_17 : entry false policyP661k19h19 19 19 91319 85726 5 1211963 0 101652 = true := by
  decide +kernel

private theorem partP661k19h19_18 : entry false policyP661k19h19 19 19 85726 82633 5 1174363 0 101652 = true := by
  decide +kernel

private theorem partP661k19h19_19 : entry false policyP661k19h19 19 19 82633 80607 5 1153041 0 101652 = true := by
  decide +kernel

private theorem partP661k19h19_20 : entry false policyP661k19h19 19 19 80607 79554 5 1138857 0 101652 = true := by
  decide +kernel

private theorem partP661k19h19_21 : entry false policyP661k19h19 19 19 79554 78960 5 1131415 0 101652 = true := by
  decide +kernel

private theorem partP661k19h19_22 : entry false policyP661k19h19 19 19 78960 78516 5 1127195 0 101652 = true := by
  decide +kernel

private theorem partP661k19h19_23 : entry false policyP661k19h19 19 19 78516 78272 5 1124031 0 101652 = true := by
  decide +kernel

private theorem partP661k19h19_25 : entry false policyP661k19h19 19 19 78272 75250 5 1122287 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_26 : entry false policyP661k19h19 19 19 75250 73474 5 1100471 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_27 : entry false policyP661k19h19 19 19 73474 72470 5 1087445 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_28 : entry false policyP661k19h19 19 19 72470 71880 5 1080013 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_29 : entry false policyP661k19h19 19 19 71880 71557 5 1075619 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_30 : entry false policyP661k19h19 19 19 71557 71146 5 1073206 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_31 : entry false policyP661k19h19 19 19 71146 70555 5 1070130 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_32 : entry false policyP661k19h19 19 19 70555 69678 5 1065688 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_33 : entry false policyP661k19h19 19 19 69678 68235 5 1059064 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_34 : entry false policyP661k19h19 19 19 68235 66133 5 1048074 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_35 : entry false policyP661k19h19 19 19 66133 62975 5 1031854 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_36 : entry false policyP661k19h19 19 19 62975 58223 5 1006994 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_37 : entry false policyP661k19h19 19 19 58223 51073 5 968378 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_38 : entry false policyP661k19h19 19 19 51073 40074 4 907174 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_39 : entry false policyP661k19h19 19 19 40074 22220 4 803940 0 50826 = true := by
  decide +kernel

private theorem partP661k19h19_40 : entry false policyP661k19h19 19 19 22220 0 3 599456 0 50826 = true := by
  decide +kernel

private theorem chainP661k19h19_27 : ChainAt false policyP661k19h19 19 19 73474 0 50826 :=
  ChainAt.cons partP661k19h19_27 (ChainAt.cons partP661k19h19_28 (ChainAt.cons partP661k19h19_29 (ChainAt.cons partP661k19h19_30 (ChainAt.cons partP661k19h19_31 (ChainAt.cons partP661k19h19_32 (ChainAt.cons partP661k19h19_33 (ChainAt.cons partP661k19h19_34 (ChainAt.cons partP661k19h19_35 (ChainAt.cons partP661k19h19_36 (ChainAt.cons partP661k19h19_37 (ChainAt.cons partP661k19h19_38 (ChainAt.cons partP661k19h19_39 (ChainAt.endAt partP661k19h19_40)))))))))))))

private theorem partP661k19h19_41 : entry false policyP661k19h19 19 19 78272 75667 5 1030099 50826 101652 = true := by
  decide +kernel

private theorem partP661k19h19_42 : entry false policyP661k19h19 19 19 75667 73972 5 1007293 50826 101652 = true := by
  decide +kernel

private theorem partP661k19h19_43 : entry false policyP661k19h19 19 19 73972 72886 5 992141 50826 101652 = true := by
  decide +kernel

private theorem partP661k19h19_44 : entry false policyP661k19h19 19 19 72886 72181 5 982295 50826 101652 = true := by
  decide +kernel

private theorem partP661k19h19_45 : entry false policyP661k19h19 19 19 72181 71739 5 975843 50826 101652 = true := by
  decide +kernel

private theorem partP661k19h19_46 : entry false policyP661k19h19 19 19 71739 71486 5 971773 50826 101652 = true := by
  decide +kernel

private theorem partP661k19h19_48 : entry false policyP661k19h19 19 19 71486 69843 5 969435 50826 76239 = true := by
  decide +kernel

private theorem partP661k19h19_49 : entry false policyP661k19h19 19 19 69843 68393 5 954096 50826 76239 = true := by
  decide +kernel

private theorem partP661k19h19_50 : entry false policyP661k19h19 19 19 68393 66154 5 940324 50826 76239 = true := by
  decide +kernel

private theorem partP661k19h19_51 : entry false policyP661k19h19 19 19 66154 62787 5 918604 50826 76239 = true := by
  decide +kernel

private theorem partP661k19h19_52 : entry false policyP661k19h19 19 19 62787 57681 5 884800 50826 76239 = true := by
  decide +kernel

private theorem partP661k19h19_53 : entry false policyP661k19h19 19 19 57681 49826 5 830540 50826 76239 = true := by
  decide +kernel

private theorem partP661k19h19_54 : entry false policyP661k19h19 19 19 49826 37586 5 738052 50826 76239 = true := by
  decide +kernel

private theorem partP661k19h19_55 : entry false policyP661k19h19 19 19 37586 17359 5 557734 50826 76239 = true := by
  decide +kernel

private theorem chainP661k19h19_56 : ChainAt false policyP661k19h19 19 19 17359 50826 76239 :=
  ChainAt.close (by decide +kernel : min 76239 (Maple.exteriorCost 17359) < 50826)

private theorem partP661k19h19_57 : entry false policyP661k19h19 19 19 71486 69282 5 902081 76239 101652 = true := by
  decide +kernel

private theorem partP661k19h19_58 : entry false policyP661k19h19 19 19 69282 67776 5 878071 76239 101652 = true := by
  decide +kernel

private theorem partP661k19h19_59 : entry false policyP661k19h19 19 19 67776 65741 5 861196 76239 101652 = true := by
  decide +kernel

private theorem partP661k19h19_60 : entry false policyP661k19h19 19 19 65741 62611 5 837730 76239 101652 = true := by
  decide +kernel

private theorem partP661k19h19_61 : entry false policyP661k19h19 19 19 62611 57782 5 799972 76239 101652 = true := by
  decide +kernel

private theorem partP661k19h19_62 : entry false policyP661k19h19 19 19 57782 50182 5 736928 76239 101652 = true := by
  decide +kernel

private theorem partP661k19h19_63 : entry false policyP661k19h19 19 19 50182 37859 5 620706 76239 101652 = true := by
  decide +kernel

private theorem partP661k19h19_64 : entry false policyP661k19h19 19 19 37859 12002 5 293814 76239 101652 = true := by
  decide +kernel

private theorem chainP661k19h19_65 : ChainAt false policyP661k19h19 19 19 12002 76239 101652 :=
  ChainAt.close (by decide +kernel : min 101652 (Maple.exteriorCost 12002) < 76239)

private theorem chainP661k19h19_47 : ChainAt false policyP661k19h19 19 19 71486 50826 101652 :=
  ChainAt.split (mid:=76239) (ChainAt.cons partP661k19h19_48 (ChainAt.cons partP661k19h19_49 (ChainAt.cons partP661k19h19_50 (ChainAt.cons partP661k19h19_51 (ChainAt.cons partP661k19h19_52 (ChainAt.cons partP661k19h19_53 (ChainAt.cons partP661k19h19_54 (ChainAt.cons partP661k19h19_55 (chainP661k19h19_56))))))))) (ChainAt.cons partP661k19h19_57 (ChainAt.cons partP661k19h19_58 (ChainAt.cons partP661k19h19_59 (ChainAt.cons partP661k19h19_60 (ChainAt.cons partP661k19h19_61 (ChainAt.cons partP661k19h19_62 (ChainAt.cons partP661k19h19_63 (ChainAt.cons partP661k19h19_64 (chainP661k19h19_65)))))))))

private theorem chainP661k19h19_43 : ChainAt false policyP661k19h19 19 19 73972 50826 101652 :=
  ChainAt.cons partP661k19h19_43 (ChainAt.cons partP661k19h19_44 (ChainAt.cons partP661k19h19_45 (ChainAt.cons partP661k19h19_46 (chainP661k19h19_47))))

private theorem chainP661k19h19_24 : ChainAt false policyP661k19h19 19 19 78272 0 101652 :=
  ChainAt.split (mid:=50826) (ChainAt.cons partP661k19h19_25 (ChainAt.cons partP661k19h19_26 (chainP661k19h19_27))) (ChainAt.cons partP661k19h19_41 (ChainAt.cons partP661k19h19_42 (chainP661k19h19_43)))

private theorem partP661k19h19_66 : entry false policyP661k19h19 19 19 91319 86174 5 1036699 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_67 : entry false policyP661k19h19 19 19 86174 82086 5 985545 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_68 : entry false policyP661k19h19 19 19 82086 78636 5 942367 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_69 : entry false policyP661k19h19 19 19 78636 75748 5 903853 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_70 : entry false policyP661k19h19 19 19 75748 73273 5 869895 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_71 : entry false policyP661k19h19 19 19 73273 71103 5 839345 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_72 : entry false policyP661k19h19 19 19 71103 69236 5 811291 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_73 : entry false policyP661k19h19 19 19 69236 67507 5 786069 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_74 : entry false policyP661k19h19 19 19 67507 65979 5 761689 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_75 : entry false policyP661k19h19 19 19 65979 63978 5 739216 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_76 : entry false policyP661k19h19 19 19 63978 60271 5 708266 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_77 : entry false policyP661k19h19 19 19 60271 53375 5 645200 101652 1000000 = true := by
  decide +kernel

private theorem partP661k19h19_78 : entry false policyP661k19h19 19 19 53375 39263 5 493064 101652 1000000 = true := by
  decide +kernel

private theorem chainP661k19h19_79 : ChainAt false policyP661k19h19 19 19 39263 101652 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 39263) < 101652)

private theorem chainP661k19h19_76 : ChainAt false policyP661k19h19 19 19 63978 101652 1000000 :=
  ChainAt.cons partP661k19h19_76 (ChainAt.cons partP661k19h19_77 (ChainAt.cons partP661k19h19_78 (chainP661k19h19_79)))

private theorem chainP661k19h19_16 : ChainAt false policyP661k19h19 19 19 91319 0 1000000 :=
  ChainAt.split (mid:=101652) (ChainAt.cons partP661k19h19_17 (ChainAt.cons partP661k19h19_18 (ChainAt.cons partP661k19h19_19 (ChainAt.cons partP661k19h19_20 (ChainAt.cons partP661k19h19_21 (ChainAt.cons partP661k19h19_22 (ChainAt.cons partP661k19h19_23 (chainP661k19h19_24)))))))) (ChainAt.cons partP661k19h19_66 (ChainAt.cons partP661k19h19_67 (ChainAt.cons partP661k19h19_68 (ChainAt.cons partP661k19h19_69 (ChainAt.cons partP661k19h19_70 (ChainAt.cons partP661k19h19_71 (ChainAt.cons partP661k19h19_72 (ChainAt.cons partP661k19h19_73 (ChainAt.cons partP661k19h19_74 (ChainAt.cons partP661k19h19_75 (chainP661k19h19_76)))))))))))

private theorem chainP661k19h19_13 : ChainAt false policyP661k19h19 19 19 92608 0 1000000 :=
  ChainAt.cons partP661k19h19_13 (ChainAt.cons partP661k19h19_14 (ChainAt.cons partP661k19h19_15 (chainP661k19h19_16)))

private theorem coverP661k19h19 : Covers false policyP661k19h19 19 19 :=
  ChainAt.cons partP661k19h19_0 (ChainAt.cons partP661k19h19_1 (ChainAt.cons partP661k19h19_2 (ChainAt.cons partP661k19h19_3 (ChainAt.cons partP661k19h19_4 (ChainAt.cons partP661k19h19_5 (ChainAt.cons partP661k19h19_6 (ChainAt.cons partP661k19h19_7 (ChainAt.cons partP661k19h19_8 (ChainAt.cons partP661k19h19_9 (ChainAt.cons partP661k19h19_10 (ChainAt.cons partP661k19h19_11 (ChainAt.cons partP661k19h19_12 (chainP661k19h19_13)))))))))))))

theorem rangeP661k19h19 : Section false 661 689 19 19 :=
  section_of (p:=10134) (u:=98523) (P:=39715) coverP661k19h19 tollP661k19h19 gainP661k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseForceCheck
