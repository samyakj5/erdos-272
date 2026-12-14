module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 604 to 631, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP604k20h20 : Mid.Policy := ⟨604, 631, 8, 5, 11014, 100076, false⟩

private theorem gainP604k20h20 : WorstPoint.Gram.checkGain false 20 40728 604 28 = true := by
  decide +kernel

private theorem tollP604k20h20 : WorstPoint.crestToll policyP604k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP604k20h20_0 : entry false policyP604k20h20 20 20 254000 180487 5 999 0 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_1 : entry false policyP604k20h20 20 20 180487 165324 5 1702863 0 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_2 : entry false policyP604k20h20 20 20 165324 158020 5 1629915 0 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_3 : entry false policyP604k20h20 20 20 158020 154260 5 1593581 0 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_4 : entry false policyP604k20h20 20 20 154260 152528 5 1574549 0 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_5 : entry false policyP604k20h20 20 20 152528 151412 5 1565705 0 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_6 : entry false policyP604k20h20 20 20 151412 150905 5 1559979 0 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_7 : entry false policyP604k20h20 20 20 150905 150650 5 1557371 0 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_9 : entry false policyP604k20h20 20 20 150650 140833 5 1556059 0 184802 = true := by
  decide +kernel

private theorem partP604k20h20_10 : entry false policyP604k20h20 20 20 140833 137093 5 1504621 0 184802 = true := by
  decide +kernel

private theorem partP604k20h20_11 : entry false policyP604k20h20 20 20 137093 135545 5 1484555 0 184802 = true := by
  decide +kernel

private theorem partP604k20h20_12 : entry false policyP604k20h20 20 20 135545 135061 5 1476169 0 184802 = true := by
  decide +kernel

private theorem partP604k20h20_14 : entry false policyP604k20h20 20 20 135061 128004 5 1473537 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_15 : entry false policyP604k20h20 20 20 128004 125045 5 1434617 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_16 : entry false policyP604k20h20 20 20 125045 122560 5 508053926032 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_17 : entry false policyP604k20h20 20 20 122560 117630 5 517283921136 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_18 : entry false policyP604k20h20 20 20 117630 110923 5 535711911110 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_19 : entry false policyP604k20h20 20 20 110923 102909 5 561041896756 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_20 : entry false policyP604k20h20 20 20 102909 93670 5 591713878400 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_21 : entry false policyP604k20h20 20 20 93670 83283 5 627645855378 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_22 : entry false policyP604k20h20 20 20 83283 71679 5 668813826674 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_23 : entry false policyP604k20h20 20 20 71679 58192 5 1074428 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_24 : entry false policyP604k20h20 20 20 58192 40317 5 968432 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_25 : entry false policyP604k20h20 20 20 40317 15037 5 806674 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_26 : entry false policyP604k20h20 20 20 15037 0 2 494012 0 92401 = true := by
  decide +kernel

private theorem partP604k20h20_27 : entry false policyP604k20h20 20 20 135061 127480 5 1394929 92401 184802 = true := by
  decide +kernel

private theorem partP604k20h20_28 : entry false policyP604k20h20 20 20 127480 123550 5 1343573 92401 184802 = true := by
  decide +kernel

private theorem partP604k20h20_29 : entry false policyP604k20h20 20 20 123550 121527 5 1316031 92401 184802 = true := by
  decide +kernel

private theorem partP604k20h20_30 : entry false policyP604k20h20 20 20 121527 120166 5 1301587 92401 184802 = true := by
  decide +kernel

private theorem partP604k20h20_31 : entry false policyP604k20h20 20 20 120166 119527 5 1291763 92401 184802 = true := by
  decide +kernel

private theorem partP604k20h20_32 : entry false policyP604k20h20 20 20 119527 119195 5 1287121 92401 184802 = true := by
  decide +kernel

private theorem partP604k20h20_33 : entry false policyP604k20h20 20 20 119195 118972 5 1284701 92401 184802 = true := by
  decide +kernel

private theorem partP604k20h20_35 : entry false policyP604k20h20 20 20 118972 112573 5 194475477546 92401 138601 = true := by
  decide +kernel

private theorem partP604k20h20_36 : entry false policyP604k20h20 20 20 112573 105194 5 217595452860 92401 138601 = true := by
  decide +kernel

private theorem partP604k20h20_37 : entry false policyP604k20h20 20 20 105194 96641 5 244559421834 92401 138601 = true := by
  decide +kernel

private theorem partP604k20h20_38 : entry false policyP604k20h20 20 20 96641 86702 5 276239381720 92401 138601 = true := by
  decide +kernel

private theorem partP604k20h20_39 : entry false policyP604k20h20 20 20 86702 75234 5 313651327902 92401 138601 = true := by
  decide +kernel

private theorem partP604k20h20_40 : entry false policyP604k20h20 20 20 75234 61653 5 357661252152 92401 138601 = true := by
  decide +kernel

private theorem partP604k20h20_41 : entry false policyP604k20h20 20 20 61653 42151 5 718776 92401 138601 = true := by
  decide +kernel

private theorem chainP604k20h20_42 : ChainAt false policyP604k20h20 20 20 42151 92401 138601 :=
  ChainAt.close (by decide +kernel : min 138601 (Maple.exteriorCost 42151) < 92401)

private theorem chainP604k20h20_40 : ChainAt false policyP604k20h20 20 20 75234 92401 138601 :=
  ChainAt.cons partP604k20h20_40 (ChainAt.cons partP604k20h20_41 (chainP604k20h20_42))

private theorem partP604k20h20_43 : entry false policyP604k20h20 20 20 118972 115479 5 30845245144 138601 184802 = true := by
  decide +kernel

private theorem partP604k20h20_44 : entry false policyP604k20h20 20 20 115479 111472 5 43209227080 138601 184802 = true := by
  decide +kernel

private theorem partP604k20h20_45 : entry false policyP604k20h20 20 20 111472 106830 5 57477205128 138601 184802 = true := by
  decide +kernel

private theorem partP604k20h20_46 : entry false policyP604k20h20 20 20 106830 101364 5 74121177824 138601 184802 = true := by
  decide +kernel

private theorem partP604k20h20_47 : entry false policyP604k20h20 20 20 101364 94873 5 93879142612 138601 184802 = true := by
  decide +kernel

private theorem partP604k20h20_48 : entry false policyP604k20h20 20 20 94873 86946 5 117577095426 138601 184802 = true := by
  decide +kernel

private theorem partP604k20h20_49 : entry false policyP604k20h20 20 20 86946 76948 5 880020 138601 184802 = true := by
  decide +kernel

private theorem partP604k20h20_50 : entry false policyP604k20h20 20 20 76948 61136 5 727032 138601 184802 = true := by
  decide +kernel

private theorem chainP604k20h20_51 : ChainAt false policyP604k20h20 20 20 61136 138601 184802 :=
  ChainAt.close (by decide +kernel : min 184802 (Maple.exteriorCost 61136) < 138601)

private theorem chainP604k20h20_48 : ChainAt false policyP604k20h20 20 20 94873 138601 184802 :=
  ChainAt.cons partP604k20h20_48 (ChainAt.cons partP604k20h20_49 (ChainAt.cons partP604k20h20_50 (chainP604k20h20_51)))

private theorem chainP604k20h20_34 : ChainAt false policyP604k20h20 20 20 118972 92401 184802 :=
  ChainAt.split (mid:=138601) (ChainAt.cons partP604k20h20_35 (ChainAt.cons partP604k20h20_36 (ChainAt.cons partP604k20h20_37 (ChainAt.cons partP604k20h20_38 (ChainAt.cons partP604k20h20_39 (chainP604k20h20_40)))))) (ChainAt.cons partP604k20h20_43 (ChainAt.cons partP604k20h20_44 (ChainAt.cons partP604k20h20_45 (ChainAt.cons partP604k20h20_46 (ChainAt.cons partP604k20h20_47 (chainP604k20h20_48))))))

private theorem chainP604k20h20_13 : ChainAt false policyP604k20h20 20 20 135061 0 184802 :=
  ChainAt.split (mid:=92401) (ChainAt.cons partP604k20h20_14 (ChainAt.cons partP604k20h20_15 (ChainAt.cons partP604k20h20_16 (ChainAt.cons partP604k20h20_17 (ChainAt.cons partP604k20h20_18 (ChainAt.cons partP604k20h20_19 (ChainAt.cons partP604k20h20_20 (ChainAt.cons partP604k20h20_21 (ChainAt.cons partP604k20h20_22 (ChainAt.cons partP604k20h20_23 (ChainAt.cons partP604k20h20_24 (ChainAt.cons partP604k20h20_25 (ChainAt.endAt partP604k20h20_26))))))))))))) (ChainAt.cons partP604k20h20_27 (ChainAt.cons partP604k20h20_28 (ChainAt.cons partP604k20h20_29 (ChainAt.cons partP604k20h20_30 (ChainAt.cons partP604k20h20_31 (ChainAt.cons partP604k20h20_32 (ChainAt.cons partP604k20h20_33 (chainP604k20h20_34))))))))

private theorem partP604k20h20_52 : entry false policyP604k20h20 20 20 150650 141912 5 1406843 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_53 : entry false policyP604k20h20 20 20 141912 135634 5 1336849 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_54 : entry false policyP604k20h20 20 20 135634 131176 5 1283245 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_55 : entry false policyP604k20h20 20 20 131176 127804 5 1243177 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_56 : entry false policyP604k20h20 20 20 127804 125267 5 1211599 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_57 : entry false policyP604k20h20 20 20 125267 123291 5 1187035 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_58 : entry false policyP604k20h20 20 20 123291 121871 5 1167375 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_59 : entry false policyP604k20h20 20 20 121871 120458 5 1152941 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_60 : entry false policyP604k20h20 20 20 120458 119418 5 1138309 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_61 : entry false policyP604k20h20 20 20 119418 118557 5 1127357 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_62 : entry false policyP604k20h20 20 20 118557 117925 5 1118169 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_63 : entry false policyP604k20h20 20 20 117925 117449 5 1111351 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_64 : entry false policyP604k20h20 20 20 117449 117078 5 1106175 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_65 : entry false policyP604k20h20 20 20 117078 116746 5 1102115 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_66 : entry false policyP604k20h20 20 20 116746 116479 5 1098463 184802 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_68 : entry false policyP604k20h20 20 20 116479 113574 5 1095510 184802 226996 = true := by
  decide +kernel

private theorem partP604k20h20_69 : entry false policyP604k20h20 20 20 113574 110020 5 1062590 184802 226996 = true := by
  decide +kernel

private theorem partP604k20h20_70 : entry false policyP604k20h20 20 20 110020 105664 5 1020040 184802 226996 = true := by
  decide +kernel

private theorem partP604k20h20_71 : entry false policyP604k20h20 20 20 105664 100270 5 963720 184802 226996 = true := by
  decide +kernel

private theorem partP604k20h20_72 : entry false policyP604k20h20 20 20 100270 92792 5 885474 184802 226996 = true := by
  decide +kernel

private theorem partP604k20h20_73 : entry false policyP604k20h20 20 20 92792 79174 5 751088 184802 226996 = true := by
  decide +kernel

private theorem chainP604k20h20_74 : ChainAt false policyP604k20h20 20 20 79174 184802 226996 :=
  ChainAt.close (by decide +kernel : min 226996 (Maple.exteriorCost 79174) < 184802)

private theorem chainP604k20h20_70 : ChainAt false policyP604k20h20 20 20 110020 184802 226996 :=
  ChainAt.cons partP604k20h20_70 (ChainAt.cons partP604k20h20_71 (ChainAt.cons partP604k20h20_72 (ChainAt.cons partP604k20h20_73 (chainP604k20h20_74))))

private theorem partP604k20h20_75 : entry false policyP604k20h20 20 20 116479 111025 5 961295 226996 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_76 : entry false policyP604k20h20 20 20 111025 103034 5 865598 226996 1000000 = true := by
  decide +kernel

private theorem partP604k20h20_77 : entry false policyP604k20h20 20 20 103034 85962 5 654188 226996 1000000 = true := by
  decide +kernel

private theorem chainP604k20h20_78 : ChainAt false policyP604k20h20 20 20 85962 226996 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 85962) < 226996)

private theorem chainP604k20h20_77 : ChainAt false policyP604k20h20 20 20 103034 226996 1000000 :=
  ChainAt.cons partP604k20h20_77 (chainP604k20h20_78)

private theorem chainP604k20h20_67 : ChainAt false policyP604k20h20 20 20 116479 184802 1000000 :=
  ChainAt.split (mid:=226996) (ChainAt.cons partP604k20h20_68 (ChainAt.cons partP604k20h20_69 (chainP604k20h20_70))) (ChainAt.cons partP604k20h20_75 (ChainAt.cons partP604k20h20_76 (chainP604k20h20_77)))

private theorem chainP604k20h20_56 : ChainAt false policyP604k20h20 20 20 127804 184802 1000000 :=
  ChainAt.cons partP604k20h20_56 (ChainAt.cons partP604k20h20_57 (ChainAt.cons partP604k20h20_58 (ChainAt.cons partP604k20h20_59 (ChainAt.cons partP604k20h20_60 (ChainAt.cons partP604k20h20_61 (ChainAt.cons partP604k20h20_62 (ChainAt.cons partP604k20h20_63 (ChainAt.cons partP604k20h20_64 (ChainAt.cons partP604k20h20_65 (ChainAt.cons partP604k20h20_66 (chainP604k20h20_67)))))))))))

private theorem chainP604k20h20_8 : ChainAt false policyP604k20h20 20 20 150650 0 1000000 :=
  ChainAt.split (mid:=184802) (ChainAt.cons partP604k20h20_9 (ChainAt.cons partP604k20h20_10 (ChainAt.cons partP604k20h20_11 (ChainAt.cons partP604k20h20_12 (chainP604k20h20_13))))) (ChainAt.cons partP604k20h20_52 (ChainAt.cons partP604k20h20_53 (ChainAt.cons partP604k20h20_54 (ChainAt.cons partP604k20h20_55 (chainP604k20h20_56)))))

private theorem coverP604k20h20 : Covers false policyP604k20h20 20 20 :=
  ChainAt.cons partP604k20h20_0 (ChainAt.cons partP604k20h20_1 (ChainAt.cons partP604k20h20_2 (ChainAt.cons partP604k20h20_3 (ChainAt.cons partP604k20h20_4 (ChainAt.cons partP604k20h20_5 (ChainAt.cons partP604k20h20_6 (ChainAt.cons partP604k20h20_7 (chainP604k20h20_8))))))))

theorem rangeP604k20h20 : Section false 604 631 20 20 :=
  section_of (p:=11014) (u:=100076) (P:=40728) coverP604k20h20 tollP604k20h20 gainP604k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
