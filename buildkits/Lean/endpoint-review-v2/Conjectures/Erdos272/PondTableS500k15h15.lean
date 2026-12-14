module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 537, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k15h15 : Mid.Policy := ⟨500, 537, 37, 15, 11697, 100420, false⟩

private theorem gainS500k15h15 : WorstPoint.Gram.checkGain true 15 36175 500 38 = true := by
  decide +kernel

private theorem tollS500k15h15 : WorstPoint.crestToll policyS500k15h15 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k15h15_1 : entry true policyS500k15h15 15 15 254000 236691 3 1999 0 500000 = true := by
  decide +kernel

private theorem partS500k15h15_2 : entry true policyS500k15h15 15 15 236691 230000 3 1951037 0 500000 = true := by
  decide +kernel

private theorem partS500k15h15_3 : entry true policyS500k15h15 15 15 230000 226756 4 1923335 0 500000 = true := by
  decide +kernel

private theorem partS500k15h15_5 : entry true policyS500k15h15 15 15 226756 210371 4 1909759 0 250000 = true := by
  decide +kernel

private theorem partS500k15h15_6 : entry true policyS500k15h15 15 15 210371 201617 4 1839651 0 250000 = true := by
  decide +kernel

private theorem partS500k15h15_7 : entry true policyS500k15h15 15 15 201617 195685 4 1801073 0 250000 = true := by
  decide +kernel

private theorem partS500k15h15_8 : entry true policyS500k15h15 15 15 195685 192492 4 1774453 0 250000 = true := by
  decide +kernel

private theorem partS500k15h15_9 : entry true policyS500k15h15 15 15 192492 190841 4 1759959 0 250000 = true := by
  decide +kernel

private theorem partS500k15h15_11 : entry true policyS500k15h15 15 15 190841 178485 4 1752417 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_12 : entry true policyS500k15h15 15 15 178485 167717 4 1694901 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_13 : entry true policyS500k15h15 15 15 167717 159482 4 1643133 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_14 : entry true policyS500k15h15 15 15 159482 153129 4 1602409 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_15 : entry true policyS500k15h15 15 15 153129 148287 4 1570271 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_16 : entry true policyS500k15h15 15 15 148287 144028 4 1545325 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_17 : entry true policyS500k15h15 15 15 144028 141081 4 1523043 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_18 : entry true policyS500k15h15 15 15 141081 138474 4 1507433 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_19 : entry true policyS500k15h15 15 15 138474 136436 4 1493485 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_20 : entry true policyS500k15h15 15 15 136436 134643 4 1482491 0 125000 = true := by
  decide +kernel

private theorem partS500k15h15_22 : entry true policyS500k15h15 15 15 134643 123687 4 1472751 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_23 : entry true policyS500k15h15 15 15 123687 113212 4 1411769 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_24 : entry true policyS500k15h15 15 15 113212 102747 4 1350881 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_25 : entry true policyS500k15h15 15 15 102747 95657 4 1287169 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_26 : entry true policyS500k15h15 15 15 95657 90317 5 1242141 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_27 : entry true policyS500k15h15 15 15 90317 85340 5 1207113 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_28 : entry true policyS500k15h15 15 15 85340 81222 5 1173523 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_29 : entry true policyS500k15h15 15 15 81222 77802 5 1144981 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_30 : entry true policyS500k15h15 15 15 77802 75263 5 1120723 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_31 : entry true policyS500k15h15 15 15 75263 73060 5 1102367 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_32 : entry true policyS500k15h15 15 15 73060 71579 5 1086187 0 62500 = true := by
  decide +kernel

private theorem partS500k15h15_34 : entry true policyS500k15h15 15 15 71579 67945 5 1075173 0 31250 = true := by
  decide +kernel

private theorem partS500k15h15_35 : entry true policyS500k15h15 15 15 67945 65329 5 1047653 0 31250 = true := by
  decide +kernel

private theorem partS500k15h15_36 : entry true policyS500k15h15 15 15 65329 63382 5 1027383 0 31250 = true := by
  decide +kernel

private theorem partS500k15h15_38 : entry true policyS500k15h15 15 15 63382 59086 4 785047797078 0 15625 = true := by
  decide +kernel

private theorem partS500k15h15_39 : entry true policyS500k15h15 15 15 59086 52414 4 803403780708 0 15625 = true := by
  decide +kernel

private theorem partS500k15h15_40 : entry true policyS500k15h15 15 15 52414 41907 4 832273753038 0 15625 = true := by
  decide +kernel

private theorem partS500k15h15_41 : entry true policyS500k15h15 15 15 41907 25342 4 878681702528 0 15625 = true := by
  decide +kernel

private theorem partS500k15h15_42 : entry true policyS500k15h15 15 15 25342 0 4 954401596168 0 15625 = true := by
  decide +kernel

private theorem chainS500k15h15_41 : ChainAt true policyS500k15h15 15 15 41907 0 15625 :=
  ChainAt.cons partS500k15h15_41 (ChainAt.endAt partS500k15h15_42)

private theorem partS500k15h15_43 : entry true policyS500k15h15 15 15 63382 60549 4 725161704856 15625 31250 = true := by
  decide +kernel

private theorem partS500k15h15_44 : entry true policyS500k15h15 15 15 60549 56149 4 737129692488 15625 31250 = true := by
  decide +kernel

private theorem partS500k15h15_45 : entry true policyS500k15h15 15 15 56149 49363 4 755867672094 15625 31250 = true := by
  decide +kernel

private theorem partS500k15h15_46 : entry true policyS500k15h15 15 15 49363 38867 4 785141637348 15625 31250 = true := by
  decide +kernel

private theorem partS500k15h15_47 : entry true policyS500k15h15 15 15 38867 22320 4 831359573192 15625 31250 = true := by
  decide +kernel

private theorem partS500k15h15_48 : entry true policyS500k15h15 15 15 22320 0 3 519052 15625 31250 = true := by
  decide +kernel

private theorem chainS500k15h15_46 : ChainAt true policyS500k15h15 15 15 49363 15625 31250 :=
  ChainAt.cons partS500k15h15_46 (ChainAt.cons partS500k15h15_47 (ChainAt.endAt partS500k15h15_48))

private theorem chainS500k15h15_37 : ChainAt true policyS500k15h15 15 15 63382 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partS500k15h15_38 (ChainAt.cons partS500k15h15_39 (ChainAt.cons partS500k15h15_40 (chainS500k15h15_41)))) (ChainAt.cons partS500k15h15_43 (ChainAt.cons partS500k15h15_44 (ChainAt.cons partS500k15h15_45 (chainS500k15h15_46))))

private theorem partS500k15h15_49 : entry true policyS500k15h15 15 15 71579 65693 5 1015747 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_50 : entry true policyS500k15h15 15 15 65693 61518 5 964717 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_51 : entry true policyS500k15h15 15 15 61518 58509 5 926685 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_52 : entry true policyS500k15h15 15 15 58509 56265 5 898195 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_53 : entry true policyS500k15h15 15 15 56265 54641 4 695655571948 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_54 : entry true policyS500k15h15 15 15 54641 52268 4 702549562616 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_55 : entry true policyS500k15h15 15 15 52268 48775 4 712671548412 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_56 : entry true policyS500k15h15 15 15 48775 43616 4 727669526132 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_57 : entry true policyS500k15h15 15 15 43616 35139 4 739634 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_58 : entry true policyS500k15h15 15 15 35139 19462 4 629756 31250 62500 = true := by
  decide +kernel

private theorem partS500k15h15_59 : entry true policyS500k15h15 15 15 19462 0 3 323036 31250 62500 = true := by
  decide +kernel

private theorem chainS500k15h15_56 : ChainAt true policyS500k15h15 15 15 48775 31250 62500 :=
  ChainAt.cons partS500k15h15_56 (ChainAt.cons partS500k15h15_57 (ChainAt.cons partS500k15h15_58 (ChainAt.endAt partS500k15h15_59)))

private theorem chainS500k15h15_33 : ChainAt true policyS500k15h15 15 15 71579 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partS500k15h15_34 (ChainAt.cons partS500k15h15_35 (ChainAt.cons partS500k15h15_36 (chainS500k15h15_37)))) (ChainAt.cons partS500k15h15_49 (ChainAt.cons partS500k15h15_50 (ChainAt.cons partS500k15h15_51 (ChainAt.cons partS500k15h15_52 (ChainAt.cons partS500k15h15_53 (ChainAt.cons partS500k15h15_54 (ChainAt.cons partS500k15h15_55 (chainS500k15h15_56))))))))

private theorem chainS500k15h15_27 : ChainAt true policyS500k15h15 15 15 90317 0 62500 :=
  ChainAt.cons partS500k15h15_27 (ChainAt.cons partS500k15h15_28 (ChainAt.cons partS500k15h15_29 (ChainAt.cons partS500k15h15_30 (ChainAt.cons partS500k15h15_31 (ChainAt.cons partS500k15h15_32 (chainS500k15h15_33))))))

private theorem partS500k15h15_60 : entry true policyS500k15h15 15 15 134643 116317 4 1422253 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_61 : entry true policyS500k15h15 15 15 116317 102597 4 1303329 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_62 : entry true policyS500k15h15 15 15 102597 92978 4 1205723 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_63 : entry true policyS500k15h15 15 15 92978 85190 5 1131637 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_64 : entry true policyS500k15h15 15 15 85190 78586 5 1067373 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_65 : entry true policyS500k15h15 15 15 78586 73405 5 1009207 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_66 : entry true policyS500k15h15 15 15 73405 69578 5 960727 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_67 : entry true policyS500k15h15 15 15 69578 66371 5 923017 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_68 : entry true policyS500k15h15 15 15 66371 63996 5 889977 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_69 : entry true policyS500k15h15 15 15 63996 62201 5 864551 62500 125000 = true := by
  decide +kernel

private theorem partS500k15h15_71 : entry true policyS500k15h15 15 15 62201 57149 5 844733 62500 93750 = true := by
  decide +kernel

private theorem partS500k15h15_72 : entry true policyS500k15h15 15 15 57149 53525 5 785753 62500 93750 = true := by
  decide +kernel

private theorem partS500k15h15_73 : entry true policyS500k15h15 15 15 53525 50981 5 739941 62500 93750 = true := by
  decide +kernel

private theorem partS500k15h15_74 : entry true policyS500k15h15 15 15 50981 47844 5 705606 62500 93750 = true := by
  decide +kernel

private theorem partS500k15h15_75 : entry true policyS500k15h15 15 15 47844 42304 4 660216 62500 93750 = true := by
  decide +kernel

private theorem partS500k15h15_76 : entry true policyS500k15h15 15 15 42304 31321 4 568736 62500 93750 = true := by
  decide +kernel

private theorem partS500k15h15_77 : entry true policyS500k15h15 15 15 31321 5984 5 633516892982 62500 93750 = true := by
  decide +kernel

private theorem chainS500k15h15_78 : ChainAt true policyS500k15h15 15 15 5984 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 5984) < 62500)

private theorem partS500k15h15_79 : entry true policyS500k15h15 15 15 62201 55257 5 722003 93750 125000 = true := by
  decide +kernel

private theorem partS500k15h15_80 : entry true policyS500k15h15 15 15 55257 48394 5 603925 93750 125000 = true := by
  decide +kernel

private theorem partS500k15h15_81 : entry true policyS500k15h15 15 15 48394 36684 5 445634881980 93750 125000 = true := by
  decide +kernel

private theorem chainS500k15h15_82 : ChainAt true policyS500k15h15 15 15 36684 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 36684) < 93750)

private theorem chainS500k15h15_70 : ChainAt true policyS500k15h15 15 15 62201 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partS500k15h15_71 (ChainAt.cons partS500k15h15_72 (ChainAt.cons partS500k15h15_73 (ChainAt.cons partS500k15h15_74 (ChainAt.cons partS500k15h15_75 (ChainAt.cons partS500k15h15_76 (ChainAt.cons partS500k15h15_77 (chainS500k15h15_78)))))))) (ChainAt.cons partS500k15h15_79 (ChainAt.cons partS500k15h15_80 (ChainAt.cons partS500k15h15_81 (chainS500k15h15_82))))

private theorem chainS500k15h15_65 : ChainAt true policyS500k15h15 15 15 78586 62500 125000 :=
  ChainAt.cons partS500k15h15_65 (ChainAt.cons partS500k15h15_66 (ChainAt.cons partS500k15h15_67 (ChainAt.cons partS500k15h15_68 (ChainAt.cons partS500k15h15_69 (chainS500k15h15_70)))))

private theorem chainS500k15h15_21 : ChainAt true policyS500k15h15 15 15 134643 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS500k15h15_22 (ChainAt.cons partS500k15h15_23 (ChainAt.cons partS500k15h15_24 (ChainAt.cons partS500k15h15_25 (ChainAt.cons partS500k15h15_26 (chainS500k15h15_27)))))) (ChainAt.cons partS500k15h15_60 (ChainAt.cons partS500k15h15_61 (ChainAt.cons partS500k15h15_62 (ChainAt.cons partS500k15h15_63 (ChainAt.cons partS500k15h15_64 (chainS500k15h15_65))))))

private theorem chainS500k15h15_13 : ChainAt true policyS500k15h15 15 15 167717 0 125000 :=
  ChainAt.cons partS500k15h15_13 (ChainAt.cons partS500k15h15_14 (ChainAt.cons partS500k15h15_15 (ChainAt.cons partS500k15h15_16 (ChainAt.cons partS500k15h15_17 (ChainAt.cons partS500k15h15_18 (ChainAt.cons partS500k15h15_19 (ChainAt.cons partS500k15h15_20 (chainS500k15h15_21))))))))

private theorem partS500k15h15_83 : entry true policyS500k15h15 15 15 190841 172904 4 1709635 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_84 : entry true policyS500k15h15 15 15 172904 158095 4 1607393 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_85 : entry true policyS500k15h15 15 15 158095 146064 4 1516755 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_86 : entry true policyS500k15h15 15 15 146064 130457 4 1438017 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_87 : entry true policyS500k15h15 15 15 130457 116538 4 1327295 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_88 : entry true policyS500k15h15 15 15 116538 106696 4 1217867 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_89 : entry true policyS500k15h15 15 15 106696 98729 4 1132291 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_90 : entry true policyS500k15h15 15 15 98729 91265 5 1056353 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_91 : entry true policyS500k15h15 15 15 91265 83062 5 978009 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_92 : entry true policyS500k15h15 15 15 83062 73607 5 880695 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_93 : entry true policyS500k15h15 15 15 73607 62593 5 745117 125000 250000 = true := by
  decide +kernel

private theorem partS500k15h15_94 : entry true policyS500k15h15 15 15 62593 48498 5 507961 125000 250000 = true := by
  decide +kernel

private theorem chainS500k15h15_95 : ChainAt true policyS500k15h15 15 15 48498 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 48498) < 125000)

private theorem chainS500k15h15_85 : ChainAt true policyS500k15h15 15 15 158095 125000 250000 :=
  ChainAt.cons partS500k15h15_85 (ChainAt.cons partS500k15h15_86 (ChainAt.cons partS500k15h15_87 (ChainAt.cons partS500k15h15_88 (ChainAt.cons partS500k15h15_89 (ChainAt.cons partS500k15h15_90 (ChainAt.cons partS500k15h15_91 (ChainAt.cons partS500k15h15_92 (ChainAt.cons partS500k15h15_93 (ChainAt.cons partS500k15h15_94 (chainS500k15h15_95))))))))))

private theorem chainS500k15h15_10 : ChainAt true policyS500k15h15 15 15 190841 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS500k15h15_11 (ChainAt.cons partS500k15h15_12 (chainS500k15h15_13))) (ChainAt.cons partS500k15h15_83 (ChainAt.cons partS500k15h15_84 (chainS500k15h15_85)))

private theorem partS500k15h15_96 : entry true policyS500k15h15 15 15 226756 198277 4 1875439 250000 500000 = true := by
  decide +kernel

private theorem partS500k15h15_97 : entry true policyS500k15h15 15 15 198277 183247 4 1697659 250000 500000 = true := by
  decide +kernel

private theorem partS500k15h15_98 : entry true policyS500k15h15 15 15 183247 169473 4 1592179 250000 500000 = true := by
  decide +kernel

private theorem partS500k15h15_99 : entry true policyS500k15h15 15 15 169473 147725 4 1485597 250000 500000 = true := by
  decide +kernel

private theorem partS500k15h15_100 : entry true policyS500k15h15 15 15 147725 124120 4 1288329 250000 500000 = true := by
  decide +kernel

private theorem partS500k15h15_101 : entry true policyS500k15h15 15 15 124120 97674 4 990717 250000 500000 = true := by
  decide +kernel

private theorem chainS500k15h15_102 : ChainAt true policyS500k15h15 15 15 97674 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 97674) < 250000)

private theorem chainS500k15h15_4 : ChainAt true policyS500k15h15 15 15 226756 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k15h15_5 (ChainAt.cons partS500k15h15_6 (ChainAt.cons partS500k15h15_7 (ChainAt.cons partS500k15h15_8 (ChainAt.cons partS500k15h15_9 (chainS500k15h15_10)))))) (ChainAt.cons partS500k15h15_96 (ChainAt.cons partS500k15h15_97 (ChainAt.cons partS500k15h15_98 (ChainAt.cons partS500k15h15_99 (ChainAt.cons partS500k15h15_100 (ChainAt.cons partS500k15h15_101 (chainS500k15h15_102)))))))

private theorem partS500k15h15_103 : entry true policyS500k15h15 15 15 254000 214666 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS500k15h15_104 : entry true policyS500k15h15 15 15 214666 167684 4 1664287 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k15h15_105 : ChainAt true policyS500k15h15 15 15 167684 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 167684) < 500000)

private theorem chainS500k15h15_0 : ChainAt true policyS500k15h15 15 15 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k15h15_1 (ChainAt.cons partS500k15h15_2 (ChainAt.cons partS500k15h15_3 (chainS500k15h15_4)))) (ChainAt.cons partS500k15h15_103 (ChainAt.cons partS500k15h15_104 (chainS500k15h15_105)))

private theorem coverS500k15h15 : Covers true policyS500k15h15 15 15 :=
  chainS500k15h15_0

theorem rangeS500k15h15 : Section true 500 537 15 15 :=
  section_of (N:=500) (M:=537) (k:=15) (H:=15) (p:=11697) (u:=100420) (P:=36175) coverS500k15h15 tollS500k15h15 gainS500k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
