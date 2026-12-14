module

public import Conjectures.Erdos272.PondChain

/-! Refined column bounds for boards 500 to 537, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS500k17h17 : Mid.Policy := ⟨500, 537, 37, 17, 12519, 103006, false⟩

private theorem gainS500k17h17 : WorstPoint.Gram.checkGain true 17 41731 500 38 = true := by
  decide +kernel

private theorem tollS500k17h17 : WorstPoint.crestToll policyS500k17h17 18 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS500k17h17_1 : entry true policyS500k17h17 17 17 254000 240610 4 1999 0 500000 = true := by
  decide +kernel

private theorem partS500k17h17_2 : entry true policyS500k17h17 17 17 240610 236937 4 1967083 0 500000 = true := by
  decide +kernel

private theorem partS500k17h17_4 : entry true policyS500k17h17 17 17 236937 223247 4 1952049 0 250000 = true := by
  decide +kernel

private theorem partS500k17h17_5 : entry true policyS500k17h17 17 17 223247 213531 4 1894963 0 250000 = true := by
  decide +kernel

private theorem partS500k17h17_6 : entry true policyS500k17h17 17 17 213531 209060 4 1853379 0 250000 = true := by
  decide +kernel

private theorem partS500k17h17_7 : entry true policyS500k17h17 17 17 209060 207225 5 1833925 0 250000 = true := by
  decide +kernel

private theorem partS500k17h17_9 : entry true policyS500k17h17 17 17 207225 196400 4 1825881 0 125000 = true := by
  decide +kernel

private theorem partS500k17h17_10 : entry true policyS500k17h17 17 17 196400 189040 4 1777683 0 125000 = true := by
  decide +kernel

private theorem partS500k17h17_11 : entry true policyS500k17h17 17 17 189040 184295 5 1744151 0 125000 = true := by
  decide +kernel

private theorem partS500k17h17_12 : entry true policyS500k17h17 17 17 184295 179405 5 1722185 0 125000 = true := by
  decide +kernel

private theorem partS500k17h17_13 : entry true policyS500k17h17 17 17 179405 175780 5 1699251 0 125000 = true := by
  decide +kernel

private theorem partS500k17h17_14 : entry true policyS500k17h17 17 17 175780 173698 5 1682047 0 125000 = true := by
  decide +kernel

private theorem partS500k17h17_15 : entry true policyS500k17h17 17 17 173698 171733 5 1672085 0 125000 = true := by
  decide +kernel

private theorem partS500k17h17_16 : entry true policyS500k17h17 17 17 171733 169871 5 1662629 0 125000 = true := by
  decide +kernel

private theorem partS500k17h17_18 : entry true policyS500k17h17 17 17 169871 159638 5 1653619 0 62500 = true := by
  decide +kernel

private theorem partS500k17h17_19 : entry true policyS500k17h17 17 17 159638 151577 5 1603191 0 62500 = true := by
  decide +kernel

private theorem partS500k17h17_20 : entry true policyS500k17h17 17 17 151577 145105 5 1562317 0 62500 = true := by
  decide +kernel

private theorem partS500k17h17_21 : entry true policyS500k17h17 17 17 145105 140159 5 1528709 0 62500 = true := by
  decide +kernel

private theorem partS500k17h17_22 : entry true policyS500k17h17 17 17 140159 136130 5 1502515 0 62500 = true := by
  decide +kernel

private theorem partS500k17h17_23 : entry true policyS500k17h17 17 17 136130 133305 5 1480833 0 62500 = true := by
  decide +kernel

private theorem partS500k17h17_24 : entry true policyS500k17h17 17 17 133305 130902 5 1465441 0 62500 = true := by
  decide +kernel

private theorem partS500k17h17_25 : entry true policyS500k17h17 17 17 130902 129249 5 1452217 0 62500 = true := by
  decide +kernel

private theorem partS500k17h17_27 : entry true policyS500k17h17 17 17 129249 122928 5 1443051 0 31250 = true := by
  decide +kernel

private theorem partS500k17h17_28 : entry true policyS500k17h17 17 17 122928 117426 5 1407445 0 31250 = true := by
  decide +kernel

private theorem partS500k17h17_29 : entry true policyS500k17h17 17 17 117426 110851 5 508403884102 0 31250 = true := by
  decide +kernel

private theorem partS500k17h17_30 : entry true policyS500k17h17 17 17 110851 101154 5 532913869684 0 31250 = true := by
  decide +kernel

private theorem partS500k17h17_31 : entry true policyS500k17h17 17 17 101154 87259 5 569585846774 0 31250 = true := by
  decide +kernel

private theorem partS500k17h17_32 : entry true policyS500k17h17 17 17 87259 68321 5 623279809864 0 31250 = true := by
  decide +kernel

private theorem partS500k17h17_33 : entry true policyS500k17h17 17 17 68321 43874 5 698819749350 0 31250 = true := by
  decide +kernel

private theorem partS500k17h17_34 : entry true policyS500k17h17 17 17 43874 12738 5 800849643694 0 31250 = true := by
  decide +kernel

private theorem partS500k17h17_35 : entry true policyS500k17h17 17 17 12738 0 2 456452 0 31250 = true := by
  decide +kernel

private theorem chainS500k17h17_27 : ChainAt true policyS500k17h17 17 17 129249 0 31250 :=
  ChainAt.cons partS500k17h17_27 (ChainAt.cons partS500k17h17_28 (ChainAt.cons partS500k17h17_29 (ChainAt.cons partS500k17h17_30 (ChainAt.cons partS500k17h17_31 (ChainAt.cons partS500k17h17_32 (ChainAt.cons partS500k17h17_33 (ChainAt.cons partS500k17h17_34 (ChainAt.endAt partS500k17h17_35))))))))

private theorem partS500k17h17_36 : entry true policyS500k17h17 17 17 129249 119319 5 1417277 31250 62500 = true := by
  decide +kernel

private theorem partS500k17h17_37 : entry true policyS500k17h17 17 17 119319 111181 5 1357079 31250 62500 = true := by
  decide +kernel

private theorem partS500k17h17_38 : entry true policyS500k17h17 17 17 111181 101899 5 416561722124 31250 62500 = true := by
  decide +kernel

private theorem partS500k17h17_39 : entry true policyS500k17h17 17 17 101899 89190 5 451107695166 31250 62500 = true := by
  decide +kernel

private theorem partS500k17h17_40 : entry true policyS500k17h17 17 17 89190 71992 5 499337653550 31250 62500 = true := by
  decide +kernel

private theorem partS500k17h17_41 : entry true policyS500k17h17 17 17 71992 50308 5 566437585660 31250 62500 = true := by
  decide +kernel

private theorem partS500k17h17_42 : entry true policyS500k17h17 17 17 50308 23316 5 654361469414 31250 62500 = true := by
  decide +kernel

private theorem partS500k17h17_43 : entry true policyS500k17h17 17 17 23316 0 3 423818 31250 62500 = true := by
  decide +kernel

private theorem chainS500k17h17_36 : ChainAt true policyS500k17h17 17 17 129249 31250 62500 :=
  ChainAt.cons partS500k17h17_36 (ChainAt.cons partS500k17h17_37 (ChainAt.cons partS500k17h17_38 (ChainAt.cons partS500k17h17_39 (ChainAt.cons partS500k17h17_40 (ChainAt.cons partS500k17h17_41 (ChainAt.cons partS500k17h17_42 (ChainAt.endAt partS500k17h17_43)))))))

private theorem chainS500k17h17_26 : ChainAt true policyS500k17h17 17 17 129249 0 62500 :=
  ChainAt.split (mid:=31250) (chainS500k17h17_27) (chainS500k17h17_36)

private theorem partS500k17h17_44 : entry true policyS500k17h17 17 17 169871 156696 5 1624513 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_45 : entry true policyS500k17h17 17 17 156696 146149 5 1552241 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_46 : entry true policyS500k17h17 17 17 146149 137972 5 1491621 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_47 : entry true policyS500k17h17 17 17 137972 129164 5 1442701 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_48 : entry true policyS500k17h17 17 17 129164 120533 5 1387877 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_49 : entry true policyS500k17h17 17 17 120533 114585 5 1331731 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_50 : entry true policyS500k17h17 17 17 114585 109686 5 1291461 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_51 : entry true policyS500k17h17 17 17 109686 105903 5 1257211 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_52 : entry true policyS500k17h17 17 17 105903 101765 5 322197552230 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_53 : entry true policyS500k17h17 17 17 101765 96289 5 337451536968 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_54 : entry true policyS500k17h17 17 17 96289 89156 5 357805515544 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_55 : entry true policyS500k17h17 17 17 89156 80139 5 384609485238 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_56 : entry true policyS500k17h17 17 17 80139 69424 5 418989442212 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_57 : entry true policyS500k17h17 17 17 69424 55569 5 921462 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_58 : entry true policyS500k17h17 17 17 55569 35502 5 766184 62500 125000 = true := by
  decide +kernel

private theorem partS500k17h17_59 : entry true policyS500k17h17 17 17 35502 0 5 419236 62500 125000 = true := by
  decide +kernel

private theorem chainS500k17h17_53 : ChainAt true policyS500k17h17 17 17 101765 62500 125000 :=
  ChainAt.cons partS500k17h17_53 (ChainAt.cons partS500k17h17_54 (ChainAt.cons partS500k17h17_55 (ChainAt.cons partS500k17h17_56 (ChainAt.cons partS500k17h17_57 (ChainAt.cons partS500k17h17_58 (ChainAt.endAt partS500k17h17_59))))))

private theorem chainS500k17h17_17 : ChainAt true policyS500k17h17 17 17 169871 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS500k17h17_18 (ChainAt.cons partS500k17h17_19 (ChainAt.cons partS500k17h17_20 (ChainAt.cons partS500k17h17_21 (ChainAt.cons partS500k17h17_22 (ChainAt.cons partS500k17h17_23 (ChainAt.cons partS500k17h17_24 (ChainAt.cons partS500k17h17_25 (chainS500k17h17_26))))))))) (ChainAt.cons partS500k17h17_44 (ChainAt.cons partS500k17h17_45 (ChainAt.cons partS500k17h17_46 (ChainAt.cons partS500k17h17_47 (ChainAt.cons partS500k17h17_48 (ChainAt.cons partS500k17h17_49 (ChainAt.cons partS500k17h17_50 (ChainAt.cons partS500k17h17_51 (ChainAt.cons partS500k17h17_52 (chainS500k17h17_53))))))))))

private theorem chainS500k17h17_13 : ChainAt true policyS500k17h17 17 17 179405 0 125000 :=
  ChainAt.cons partS500k17h17_13 (ChainAt.cons partS500k17h17_14 (ChainAt.cons partS500k17h17_15 (ChainAt.cons partS500k17h17_16 (chainS500k17h17_17))))

private theorem partS500k17h17_60 : entry true policyS500k17h17 17 17 207225 190334 4 1797111 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_61 : entry true policyS500k17h17 17 17 190334 178833 5 1706843 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_62 : entry true policyS500k17h17 17 17 178833 169526 5 1642023 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_63 : entry true policyS500k17h17 17 17 169526 162532 5 1587261 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_64 : entry true policyS500k17h17 17 17 162532 157066 5 1544581 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_65 : entry true policyS500k17h17 17 17 157066 152808 5 1510213 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_66 : entry true policyS500k17h17 17 17 152808 146935 5 1482775 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_67 : entry true policyS500k17h17 17 17 146935 139372 5 1443893 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_68 : entry true policyS500k17h17 17 17 139372 132466 5 1391863 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_69 : entry true policyS500k17h17 17 17 132466 127637 5 1342179 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_70 : entry true policyS500k17h17 17 17 127637 123777 5 1306045 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_71 : entry true policyS500k17h17 17 17 123777 120251 5 1276243 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_72 : entry true policyS500k17h17 17 17 120251 117907 5 1248237 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_73 : entry true policyS500k17h17 17 17 117907 115647 5 1229175 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_74 : entry true policyS500k17h17 17 17 115647 113950 5 1210435 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_75 : entry true policyS500k17h17 17 17 113950 112198 5 1196119 125000 250000 = true := by
  decide +kernel

private theorem partS500k17h17_77 : entry true policyS500k17h17 17 17 112198 105595 5 1181105 125000 187500 = true := by
  decide +kernel

private theorem partS500k17h17_78 : entry true policyS500k17h17 17 17 105595 101146 5 1122193 125000 187500 = true := by
  decide +kernel

private theorem partS500k17h17_79 : entry true policyS500k17h17 17 17 101146 97794 5 1080129 125000 187500 = true := by
  decide +kernel

private theorem partS500k17h17_80 : entry true policyS500k17h17 17 17 97794 94592 5 127699174662 125000 187500 = true := by
  decide +kernel

private theorem partS500k17h17_81 : entry true policyS500k17h17 17 17 94592 90328 5 1013930 125000 187500 = true := by
  decide +kernel

private theorem partS500k17h17_82 : entry true policyS500k17h17 17 17 90328 84165 5 967566 125000 187500 = true := by
  decide +kernel

private theorem partS500k17h17_83 : entry true policyS500k17h17 17 17 84165 75394 5 894642 125000 187500 = true := by
  decide +kernel

private theorem partS500k17h17_84 : entry true policyS500k17h17 17 17 75394 61031 5 773464 125000 187500 = true := by
  decide +kernel

private theorem partS500k17h17_85 : entry true policyS500k17h17 17 17 61031 33126 5 265334717810 125000 187500 = true := by
  decide +kernel

private theorem chainS500k17h17_86 : ChainAt true policyS500k17h17 17 17 33126 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 33126) < 125000)

private theorem chainS500k17h17_78 : ChainAt true policyS500k17h17 17 17 105595 125000 187500 :=
  ChainAt.cons partS500k17h17_78 (ChainAt.cons partS500k17h17_79 (ChainAt.cons partS500k17h17_80 (ChainAt.cons partS500k17h17_81 (ChainAt.cons partS500k17h17_82 (ChainAt.cons partS500k17h17_83 (ChainAt.cons partS500k17h17_84 (ChainAt.cons partS500k17h17_85 (chainS500k17h17_86))))))))

private theorem partS500k17h17_87 : entry true policyS500k17h17 17 17 112198 101871 5 1040149 187500 250000 = true := by
  decide +kernel

private theorem partS500k17h17_88 : entry true policyS500k17h17 17 17 101871 91832 5 900157 187500 250000 = true := by
  decide +kernel

private theorem partS500k17h17_89 : entry true policyS500k17h17 17 17 91832 76281 5 711568 187500 250000 = true := by
  decide +kernel

private theorem chainS500k17h17_90 : ChainAt true policyS500k17h17 17 17 76281 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 76281) < 187500)

private theorem chainS500k17h17_88 : ChainAt true policyS500k17h17 17 17 101871 187500 250000 :=
  ChainAt.cons partS500k17h17_88 (ChainAt.cons partS500k17h17_89 (chainS500k17h17_90))

private theorem chainS500k17h17_76 : ChainAt true policyS500k17h17 17 17 112198 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partS500k17h17_77 (chainS500k17h17_78)) (ChainAt.cons partS500k17h17_87 (chainS500k17h17_88))

private theorem chainS500k17h17_64 : ChainAt true policyS500k17h17 17 17 162532 125000 250000 :=
  ChainAt.cons partS500k17h17_64 (ChainAt.cons partS500k17h17_65 (ChainAt.cons partS500k17h17_66 (ChainAt.cons partS500k17h17_67 (ChainAt.cons partS500k17h17_68 (ChainAt.cons partS500k17h17_69 (ChainAt.cons partS500k17h17_70 (ChainAt.cons partS500k17h17_71 (ChainAt.cons partS500k17h17_72 (ChainAt.cons partS500k17h17_73 (ChainAt.cons partS500k17h17_74 (ChainAt.cons partS500k17h17_75 (chainS500k17h17_76))))))))))))

private theorem chainS500k17h17_8 : ChainAt true policyS500k17h17 17 17 207225 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partS500k17h17_9 (ChainAt.cons partS500k17h17_10 (ChainAt.cons partS500k17h17_11 (ChainAt.cons partS500k17h17_12 (chainS500k17h17_13))))) (ChainAt.cons partS500k17h17_60 (ChainAt.cons partS500k17h17_61 (ChainAt.cons partS500k17h17_62 (ChainAt.cons partS500k17h17_63 (chainS500k17h17_64)))))

private theorem partS500k17h17_91 : entry true policyS500k17h17 17 17 236937 208141 4 1933635 250000 500000 = true := by
  decide +kernel

private theorem partS500k17h17_92 : entry true policyS500k17h17 17 17 208141 195131 4 1762085 250000 500000 = true := by
  decide +kernel

private theorem partS500k17h17_93 : entry true policyS500k17h17 17 17 195131 186478 5 1676367 250000 500000 = true := by
  decide +kernel

private theorem partS500k17h17_94 : entry true policyS500k17h17 17 17 186478 181560 5 1615699 250000 500000 = true := by
  decide +kernel

private theorem partS500k17h17_95 : entry true policyS500k17h17 17 17 181560 173546 5 1579693 250000 500000 = true := by
  decide +kernel

private theorem partS500k17h17_96 : entry true policyS500k17h17 17 17 173546 160280 5 1518281 250000 500000 = true := by
  decide +kernel

private theorem partS500k17h17_97 : entry true policyS500k17h17 17 17 160280 145043 5 1407487 250000 500000 = true := by
  decide +kernel

private theorem partS500k17h17_98 : entry true policyS500k17h17 17 17 145043 128827 5 1260441 250000 500000 = true := by
  decide +kernel

private theorem partS500k17h17_99 : entry true policyS500k17h17 17 17 128827 110372 5 1062883 250000 500000 = true := by
  decide +kernel

private theorem partS500k17h17_100 : entry true policyS500k17h17 17 17 110372 84455 6 631303 250000 500000 = true := by
  decide +kernel

private theorem chainS500k17h17_101 : ChainAt true policyS500k17h17 17 17 84455 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 84455) < 250000)

private theorem chainS500k17h17_100 : ChainAt true policyS500k17h17 17 17 110372 250000 500000 :=
  ChainAt.cons partS500k17h17_100 (chainS500k17h17_101)

private theorem chainS500k17h17_3 : ChainAt true policyS500k17h17 17 17 236937 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS500k17h17_4 (ChainAt.cons partS500k17h17_5 (ChainAt.cons partS500k17h17_6 (ChainAt.cons partS500k17h17_7 (chainS500k17h17_8))))) (ChainAt.cons partS500k17h17_91 (ChainAt.cons partS500k17h17_92 (ChainAt.cons partS500k17h17_93 (ChainAt.cons partS500k17h17_94 (ChainAt.cons partS500k17h17_95 (ChainAt.cons partS500k17h17_96 (ChainAt.cons partS500k17h17_97 (ChainAt.cons partS500k17h17_98 (ChainAt.cons partS500k17h17_99 (chainS500k17h17_100))))))))))

private theorem partS500k17h17_102 : entry true policyS500k17h17 17 17 254000 220865 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS500k17h17_103 : entry true policyS500k17h17 17 17 220865 180380 5 1735645 500000 1000000 = true := by
  decide +kernel

private theorem chainS500k17h17_104 : ChainAt true policyS500k17h17 17 17 180380 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 180380) < 500000)

private theorem chainS500k17h17_0 : ChainAt true policyS500k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS500k17h17_1 (ChainAt.cons partS500k17h17_2 (chainS500k17h17_3))) (ChainAt.cons partS500k17h17_102 (ChainAt.cons partS500k17h17_103 (chainS500k17h17_104)))

private theorem coverS500k17h17 : Covers true policyS500k17h17 17 17 :=
  chainS500k17h17_0

theorem rangeS500k17h17 : Section true 500 537 17 17 :=
  section_of (N:=500) (M:=537) (k:=17) (H:=17) (p:=12519) (u:=103006) (P:=41731) coverS500k17h17 tollS500k17h17 gainS500k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondCheck
