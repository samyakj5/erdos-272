module

public import Conjectures.Erdos272.BarChain

/-! Refined column bounds for boards 475 to 499, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyS475k16h16 : Mid.Policy := ⟨475, 499, 36, 16, 12664, 102696, false⟩

private theorem gainS475k16h16 : WorstPoint.Gram.checkGain true 16 38527 475 25 = true := by
  decide +kernel

private theorem tollS475k16h16 : WorstPoint.crestToll policyS475k16h16 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS475k16h16_1 : entry true policyS475k16h16 16 16 254000 240875 4 1999 0 500000 = true := by
  decide +kernel

private theorem partS475k16h16_2 : entry true policyS475k16h16 16 16 240875 235965 4 6055974217 0 500000 = true := by
  decide +kernel

private theorem partS475k16h16_3 : entry true policyS475k16h16 16 16 235965 231687 4 6053954103 0 500000 = true := by
  decide +kernel

private theorem partS475k16h16_4 : entry true policyS475k16h16 16 16 231687 228297 4 6055936411 0 500000 = true := by
  decide +kernel

private theorem partS475k16h16_6 : entry true policyS475k16h16 16 16 228297 211437 4 5853922071 0 250000 = true := by
  decide +kernel

private theorem partS475k16h16_7 : entry true policyS475k16h16 16 16 211437 202136 4 5451849743 0 250000 = true := by
  decide +kernel

private theorem partS475k16h16_8 : entry true policyS475k16h16 16 16 202136 198322 4 5451808833 0 250000 = true := by
  decide +kernel

private theorem partS475k16h16_9 : entry true policyS475k16h16 16 16 198322 194378 4 5451791787 0 250000 = true := by
  decide +kernel

private theorem partS475k16h16_10 : entry true policyS475k16h16 16 16 194378 192546 4 5451773985 0 250000 = true := by
  decide +kernel

private theorem partS475k16h16_11 : entry true policyS475k16h16 16 16 192546 191119 4 5451765655 0 250000 = true := by
  decide +kernel

private theorem partS475k16h16_13 : entry true policyS475k16h16 16 16 191119 178487 4 5051758739 0 125000 = true := by
  decide +kernel

private theorem partS475k16h16_14 : entry true policyS475k16h16 16 16 178487 166407 4 4851699761 0 125000 = true := by
  decide +kernel

private theorem partS475k16h16_15 : entry true policyS475k16h16 16 16 166407 158101 4 4851641573 0 125000 = true := by
  decide +kernel

private theorem partS475k16h16_16 : entry true policyS475k16h16 16 16 158101 150964 4 4851600329 0 125000 = true := by
  decide +kernel

private theorem partS475k16h16_17 : entry true policyS475k16h16 16 16 150964 145934 4 4851564015 0 125000 = true := by
  decide +kernel

private theorem partS475k16h16_18 : entry true policyS475k16h16 16 16 145934 142976 4 4851537905 0 125000 = true := by
  decide +kernel

private theorem partS475k16h16_19 : entry true policyS475k16h16 16 16 142976 140351 4 4851522339 0 125000 = true := by
  decide +kernel

private theorem partS475k16h16_20 : entry true policyS475k16h16 16 16 140351 138760 4 4651508189 0 125000 = true := by
  decide +kernel

private theorem partS475k16h16_22 : entry true policyS475k16h16 16 16 138760 129095 4 4651499673 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_23 : entry true policyS475k16h16 16 16 129095 121454 5 4653446845 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_24 : entry true policyS475k16h16 16 16 121454 112795 5 4673403685 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_25 : entry true policyS475k16h16 16 16 112795 104021 5 4673353073 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_26 : entry true policyS475k16h16 16 16 104021 96666 5 4673299765 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_27 : entry true policyS475k16h16 16 16 96666 90875 5 4875253523 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_28 : entry true policyS475k16h16 16 16 90875 86433 5 4673215493 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_29 : entry true policyS475k16h16 16 16 86433 83013 5 4693185673 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_30 : entry true policyS475k16h16 16 16 83013 79772 5 637111794590 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_31 : entry true policyS475k16h16 16 16 79772 75550 5 649927784684 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_32 : entry true policyS475k16h16 16 16 75550 69873 5 666745771200 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_33 : entry true policyS475k16h16 16 16 69873 62536 5 689583751924 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_34 : entry true policyS475k16h16 16 16 62536 53366 5 719497724784 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_35 : entry true policyS475k16h16 16 16 53366 40867 5 929044 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_36 : entry true policyS475k16h16 16 16 40867 22102 4 813624 0 62500 = true := by
  decide +kernel

private theorem partS475k16h16_37 : entry true policyS475k16h16 16 16 22102 0 3 599670 0 62500 = true := by
  decide +kernel

private theorem chainS475k16h16_27 : ChainAt true policyS475k16h16 16 16 96666 0 62500 :=
  ChainAt.cons partS475k16h16_27 (ChainAt.cons partS475k16h16_28 (ChainAt.cons partS475k16h16_29 (ChainAt.cons partS475k16h16_30 (ChainAt.cons partS475k16h16_31 (ChainAt.cons partS475k16h16_32 (ChainAt.cons partS475k16h16_33 (ChainAt.cons partS475k16h16_34 (ChainAt.cons partS475k16h16_35 (ChainAt.cons partS475k16h16_36 (ChainAt.endAt partS475k16h16_37))))))))))

private theorem partS475k16h16_38 : entry true policyS475k16h16 16 16 138760 123486 4 4853452345 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_39 : entry true policyS475k16h16 16 16 123486 110066 5 4873356103 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_40 : entry true policyS475k16h16 16 16 110066 99016 5 4873264777 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_41 : entry true policyS475k16h16 16 16 99016 90188 5 5075183829 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_42 : entry true policyS475k16h16 16 16 90188 83567 5 5075114175 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_43 : entry true policyS475k16h16 16 16 83567 78641 5 5095058511 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_44 : entry true policyS475k16h16 16 16 78641 75388 5 4895014601 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_45 : entry true policyS475k16h16 16 16 75388 72895 5 4894984503 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_46 : entry true policyS475k16h16 16 16 72895 70338 5 955800 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_47 : entry true policyS475k16h16 16 16 70338 66530 5 930646 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_48 : entry true policyS475k16h16 16 16 66530 61016 5 891648 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_49 : entry true policyS475k16h16 16 16 61016 53006 5 831344 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_50 : entry true policyS475k16h16 16 16 53006 39822 5 733094 62500 125000 = true := by
  decide +kernel

private theorem partS475k16h16_51 : entry true policyS475k16h16 16 16 39822 14721 5 520868 62500 125000 = true := by
  decide +kernel

private theorem chainS475k16h16_52 : ChainAt true policyS475k16h16 16 16 14721 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 14721) < 62500)

private theorem chainS475k16h16_43 : ChainAt true policyS475k16h16 16 16 83567 62500 125000 :=
  ChainAt.cons partS475k16h16_43 (ChainAt.cons partS475k16h16_44 (ChainAt.cons partS475k16h16_45 (ChainAt.cons partS475k16h16_46 (ChainAt.cons partS475k16h16_47 (ChainAt.cons partS475k16h16_48 (ChainAt.cons partS475k16h16_49 (ChainAt.cons partS475k16h16_50 (ChainAt.cons partS475k16h16_51 (chainS475k16h16_52)))))))))

private theorem chainS475k16h16_21 : ChainAt true policyS475k16h16 16 16 138760 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partS475k16h16_22 (ChainAt.cons partS475k16h16_23 (ChainAt.cons partS475k16h16_24 (ChainAt.cons partS475k16h16_25 (ChainAt.cons partS475k16h16_26 (chainS475k16h16_27)))))) (ChainAt.cons partS475k16h16_38 (ChainAt.cons partS475k16h16_39 (ChainAt.cons partS475k16h16_40 (ChainAt.cons partS475k16h16_41 (ChainAt.cons partS475k16h16_42 (chainS475k16h16_43))))))

private theorem chainS475k16h16_13 : ChainAt true policyS475k16h16 16 16 191119 0 125000 :=
  ChainAt.cons partS475k16h16_13 (ChainAt.cons partS475k16h16_14 (ChainAt.cons partS475k16h16_15 (ChainAt.cons partS475k16h16_16 (ChainAt.cons partS475k16h16_17 (ChainAt.cons partS475k16h16_18 (ChainAt.cons partS475k16h16_19 (ChainAt.cons partS475k16h16_20 (chainS475k16h16_21))))))))

private theorem partS475k16h16_53 : entry true policyS475k16h16 16 16 191119 173346 4 5251716413 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_54 : entry true policyS475k16h16 16 16 173346 158291 4 5051615057 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_55 : entry true policyS475k16h16 16 16 158291 146577 4 5051523047 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_56 : entry true policyS475k16h16 16 16 146577 132220 4 5053446533 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_57 : entry true policyS475k16h16 16 16 132220 121358 4 5053345421 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_58 : entry true policyS475k16h16 16 16 121358 113450 5 5053262165 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_59 : entry true policyS475k16h16 16 16 113450 106594 5 5275197133 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_60 : entry true policyS475k16h16 16 16 106594 100059 5 5275136635 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_61 : entry true policyS475k16h16 16 16 100059 93386 5 5275074797 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_62 : entry true policyS475k16h16 16 16 93386 86383 5 5275006383 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_63 : entry true policyS475k16h16 16 16 86383 78860 5 5074926881 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_64 : entry true policyS475k16h16 16 16 78860 71628 5 5094829535 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_65 : entry true policyS475k16h16 16 16 71628 64197 5 711672 125000 250000 = true := by
  decide +kernel

private theorem partS475k16h16_66 : entry true policyS475k16h16 16 16 64197 48711 5 250336804756 125000 250000 = true := by
  decide +kernel

private theorem chainS475k16h16_67 : ChainAt true policyS475k16h16 16 16 48711 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 48711) < 125000)

private theorem chainS475k16h16_53 : ChainAt true policyS475k16h16 16 16 191119 125000 250000 :=
  ChainAt.cons partS475k16h16_53 (ChainAt.cons partS475k16h16_54 (ChainAt.cons partS475k16h16_55 (ChainAt.cons partS475k16h16_56 (ChainAt.cons partS475k16h16_57 (ChainAt.cons partS475k16h16_58 (ChainAt.cons partS475k16h16_59 (ChainAt.cons partS475k16h16_60 (ChainAt.cons partS475k16h16_61 (ChainAt.cons partS475k16h16_62 (ChainAt.cons partS475k16h16_63 (ChainAt.cons partS475k16h16_64 (ChainAt.cons partS475k16h16_65 (ChainAt.cons partS475k16h16_66 (chainS475k16h16_67))))))))))))))

private theorem chainS475k16h16_12 : ChainAt true policyS475k16h16 16 16 191119 0 250000 :=
  ChainAt.split (mid:=125000) (chainS475k16h16_13) (chainS475k16h16_53)

private theorem partS475k16h16_68 : entry true policyS475k16h16 16 16 228297 204270 4 1884405 250000 500000 = true := by
  decide +kernel

private theorem partS475k16h16_69 : entry true policyS475k16h16 16 16 204270 186895 4 5651742853 250000 500000 = true := by
  decide +kernel

private theorem partS475k16h16_70 : entry true policyS475k16h16 16 16 186895 176975 4 5451624149 250000 500000 = true := by
  decide +kernel

private theorem partS475k16h16_71 : entry true policyS475k16h16 16 16 176975 159465 4 5253550255 250000 500000 = true := by
  decide +kernel

private theorem partS475k16h16_72 : entry true policyS475k16h16 16 16 159465 144138 4 1400233 250000 500000 = true := by
  decide +kernel

private theorem partS475k16h16_73 : entry true policyS475k16h16 16 16 144138 127803 5 1250795 250000 500000 = true := by
  decide +kernel

private theorem partS475k16h16_74 : entry true policyS475k16h16 16 16 127803 107998 5 1048001 250000 500000 = true := by
  decide +kernel

private theorem chainS475k16h16_75 : ChainAt true policyS475k16h16 16 16 107998 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 107998) < 250000)

private theorem chainS475k16h16_5 : ChainAt true policyS475k16h16 16 16 228297 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partS475k16h16_6 (ChainAt.cons partS475k16h16_7 (ChainAt.cons partS475k16h16_8 (ChainAt.cons partS475k16h16_9 (ChainAt.cons partS475k16h16_10 (ChainAt.cons partS475k16h16_11 (chainS475k16h16_12))))))) (ChainAt.cons partS475k16h16_68 (ChainAt.cons partS475k16h16_69 (ChainAt.cons partS475k16h16_70 (ChainAt.cons partS475k16h16_71 (ChainAt.cons partS475k16h16_72 (ChainAt.cons partS475k16h16_73 (ChainAt.cons partS475k16h16_74 (chainS475k16h16_75))))))))

private theorem partS475k16h16_76 : entry true policyS475k16h16 16 16 254000 219688 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partS475k16h16_77 : entry true policyS475k16h16 16 16 219688 181263 4 1722643 500000 1000000 = true := by
  decide +kernel

private theorem chainS475k16h16_78 : ChainAt true policyS475k16h16 16 16 181263 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 181263) < 500000)

private theorem chainS475k16h16_0 : ChainAt true policyS475k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partS475k16h16_1 (ChainAt.cons partS475k16h16_2 (ChainAt.cons partS475k16h16_3 (ChainAt.cons partS475k16h16_4 (chainS475k16h16_5))))) (ChainAt.cons partS475k16h16_76 (ChainAt.cons partS475k16h16_77 (chainS475k16h16_78)))

private theorem coverS475k16h16 : Covers true policyS475k16h16 16 16 :=
  chainS475k16h16_0

theorem rangeS475k16h16 : Section true 475 499 16 16 :=
  section_of (N:=475) (M:=499) (k:=16) (H:=16) (p:=12664) (u:=102696) (P:=38527) coverS475k16h16 tollS475k16h16 gainS475k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarCheck
