module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 575 to 603, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL575k20h20 : Mid.Policy := ⟨575, 603, 8, 5, 11550, 105094, false⟩

private theorem gainL575k20h20 : WorstPoint.Gram.checkGain true 19 47506 575 29 = true := by
  decide +kernel

private theorem tollL575k20h20 : WorstPoint.crestToll policyL575k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL575k20h20_0 : entry false policyL575k20h20 20 20 254000 183894 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_1 : entry false policyL575k20h20 20 20 183894 176845 5 1718827 0 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_2 : entry false policyL575k20h20 20 20 176845 173608 5 1685629 0 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_3 : entry false policyL575k20h20 20 20 173608 171926 5 1670163 0 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_4 : entry false policyL575k20h20 20 20 171926 171188 5 1662071 0 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_5 : entry false policyL575k20h20 20 20 171188 170870 5 1658507 0 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_7 : entry false policyL575k20h20 20 20 170870 159583 5 1656969 0 218700 = true := by
  decide +kernel

private theorem partL575k20h20_8 : entry false policyL575k20h20 20 20 159583 155885 5 1601425 0 218700 = true := by
  decide +kernel

private theorem partL575k20h20_9 : entry false policyL575k20h20 20 20 155885 154474 5 1582803 0 218700 = true := by
  decide +kernel

private theorem partL575k20h20_10 : entry false policyL575k20h20 20 20 154474 153904 5 1575639 0 218700 = true := by
  decide +kernel

private theorem partL575k20h20_12 : entry false policyL575k20h20 20 20 153904 146839 5 1572737 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_13 : entry false policyL575k20h20 20 20 146839 140722 5 419181955474 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_14 : entry false policyL575k20h20 20 20 140722 134541 5 441061945088 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_15 : entry false policyL575k20h20 20 20 134541 128188 5 463391934094 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_16 : entry false policyL575k20h20 20 20 128188 121884 5 486581922226 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_17 : entry false policyL575k20h20 20 20 121884 112178 5 509837909822 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_18 : entry false policyL575k20h20 20 20 112178 100200 5 546143889372 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_19 : entry false policyL575k20h20 20 20 100200 86953 5 591825861510 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_20 : entry false policyL575k20h20 20 20 86953 72417 5 643545826566 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_21 : entry false policyL575k20h20 20 20 72417 54428 5 1079928 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_22 : entry false policyL575k20h20 20 20 54428 30987 5 936704 0 109350 = true := by
  decide +kernel

private theorem partL575k20h20_23 : entry false policyL575k20h20 20 20 30987 0 3 707636 0 109350 = true := by
  decide +kernel

private theorem chainL575k20h20_13 : ChainAt false policyL575k20h20 20 20 146839 0 109350 :=
  ChainAt.cons partL575k20h20_13 (ChainAt.cons partL575k20h20_14 (ChainAt.cons partL575k20h20_15 (ChainAt.cons partL575k20h20_16 (ChainAt.cons partL575k20h20_17 (ChainAt.cons partL575k20h20_18 (ChainAt.cons partL575k20h20_19 (ChainAt.cons partL575k20h20_20 (ChainAt.cons partL575k20h20_21 (ChainAt.cons partL575k20h20_22 (ChainAt.endAt partL575k20h20_23))))))))))

private theorem partL575k20h20_24 : entry false policyL575k20h20 20 20 153904 151041 5 1501077 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_25 : entry false policyL575k20h20 20 20 151041 149754 5 1483039 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_26 : entry false policyL575k20h20 20 20 149754 147582 5 1474847 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_27 : entry false policyL575k20h20 20 20 147582 145512 5 1460897 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_28 : entry false policyL575k20h20 20 20 145512 144183 5 32123479576 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_29 : entry false policyL575k20h20 20 20 144183 142647 5 36665475410 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_30 : entry false policyL575k20h20 20 20 142647 140795 5 41925470528 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_31 : entry false policyL575k20h20 20 20 140795 138905 5 48285464542 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_32 : entry false policyL575k20h20 20 20 138905 136853 5 54793458320 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_33 : entry false policyL575k20h20 20 20 136853 134580 5 61877451424 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_34 : entry false policyL575k20h20 20 20 134580 132177 5 69753443618 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_35 : entry false policyL575k20h20 20 20 132177 129664 5 78107435156 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_36 : entry false policyL575k20h20 20 20 129664 127096 5 86875426070 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_37 : entry false policyL575k20h20 20 20 127096 124566 5 95871416518 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_38 : entry false policyL575k20h20 20 20 124566 121719 5 104769406834 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_39 : entry false policyL575k20h20 20 20 121719 118726 5 114823395586 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_40 : entry false policyL575k20h20 20 20 118726 115653 5 125443383340 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_41 : entry false policyL575k20h20 20 20 115653 111839 5 1233882 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_42 : entry false policyL575k20h20 20 20 111839 106796 5 1203258 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_43 : entry false policyL575k20h20 20 20 106796 100193 5 1161234 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_44 : entry false policyL575k20h20 20 20 100193 91979 5 1103186 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_45 : entry false policyL575k20h20 20 20 91979 80760 5 1025140 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_46 : entry false policyL575k20h20 20 20 80760 64258 5 904260 109350 218700 = true := by
  decide +kernel

private theorem partL575k20h20_47 : entry false policyL575k20h20 20 20 64258 38024 5 670718 109350 218700 = true := by
  decide +kernel

private theorem chainL575k20h20_48 : ChainAt false policyL575k20h20 20 20 38024 109350 218700 :=
  ChainAt.close (by decide +kernel : min 218700 (Maple.exteriorCost 38024) < 109350)

private theorem chainL575k20h20_39 : ChainAt false policyL575k20h20 20 20 121719 109350 218700 :=
  ChainAt.cons partL575k20h20_39 (ChainAt.cons partL575k20h20_40 (ChainAt.cons partL575k20h20_41 (ChainAt.cons partL575k20h20_42 (ChainAt.cons partL575k20h20_43 (ChainAt.cons partL575k20h20_44 (ChainAt.cons partL575k20h20_45 (ChainAt.cons partL575k20h20_46 (ChainAt.cons partL575k20h20_47 (chainL575k20h20_48)))))))))

private theorem chainL575k20h20_25 : ChainAt false policyL575k20h20 20 20 151041 109350 218700 :=
  ChainAt.cons partL575k20h20_25 (ChainAt.cons partL575k20h20_26 (ChainAt.cons partL575k20h20_27 (ChainAt.cons partL575k20h20_28 (ChainAt.cons partL575k20h20_29 (ChainAt.cons partL575k20h20_30 (ChainAt.cons partL575k20h20_31 (ChainAt.cons partL575k20h20_32 (ChainAt.cons partL575k20h20_33 (ChainAt.cons partL575k20h20_34 (ChainAt.cons partL575k20h20_35 (ChainAt.cons partL575k20h20_36 (ChainAt.cons partL575k20h20_37 (ChainAt.cons partL575k20h20_38 (chainL575k20h20_39))))))))))))))

private theorem chainL575k20h20_11 : ChainAt false policyL575k20h20 20 20 153904 0 218700 :=
  ChainAt.split (mid:=109350) (ChainAt.cons partL575k20h20_12 (chainL575k20h20_13)) (ChainAt.cons partL575k20h20_24 (chainL575k20h20_25))

private theorem partL575k20h20_49 : entry false policyL575k20h20 20 20 170870 165680 5 1525181 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_50 : entry false policyL575k20h20 20 20 165680 161396 5 1486187 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_51 : entry false policyL575k20h20 20 20 161396 158079 5 1452867 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_52 : entry false policyL575k20h20 20 20 158079 155572 5 1426297 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_53 : entry false policyL575k20h20 20 20 155572 153797 5 1405729 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_54 : entry false policyL575k20h20 20 20 153797 152517 5 1390897 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_55 : entry false policyL575k20h20 20 20 152517 151695 5 1380055 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_56 : entry false policyL575k20h20 20 20 151695 150904 5 1373027 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_57 : entry false policyL575k20h20 20 20 150904 150348 5 1366213 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_58 : entry false policyL575k20h20 20 20 150348 150002 5 1361393 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_59 : entry false policyL575k20h20 20 20 150002 149760 5 1358381 218700 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_61 : entry false policyL575k20h20 20 20 149760 145820 5 1356269 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_62 : entry false policyL575k20h20 20 20 145820 143587 5 1321161 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_63 : entry false policyL575k20h20 20 20 143587 142124 5 1300627 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_64 : entry false policyL575k20h20 20 20 142124 140608 5 1286904 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_65 : entry false policyL575k20h20 20 20 140608 139012 5 1272444 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_66 : entry false policyL575k20h20 20 20 139012 137318 5 1256944 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_67 : entry false policyL575k20h20 20 20 137318 135342 5 1240164 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_68 : entry false policyL575k20h20 20 20 135342 133062 5 1220136 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_69 : entry false policyL575k20h20 20 20 133062 130578 5 1196366 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_70 : entry false policyL575k20h20 20 20 130578 127788 5 1169586 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_71 : entry false policyL575k20h20 20 20 127788 124682 5 1138282 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_72 : entry false policyL575k20h20 20 20 124682 120757 5 1101692 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_73 : entry false policyL575k20h20 20 20 120757 114589 5 1052328 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_74 : entry false policyL575k20h20 20 20 114589 104319 5 965452 218700 292743 = true := by
  decide +kernel

private theorem partL575k20h20_75 : entry false policyL575k20h20 20 20 104319 85300 5 773812 218700 292743 = true := by
  decide +kernel

private theorem chainL575k20h20_76 : ChainAt false policyL575k20h20 20 20 85300 218700 292743 :=
  ChainAt.close (by decide +kernel : min 292743 (Maple.exteriorCost 85300) < 218700)

private theorem chainL575k20h20_69 : ChainAt false policyL575k20h20 20 20 133062 218700 292743 :=
  ChainAt.cons partL575k20h20_69 (ChainAt.cons partL575k20h20_70 (ChainAt.cons partL575k20h20_71 (ChainAt.cons partL575k20h20_72 (ChainAt.cons partL575k20h20_73 (ChainAt.cons partL575k20h20_74 (ChainAt.cons partL575k20h20_75 (chainL575k20h20_76)))))))

private theorem partL575k20h20_77 : entry false policyL575k20h20 20 20 149760 144586 5 1219085 292743 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_78 : entry false policyL575k20h20 20 20 144586 139785 5 1149557 292743 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_79 : entry false policyL575k20h20 20 20 139785 133473 5 1076244 292743 1000000 = true := by
  decide +kernel

private theorem partL575k20h20_80 : entry false policyL575k20h20 20 20 133473 121930 5 958344 292743 1000000 = true := by
  decide +kernel

private theorem chainL575k20h20_81 : ChainAt false policyL575k20h20 20 20 121930 292743 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 121930) < 292743)

private theorem chainL575k20h20_60 : ChainAt false policyL575k20h20 20 20 149760 218700 1000000 :=
  ChainAt.split (mid:=292743) (ChainAt.cons partL575k20h20_61 (ChainAt.cons partL575k20h20_62 (ChainAt.cons partL575k20h20_63 (ChainAt.cons partL575k20h20_64 (ChainAt.cons partL575k20h20_65 (ChainAt.cons partL575k20h20_66 (ChainAt.cons partL575k20h20_67 (ChainAt.cons partL575k20h20_68 (chainL575k20h20_69))))))))) (ChainAt.cons partL575k20h20_77 (ChainAt.cons partL575k20h20_78 (ChainAt.cons partL575k20h20_79 (ChainAt.cons partL575k20h20_80 (chainL575k20h20_81)))))

private theorem chainL575k20h20_55 : ChainAt false policyL575k20h20 20 20 152517 218700 1000000 :=
  ChainAt.cons partL575k20h20_55 (ChainAt.cons partL575k20h20_56 (ChainAt.cons partL575k20h20_57 (ChainAt.cons partL575k20h20_58 (ChainAt.cons partL575k20h20_59 (chainL575k20h20_60)))))

private theorem chainL575k20h20_6 : ChainAt false policyL575k20h20 20 20 170870 0 1000000 :=
  ChainAt.split (mid:=218700) (ChainAt.cons partL575k20h20_7 (ChainAt.cons partL575k20h20_8 (ChainAt.cons partL575k20h20_9 (ChainAt.cons partL575k20h20_10 (chainL575k20h20_11))))) (ChainAt.cons partL575k20h20_49 (ChainAt.cons partL575k20h20_50 (ChainAt.cons partL575k20h20_51 (ChainAt.cons partL575k20h20_52 (ChainAt.cons partL575k20h20_53 (ChainAt.cons partL575k20h20_54 (chainL575k20h20_55)))))))

private theorem coverL575k20h20 : Covers false policyL575k20h20 20 20 :=
  ChainAt.cons partL575k20h20_0 (ChainAt.cons partL575k20h20_1 (ChainAt.cons partL575k20h20_2 (ChainAt.cons partL575k20h20_3 (ChainAt.cons partL575k20h20_4 (ChainAt.cons partL575k20h20_5 (chainL575k20h20_6))))))

theorem rangeL575k20h20 : Section 575 603 20 20 :=
  section_of (p:=11550) (u:=105094) (P:=47506) coverL575k20h20 tollL575k20h20 gainL575k20h20
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
