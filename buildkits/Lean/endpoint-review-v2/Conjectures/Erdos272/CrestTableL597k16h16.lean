module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 597 to 603, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL597k16h16 : Mid.Policy := ⟨597, 603, 8, 5, 9380, 100588, false⟩

private theorem gainL597k16h16 : WorstPoint.Gram.checkGain true 15 36637 597 7 = true := by
  decide +kernel

private theorem tollL597k16h16 : WorstPoint.crestToll policyL597k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL597k16h16_0 : entry false policyL597k16h16 16 16 254000 153891 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_1 : entry false policyL597k16h16 16 16 153891 132164 4 1572669 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_2 : entry false policyL597k16h16 16 16 132164 119563 4 1457687 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_3 : entry false policyL597k16h16 16 16 119563 105801 4 1386627 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_4 : entry false policyL597k16h16 16 16 105801 95215 4 1304595 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_5 : entry false policyL597k16h16 16 16 95215 87571 4 1237789 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_6 : entry false policyL597k16h16 16 16 87571 82112 4 1187207 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_7 : entry false policyL597k16h16 16 16 82112 78449 4 1149719 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_8 : entry false policyL597k16h16 16 16 78449 75727 4 1123861 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_9 : entry false policyL597k16h16 16 16 75727 73796 4 1104253 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_10 : entry false policyL597k16h16 16 16 73796 72431 4 1090129 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_11 : entry false policyL597k16h16 16 16 72431 71262 4 1080033 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_12 : entry false policyL597k16h16 16 16 71262 70468 4 1071309 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_13 : entry false policyL597k16h16 16 16 70468 69951 4 1065345 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_14 : entry false policyL597k16h16 16 16 69951 69590 4 1061443 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_15 : entry false policyL597k16h16 16 16 69590 69268 4 1058709 0 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_17 : entry false policyL597k16h16 16 16 69268 64698 4 1056265 0 74874 = true := by
  decide +kernel

private theorem partL597k16h16_18 : entry false policyL597k16h16 16 16 64698 62080 4 1020945 0 74874 = true := by
  decide +kernel

private theorem partL597k16h16_19 : entry false policyL597k16h16 16 16 62080 60627 4 1000147 0 74874 = true := by
  decide +kernel

private theorem partL597k16h16_20 : entry false policyL597k16h16 16 16 60627 59796 4 988415 0 74874 = true := by
  decide +kernel

private theorem partL597k16h16_21 : entry false policyL597k16h16 16 16 59796 59345 4 981641 0 74874 = true := by
  decide +kernel

private theorem partL597k16h16_22 : entry false policyL597k16h16 16 16 59345 59016 4 977945 0 74874 = true := by
  decide +kernel

private theorem partL597k16h16_24 : entry false policyL597k16h16 16 16 59016 56609 4 975241 0 37437 = true := by
  decide +kernel

private theorem partL597k16h16_25 : entry false policyL597k16h16 16 16 56609 55264 4 955217 0 37437 = true := by
  decide +kernel

private theorem partL597k16h16_26 : entry false policyL597k16h16 16 16 55264 54442 4 943843 0 37437 = true := by
  decide +kernel

private theorem partL597k16h16_27 : entry false policyL597k16h16 16 16 54442 53938 4 936825 0 37437 = true := by
  decide +kernel

private theorem partL597k16h16_28 : entry false policyL597k16h16 16 16 53938 53670 4 932495 0 37437 = true := by
  decide +kernel

private theorem partL597k16h16_30 : entry false policyL597k16h16 16 16 53670 52250 4 930183 0 18718 = true := by
  decide +kernel

private theorem partL597k16h16_31 : entry false policyL597k16h16 16 16 52250 51421 4 917843 0 18718 = true := by
  decide +kernel

private theorem partL597k16h16_32 : entry false policyL597k16h16 16 16 51421 50159 4 877581788138 0 18718 = true := by
  decide +kernel

private theorem partL597k16h16_33 : entry false policyL597k16h16 16 16 50159 47988 4 883233782592 0 18718 = true := by
  decide +kernel

private theorem partL597k16h16_34 : entry false policyL597k16h16 16 16 47988 44256 4 892999772756 0 18718 = true := by
  decide +kernel

private theorem partL597k16h16_35 : entry false policyL597k16h16 16 16 44256 37833 4 909913754908 0 18718 = true := by
  decide +kernel

private theorem partL597k16h16_36 : entry false policyL597k16h16 16 16 37833 26609 4 939409720948 0 18718 = true := by
  decide +kernel

private theorem partL597k16h16_37 : entry false policyL597k16h16 16 16 26609 6375 4 992201648202 0 18718 = true := by
  decide +kernel

private theorem partL597k16h16_38 : entry false policyL597k16h16 16 16 6375 0 2 322886 0 18718 = true := by
  decide +kernel

private theorem partL597k16h16_39 : entry false policyL597k16h16 16 16 53670 52393 4 883787 18718 37437 = true := by
  decide +kernel

private theorem partL597k16h16_40 : entry false policyL597k16h16 16 16 52393 51618 4 871577 18718 37437 = true := by
  decide +kernel

private theorem partL597k16h16_41 : entry false policyL597k16h16 16 16 51618 50918 4 803913667990 18718 37437 = true := by
  decide +kernel

private theorem partL597k16h16_42 : entry false policyL597k16h16 16 16 50918 49687 4 807005664250 18718 37437 = true := by
  decide +kernel

private theorem partL597k16h16_43 : entry false policyL597k16h16 16 16 49687 47607 4 812455657546 18718 37437 = true := by
  decide +kernel

private theorem partL597k16h16_44 : entry false policyL597k16h16 16 16 47607 44034 4 821701645826 18718 37437 = true := by
  decide +kernel

private theorem partL597k16h16_45 : entry false policyL597k16h16 16 16 44034 37889 4 837695624430 18718 37437 = true := by
  decide +kernel

private theorem partL597k16h16_46 : entry false policyL597k16h16 16 16 37889 27113 4 865547583162 18718 37437 = true := by
  decide +kernel

private theorem partL597k16h16_47 : entry false policyL597k16h16 16 16 27113 7181 4 575236 18718 37437 = true := by
  decide +kernel

private theorem chainL597k16h16_48 : ChainAt false policyL597k16h16 16 16 7181 18718 37437 :=
  ChainAt.close (by decide +kernel : min 37437 (Maple.exteriorCost 7181) < 18718)

private theorem chainL597k16h16_29 : ChainAt false policyL597k16h16 16 16 53670 0 37437 :=
  ChainAt.split (mid:=18718) (ChainAt.cons partL597k16h16_30 (ChainAt.cons partL597k16h16_31 (ChainAt.cons partL597k16h16_32 (ChainAt.cons partL597k16h16_33 (ChainAt.cons partL597k16h16_34 (ChainAt.cons partL597k16h16_35 (ChainAt.cons partL597k16h16_36 (ChainAt.cons partL597k16h16_37 (ChainAt.endAt partL597k16h16_38))))))))) (ChainAt.cons partL597k16h16_39 (ChainAt.cons partL597k16h16_40 (ChainAt.cons partL597k16h16_41 (ChainAt.cons partL597k16h16_42 (ChainAt.cons partL597k16h16_43 (ChainAt.cons partL597k16h16_44 (ChainAt.cons partL597k16h16_45 (ChainAt.cons partL597k16h16_46 (ChainAt.cons partL597k16h16_47 (chainL597k16h16_48))))))))))

private theorem chainL597k16h16_27 : ChainAt false policyL597k16h16 16 16 54442 0 37437 :=
  ChainAt.cons partL597k16h16_27 (ChainAt.cons partL597k16h16_28 (chainL597k16h16_29))

private theorem partL597k16h16_49 : entry false policyL597k16h16 16 16 59016 56780 4 884839 37437 74874 = true := by
  decide +kernel

private theorem partL597k16h16_50 : entry false policyL597k16h16 16 16 56780 55461 4 862343 37437 74874 = true := by
  decide +kernel

private theorem partL597k16h16_51 : entry false policyL597k16h16 16 16 55461 54584 4 848767 37437 74874 = true := by
  decide +kernel

private theorem partL597k16h16_52 : entry false policyL597k16h16 16 16 54584 53972 4 839605 37437 74874 = true := by
  decide +kernel

private theorem partL597k16h16_53 : entry false policyL597k16h16 16 16 53972 53614 4 833145 37437 74874 = true := by
  decide +kernel

private theorem partL597k16h16_55 : entry false policyL597k16h16 16 16 53614 52192 4 829341 37437 56155 = true := by
  decide +kernel

private theorem partL597k16h16_56 : entry false policyL597k16h16 16 16 52192 51292 4 814037 37437 56155 = true := by
  decide +kernel

private theorem partL597k16h16_57 : entry false policyL597k16h16 16 16 51292 50687 4 733251537432 37437 56155 = true := by
  decide +kernel

private theorem partL597k16h16_58 : entry false policyL597k16h16 16 16 50687 49642 4 735891533374 37437 56155 = true := by
  decide +kernel

private theorem partL597k16h16_59 : entry false policyL597k16h16 16 16 49642 47837 4 740463526224 37437 56155 = true := by
  decide +kernel

private theorem partL597k16h16_60 : entry false policyL597k16h16 16 16 47837 44727 4 748387513432 37437 56155 = true := by
  decide +kernel

private theorem partL597k16h16_61 : entry false policyL597k16h16 16 16 44727 39313 4 762121489922 37437 56155 = true := by
  decide +kernel

private theorem partL597k16h16_62 : entry false policyL597k16h16 16 16 39313 29692 4 786281443558 37437 56155 = true := by
  decide +kernel

private theorem partL597k16h16_63 : entry false policyL597k16h16 16 16 29692 10489 4 504040 37437 56155 = true := by
  decide +kernel

private theorem chainL597k16h16_64 : ChainAt false policyL597k16h16 16 16 10489 37437 56155 :=
  ChainAt.close (by decide +kernel : min 56155 (Maple.exteriorCost 10489) < 37437)

private theorem partL597k16h16_65 : entry false policyL597k16h16 16 16 53614 51669 4 764819 56155 74874 = true := by
  decide +kernel

private theorem partL597k16h16_66 : entry false policyL597k16h16 16 16 51669 50374 4 740383 56155 74874 = true := by
  decide +kernel

private theorem partL597k16h16_67 : entry false policyL597k16h16 16 16 50374 49151 4 665801389368 56155 74874 = true := by
  decide +kernel

private theorem partL597k16h16_68 : entry false policyL597k16h16 16 16 49151 46901 4 671093378344 56155 74874 = true := by
  decide +kernel

private theorem partL597k16h16_69 : entry false policyL597k16h16 16 16 46901 42979 4 680871356860 56155 74874 = true := by
  decide +kernel

private theorem partL597k16h16_70 : entry false policyL597k16h16 16 16 42979 35879 4 698041314898 56155 74874 = true := by
  decide +kernel

private theorem partL597k16h16_71 : entry false policyL597k16h16 16 16 35879 21350 4 486546 56155 74874 = true := by
  decide +kernel

private theorem chainL597k16h16_72 : ChainAt false policyL597k16h16 16 16 21350 56155 74874 :=
  ChainAt.close (by decide +kernel : min 74874 (Maple.exteriorCost 21350) < 56155)

private theorem chainL597k16h16_54 : ChainAt false policyL597k16h16 16 16 53614 37437 74874 :=
  ChainAt.split (mid:=56155) (ChainAt.cons partL597k16h16_55 (ChainAt.cons partL597k16h16_56 (ChainAt.cons partL597k16h16_57 (ChainAt.cons partL597k16h16_58 (ChainAt.cons partL597k16h16_59 (ChainAt.cons partL597k16h16_60 (ChainAt.cons partL597k16h16_61 (ChainAt.cons partL597k16h16_62 (ChainAt.cons partL597k16h16_63 (chainL597k16h16_64)))))))))) (ChainAt.cons partL597k16h16_65 (ChainAt.cons partL597k16h16_66 (ChainAt.cons partL597k16h16_67 (ChainAt.cons partL597k16h16_68 (ChainAt.cons partL597k16h16_69 (ChainAt.cons partL597k16h16_70 (ChainAt.cons partL597k16h16_71 (chainL597k16h16_72))))))))

private theorem chainL597k16h16_52 : ChainAt false policyL597k16h16 16 16 54584 37437 74874 :=
  ChainAt.cons partL597k16h16_52 (ChainAt.cons partL597k16h16_53 (chainL597k16h16_54))

private theorem chainL597k16h16_23 : ChainAt false policyL597k16h16 16 16 59016 0 74874 :=
  ChainAt.split (mid:=37437) (ChainAt.cons partL597k16h16_24 (ChainAt.cons partL597k16h16_25 (ChainAt.cons partL597k16h16_26 (chainL597k16h16_27)))) (ChainAt.cons partL597k16h16_49 (ChainAt.cons partL597k16h16_50 (ChainAt.cons partL597k16h16_51 (chainL597k16h16_52))))

private theorem partL597k16h16_73 : entry false policyL597k16h16 16 16 69268 64894 4 882451 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_74 : entry false policyL597k16h16 16 16 64894 61437 4 832771 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_75 : entry false policyL597k16h16 16 16 61437 58596 4 790775 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_76 : entry false policyL597k16h16 16 16 58596 56215 4 754067 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_77 : entry false policyL597k16h16 16 16 56215 54253 4 721479 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_78 : entry false policyL597k16h16 16 16 54253 52386 4 693149 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_79 : entry false policyL597k16h16 16 16 52386 50590 5 664737 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_80 : entry false policyL597k16h16 16 16 50590 48152 5 635829 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_81 : entry false policyL597k16h16 16 16 48152 44868 5 593561 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_82 : entry false policyL597k16h16 16 16 44868 38336 4 529186 74874 1000000 = true := by
  decide +kernel

private theorem partL597k16h16_83 : entry false policyL597k16h16 16 16 38336 20482 4 647174992288 74874 1000000 = true := by
  decide +kernel

private theorem chainL597k16h16_84 : ChainAt false policyL597k16h16 16 16 20482 74874 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 20482) < 74874)

private theorem chainL597k16h16_83 : ChainAt false policyL597k16h16 16 16 38336 74874 1000000 :=
  ChainAt.cons partL597k16h16_83 (chainL597k16h16_84)

private theorem chainL597k16h16_16 : ChainAt false policyL597k16h16 16 16 69268 0 1000000 :=
  ChainAt.split (mid:=74874) (ChainAt.cons partL597k16h16_17 (ChainAt.cons partL597k16h16_18 (ChainAt.cons partL597k16h16_19 (ChainAt.cons partL597k16h16_20 (ChainAt.cons partL597k16h16_21 (ChainAt.cons partL597k16h16_22 (chainL597k16h16_23))))))) (ChainAt.cons partL597k16h16_73 (ChainAt.cons partL597k16h16_74 (ChainAt.cons partL597k16h16_75 (ChainAt.cons partL597k16h16_76 (ChainAt.cons partL597k16h16_77 (ChainAt.cons partL597k16h16_78 (ChainAt.cons partL597k16h16_79 (ChainAt.cons partL597k16h16_80 (ChainAt.cons partL597k16h16_81 (ChainAt.cons partL597k16h16_82 (chainL597k16h16_83)))))))))))

private theorem chainL597k16h16_13 : ChainAt false policyL597k16h16 16 16 70468 0 1000000 :=
  ChainAt.cons partL597k16h16_13 (ChainAt.cons partL597k16h16_14 (ChainAt.cons partL597k16h16_15 (chainL597k16h16_16)))

private theorem coverL597k16h16 : Covers false policyL597k16h16 16 16 :=
  ChainAt.cons partL597k16h16_0 (ChainAt.cons partL597k16h16_1 (ChainAt.cons partL597k16h16_2 (ChainAt.cons partL597k16h16_3 (ChainAt.cons partL597k16h16_4 (ChainAt.cons partL597k16h16_5 (ChainAt.cons partL597k16h16_6 (ChainAt.cons partL597k16h16_7 (ChainAt.cons partL597k16h16_8 (ChainAt.cons partL597k16h16_9 (ChainAt.cons partL597k16h16_10 (ChainAt.cons partL597k16h16_11 (ChainAt.cons partL597k16h16_12 (chainL597k16h16_13)))))))))))))

theorem rangeL597k16h16 : Section 597 603 16 16 :=
  section_of (p:=9380) (u:=100588) (P:=36637) coverL597k16h16 tollL597k16h16 gainL597k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
