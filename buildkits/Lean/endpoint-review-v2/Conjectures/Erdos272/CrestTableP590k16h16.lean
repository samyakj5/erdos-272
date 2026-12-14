module

public import Conjectures.Erdos272.CrestForceChain

/-! Refined column bounds for boards 590 to 603, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestForceCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyP590k16h16 : Mid.Policy := ⟨590, 603, 8, 5, 9591, 97487, false⟩

private theorem gainP590k16h16 : WorstPoint.Gram.checkGain false 16 32909 590 14 = true := by
  decide +kernel

private theorem tollP590k16h16 : WorstPoint.crestToll policyP590k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partP590k16h16_0 : entry false policyP590k16h16 16 16 254000 160317 3 999 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_1 : entry false policyP590k16h16 16 16 160317 132690 3 1605097 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_2 : entry false policyP590k16h16 16 16 132690 119188 4 1460577 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_3 : entry false policyP590k16h16 16 16 119188 104619 4 1384457 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_4 : entry false policyP590k16h16 16 16 104619 93283 4 1297307 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_5 : entry false policyP590k16h16 16 16 93283 85210 4 1225203 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_6 : entry false policyP590k16h16 16 16 85210 79486 4 1171143 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_7 : entry false policyP590k16h16 16 16 79486 75339 4 1131243 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_8 : entry false policyP590k16h16 16 16 75339 72338 4 1101431 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_9 : entry false policyP590k16h16 16 16 72338 70035 4 1079341 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_10 : entry false policyP590k16h16 16 16 70035 68453 4 1062077 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_11 : entry false policyP590k16h16 16 16 68453 67318 4 1050053 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_12 : entry false policyP590k16h16 16 16 67318 66521 4 1041341 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_13 : entry false policyP590k16h16 16 16 66521 65933 4 1035179 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_14 : entry false policyP590k16h16 16 16 65933 65522 4 1030609 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_15 : entry false policyP590k16h16 16 16 65522 65266 4 1027403 0 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_17 : entry false policyP590k16h16 16 16 65266 60914 4 1025401 0 70193 = true := by
  decide +kernel

private theorem partP590k16h16_18 : entry false policyP590k16h16 16 16 60914 58410 4 990743 0 70193 = true := by
  decide +kernel

private theorem partP590k16h16_19 : entry false policyP590k16h16 16 16 58410 56906 4 970239 0 70193 = true := by
  decide +kernel

private theorem partP590k16h16_20 : entry false policyP590k16h16 16 16 56906 56103 4 957711 0 70193 = true := by
  decide +kernel

private theorem partP590k16h16_21 : entry false policyP590k16h16 16 16 56103 55544 4 950955 0 70193 = true := by
  decide +kernel

private theorem partP590k16h16_22 : entry false policyP590k16h16 16 16 55544 55239 4 946223 0 70193 = true := by
  decide +kernel

private theorem partP590k16h16_24 : entry false policyP590k16h16 16 16 55239 52915 4 943631 0 35096 = true := by
  decide +kernel

private theorem partP590k16h16_25 : entry false policyP590k16h16 16 16 52915 51532 4 923643 0 35096 = true := by
  decide +kernel

private theorem partP590k16h16_26 : entry false policyP590k16h16 16 16 51532 50770 4 911539 0 35096 = true := by
  decide +kernel

private theorem partP590k16h16_27 : entry false policyP590k16h16 16 16 50770 50263 4 904799 0 35096 = true := by
  decide +kernel

private theorem partP590k16h16_28 : entry false policyP590k16h16 16 16 50263 49982 4 900289 0 35096 = true := by
  decide +kernel

private theorem partP590k16h16_30 : entry false policyP590k16h16 16 16 49982 48577 4 897779 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_31 : entry false policyP590k16h16 16 16 48577 47738 4 885119 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_32 : entry false policyP590k16h16 16 16 47738 47225 4 877473 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_33 : entry false policyP590k16h16 16 16 47225 46899 4 892633765396 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_34 : entry false policyP590k16h16 16 16 46899 46347 4 894103763860 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_35 : entry false policyP590k16h16 16 16 46347 45376 4 896597761242 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_36 : entry false policyP590k16h16 16 16 45376 43731 4 900991756566 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_37 : entry false policyP590k16h16 16 16 43731 40842 4 908459748448 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_38 : entry false policyP590k16h16 16 16 40842 35810 4 921655733542 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_39 : entry false policyP590k16h16 16 16 35810 26873 4 944879705330 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_40 : entry false policyP590k16h16 16 16 26873 10667 4 986915646144 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_41 : entry false policyP590k16h16 16 16 10667 0 2 416636 0 17548 = true := by
  decide +kernel

private theorem partP590k16h16_42 : entry false policyP590k16h16 16 16 49982 48653 4 851357 17548 35096 = true := by
  decide +kernel

private theorem partP590k16h16_43 : entry false policyP590k16h16 16 16 48653 47838 4 838167 17548 35096 = true := by
  decide +kernel

private theorem partP590k16h16_44 : entry false policyP590k16h16 16 16 47838 47334 4 829971 17548 35096 = true := by
  decide +kernel

private theorem partP590k16h16_45 : entry false policyP590k16h16 16 16 47334 47008 4 824859 17548 35096 = true := by
  decide +kernel

private theorem partP590k16h16_47 : entry false policyP590k16h16 16 16 47008 44633 4 825149646682 17548 26322 = true := by
  decide +kernel

private theorem partP590k16h16_48 : entry false policyP590k16h16 16 16 44633 40468 4 835767632644 17548 26322 = true := by
  decide +kernel

private theorem partP590k16h16_49 : entry false policyP590k16h16 16 16 40468 33029 4 854543606126 17548 26322 = true := by
  decide +kernel

private theorem partP590k16h16_50 : entry false policyP590k16h16 16 16 33029 19406 4 888581551136 17548 26322 = true := by
  decide +kernel

private theorem partP590k16h16_51 : entry false policyP590k16h16 16 16 19406 0 3 452544 17548 26322 = true := by
  decide +kernel

private theorem partP590k16h16_52 : entry false policyP590k16h16 16 16 47008 44844 4 791159585096 26322 35096 = true := by
  decide +kernel

private theorem partP590k16h16_53 : entry false policyP590k16h16 16 16 44844 41035 4 800773570860 26322 35096 = true := by
  decide +kernel

private theorem partP590k16h16_54 : entry false policyP590k16h16 16 16 41035 34221 4 817825543872 26322 35096 = true := by
  decide +kernel

private theorem partP590k16h16_55 : entry false policyP590k16h16 16 16 34221 21768 4 848741487760 26322 35096 = true := by
  decide +kernel

private theorem partP590k16h16_56 : entry false policyP590k16h16 16 16 21768 0 3 430966 26322 35096 = true := by
  decide +kernel

private theorem chainP590k16h16_46 : ChainAt false policyP590k16h16 16 16 47008 17548 35096 :=
  ChainAt.split (mid:=26322) (ChainAt.cons partP590k16h16_47 (ChainAt.cons partP590k16h16_48 (ChainAt.cons partP590k16h16_49 (ChainAt.cons partP590k16h16_50 (ChainAt.endAt partP590k16h16_51))))) (ChainAt.cons partP590k16h16_52 (ChainAt.cons partP590k16h16_53 (ChainAt.cons partP590k16h16_54 (ChainAt.cons partP590k16h16_55 (ChainAt.endAt partP590k16h16_56)))))

private theorem chainP590k16h16_29 : ChainAt false policyP590k16h16 16 16 49982 0 35096 :=
  ChainAt.split (mid:=17548) (ChainAt.cons partP590k16h16_30 (ChainAt.cons partP590k16h16_31 (ChainAt.cons partP590k16h16_32 (ChainAt.cons partP590k16h16_33 (ChainAt.cons partP590k16h16_34 (ChainAt.cons partP590k16h16_35 (ChainAt.cons partP590k16h16_36 (ChainAt.cons partP590k16h16_37 (ChainAt.cons partP590k16h16_38 (ChainAt.cons partP590k16h16_39 (ChainAt.cons partP590k16h16_40 (ChainAt.endAt partP590k16h16_41)))))))))))) (ChainAt.cons partP590k16h16_42 (ChainAt.cons partP590k16h16_43 (ChainAt.cons partP590k16h16_44 (ChainAt.cons partP590k16h16_45 (chainP590k16h16_46)))))

private theorem chainP590k16h16_27 : ChainAt false policyP590k16h16 16 16 50770 0 35096 :=
  ChainAt.cons partP590k16h16_27 (ChainAt.cons partP590k16h16_28 (chainP590k16h16_29))

private theorem partP590k16h16_57 : entry false policyP590k16h16 16 16 55239 52969 4 853437 35096 70193 = true := by
  decide +kernel

private theorem partP590k16h16_58 : entry false policyP590k16h16 16 16 52969 51530 4 829787 35096 70193 = true := by
  decide +kernel

private theorem partP590k16h16_59 : entry false policyP590k16h16 16 16 51530 50646 4 814405 35096 70193 = true := by
  decide +kernel

private theorem partP590k16h16_60 : entry false policyP590k16h16 16 16 50646 50053 4 804795 35096 70193 = true := by
  decide +kernel

private theorem partP590k16h16_61 : entry false policyP590k16h16 16 16 50053 49685 4 798277 35096 70193 = true := by
  decide +kernel

private theorem partP590k16h16_62 : entry false policyP590k16h16 16 16 49685 49440 4 794203 35096 70193 = true := by
  decide +kernel

private theorem partP590k16h16_63 : entry false policyP590k16h16 16 16 49440 49151 4 791477 35096 70193 = true := by
  decide +kernel

private theorem partP590k16h16_65 : entry false policyP590k16h16 16 16 49151 47831 4 788249 35096 52644 = true := by
  decide +kernel

private theorem partP590k16h16_66 : entry false policyP590k16h16 16 16 47831 47034 4 773315 35096 52644 = true := by
  decide +kernel

private theorem partP590k16h16_67 : entry false policyP590k16h16 16 16 47034 46504 4 764141 35096 52644 = true := by
  decide +kernel

private theorem partP590k16h16_68 : entry false policyP590k16h16 16 16 46504 46164 4 757973 35096 52644 = true := by
  decide +kernel

private theorem partP590k16h16_69 : entry false policyP590k16h16 16 16 46164 45943 4 753985 35096 52644 = true := by
  decide +kernel

private theorem partP590k16h16_71 : entry false policyP590k16h16 16 16 45943 43149 4 762021513400 35096 43870 = true := by
  decide +kernel

private theorem partP590k16h16_72 : entry false policyP590k16h16 16 16 43149 38113 4 774405491958 35096 43870 = true := by
  decide +kernel

private theorem partP590k16h16_73 : entry false policyP590k16h16 16 16 38113 29013 4 796945448546 35096 43870 = true := by
  decide +kernel

private theorem partP590k16h16_74 : entry false policyP590k16h16 16 16 29013 11759 4 838417346132 35096 43870 = true := by
  decide +kernel

private theorem chainP590k16h16_75 : ChainAt false policyP590k16h16 16 16 11759 35096 43870 :=
  ChainAt.close (by decide +kernel : min 43870 (Maple.exteriorCost 11759) < 35096)

private theorem chainP590k16h16_74 : ChainAt false policyP590k16h16 16 16 29013 35096 43870 :=
  ChainAt.cons partP590k16h16_74 (chainP590k16h16_75)

private theorem partP590k16h16_76 : entry false policyP590k16h16 16 16 45943 43249 4 728313445524 43870 52644 = true := by
  decide +kernel

private theorem partP590k16h16_77 : entry false policyP590k16h16 16 16 43249 38345 4 740185421962 43870 52644 = true := by
  decide +kernel

private theorem partP590k16h16_78 : entry false policyP590k16h16 16 16 38345 29374 4 761997373110 43870 52644 = true := by
  decide +kernel

private theorem partP590k16h16_79 : entry false policyP590k16h16 16 16 29374 12013 4 802605249836 43870 52644 = true := by
  decide +kernel

private theorem chainP590k16h16_80 : ChainAt false policyP590k16h16 16 16 12013 43870 52644 :=
  ChainAt.close (by decide +kernel : min 52644 (Maple.exteriorCost 12013) < 43870)

private theorem chainP590k16h16_79 : ChainAt false policyP590k16h16 16 16 29374 43870 52644 :=
  ChainAt.cons partP590k16h16_79 (chainP590k16h16_80)

private theorem chainP590k16h16_70 : ChainAt false policyP590k16h16 16 16 45943 35096 52644 :=
  ChainAt.split (mid:=43870) (ChainAt.cons partP590k16h16_71 (ChainAt.cons partP590k16h16_72 (ChainAt.cons partP590k16h16_73 (chainP590k16h16_74)))) (ChainAt.cons partP590k16h16_76 (ChainAt.cons partP590k16h16_77 (ChainAt.cons partP590k16h16_78 (chainP590k16h16_79))))

private theorem partP590k16h16_81 : entry false policyP590k16h16 16 16 49151 47206 4 722273 52644 70193 = true := by
  decide +kernel

private theorem partP590k16h16_82 : entry false policyP590k16h16 16 16 47206 45905 4 696363 52644 70193 = true := by
  decide +kernel

private theorem partP590k16h16_83 : entry false policyP590k16h16 16 16 45905 45003 4 678373 52644 70193 = true := by
  decide +kernel

private theorem partP590k16h16_84 : entry false policyP590k16h16 16 16 45003 44233 4 698865364422 52644 70193 = true := by
  decide +kernel

private theorem partP590k16h16_85 : entry false policyP590k16h16 16 16 44233 42787 4 702239356620 52644 70193 = true := by
  decide +kernel

private theorem partP590k16h16_86 : entry false policyP590k16h16 16 16 42787 40178 4 708593341342 52644 70193 = true := by
  decide +kernel

private theorem partP590k16h16_87 : entry false policyP590k16h16 16 16 40178 35426 4 720111311384 52644 70193 = true := by
  decide +kernel

private theorem partP590k16h16_88 : entry false policyP590k16h16 16 16 35426 25597 4 504716 52644 70193 = true := by
  decide +kernel

private theorem chainP590k16h16_89 : ChainAt false policyP590k16h16 16 16 25597 52644 70193 :=
  ChainAt.close (by decide +kernel : min 70193 (Maple.exteriorCost 25597) < 52644)

private theorem chainP590k16h16_64 : ChainAt false policyP590k16h16 16 16 49151 35096 70193 :=
  ChainAt.split (mid:=52644) (ChainAt.cons partP590k16h16_65 (ChainAt.cons partP590k16h16_66 (ChainAt.cons partP590k16h16_67 (ChainAt.cons partP590k16h16_68 (ChainAt.cons partP590k16h16_69 (chainP590k16h16_70)))))) (ChainAt.cons partP590k16h16_81 (ChainAt.cons partP590k16h16_82 (ChainAt.cons partP590k16h16_83 (ChainAt.cons partP590k16h16_84 (ChainAt.cons partP590k16h16_85 (ChainAt.cons partP590k16h16_86 (ChainAt.cons partP590k16h16_87 (ChainAt.cons partP590k16h16_88 (chainP590k16h16_89)))))))))

private theorem chainP590k16h16_60 : ChainAt false policyP590k16h16 16 16 50646 35096 70193 :=
  ChainAt.cons partP590k16h16_60 (ChainAt.cons partP590k16h16_61 (ChainAt.cons partP590k16h16_62 (ChainAt.cons partP590k16h16_63 (chainP590k16h16_64))))

private theorem chainP590k16h16_23 : ChainAt false policyP590k16h16 16 16 55239 0 70193 :=
  ChainAt.split (mid:=35096) (ChainAt.cons partP590k16h16_24 (ChainAt.cons partP590k16h16_25 (ChainAt.cons partP590k16h16_26 (chainP590k16h16_27)))) (ChainAt.cons partP590k16h16_57 (ChainAt.cons partP590k16h16_58 (ChainAt.cons partP590k16h16_59 (chainP590k16h16_60))))

private theorem partP590k16h16_90 : entry false policyP590k16h16 16 16 65266 60866 4 852715 70193 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_91 : entry false policyP590k16h16 16 16 60866 57308 4 801181 70193 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_92 : entry false policyP590k16h16 16 16 57308 54331 4 756345 70193 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_93 : entry false policyP590k16h16 16 16 54331 51673 4 716139 70193 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_94 : entry false policyP590k16h16 16 16 51673 49412 4 677689 70193 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_95 : entry false policyP590k16h16 16 16 49412 47207 4 642653 70193 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_96 : entry false policyP590k16h16 16 16 47207 44527 5 605933 70193 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_97 : entry false policyP590k16h16 16 16 44527 40835 5 556931 70193 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_98 : entry false policyP590k16h16 16 16 40835 34557 4 477850 70193 1000000 = true := by
  decide +kernel

private theorem partP590k16h16_99 : entry false policyP590k16h16 16 16 34557 16541 4 677950927090 70193 1000000 = true := by
  decide +kernel

private theorem chainP590k16h16_100 : ChainAt false policyP590k16h16 16 16 16541 70193 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 16541) < 70193)

private theorem chainP590k16h16_16 : ChainAt false policyP590k16h16 16 16 65266 0 1000000 :=
  ChainAt.split (mid:=70193) (ChainAt.cons partP590k16h16_17 (ChainAt.cons partP590k16h16_18 (ChainAt.cons partP590k16h16_19 (ChainAt.cons partP590k16h16_20 (ChainAt.cons partP590k16h16_21 (ChainAt.cons partP590k16h16_22 (chainP590k16h16_23))))))) (ChainAt.cons partP590k16h16_90 (ChainAt.cons partP590k16h16_91 (ChainAt.cons partP590k16h16_92 (ChainAt.cons partP590k16h16_93 (ChainAt.cons partP590k16h16_94 (ChainAt.cons partP590k16h16_95 (ChainAt.cons partP590k16h16_96 (ChainAt.cons partP590k16h16_97 (ChainAt.cons partP590k16h16_98 (ChainAt.cons partP590k16h16_99 (chainP590k16h16_100)))))))))))

private theorem chainP590k16h16_13 : ChainAt false policyP590k16h16 16 16 66521 0 1000000 :=
  ChainAt.cons partP590k16h16_13 (ChainAt.cons partP590k16h16_14 (ChainAt.cons partP590k16h16_15 (chainP590k16h16_16)))

private theorem coverP590k16h16 : Covers false policyP590k16h16 16 16 :=
  ChainAt.cons partP590k16h16_0 (ChainAt.cons partP590k16h16_1 (ChainAt.cons partP590k16h16_2 (ChainAt.cons partP590k16h16_3 (ChainAt.cons partP590k16h16_4 (ChainAt.cons partP590k16h16_5 (ChainAt.cons partP590k16h16_6 (ChainAt.cons partP590k16h16_7 (ChainAt.cons partP590k16h16_8 (ChainAt.cons partP590k16h16_9 (ChainAt.cons partP590k16h16_10 (ChainAt.cons partP590k16h16_11 (ChainAt.cons partP590k16h16_12 (chainP590k16h16_13)))))))))))))

theorem rangeP590k16h16 : Section false 590 603 16 16 :=
  section_of (p:=9591) (u:=97487) (P:=32909) coverP590k16h16 tollP590k16h16 gainP590k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestForceCheck
