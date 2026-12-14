module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 590 to 596, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL590k16h16 : Mid.Policy := ⟨590, 596, 8, 5, 9460, 101109, false⟩

private theorem gainL590k16h16 : WorstPoint.Gram.checkGain true 15 37471 590 7 = true := by
  decide +kernel

private theorem tollL590k16h16 : WorstPoint.crestToll policyL590k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL590k16h16_0 : entry false policyL590k16h16 16 16 254000 154324 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_1 : entry false policyL590k16h16 16 16 154324 133056 4 1574875 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_2 : entry false policyL590k16h16 16 16 133056 120756 4 1462585 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_3 : entry false policyL590k16h16 16 16 120756 107820 4 1393511 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_4 : entry false policyL590k16h16 16 16 107820 97423 4 1316951 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_5 : entry false policyL590k16h16 16 16 97423 89869 4 1252019 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_6 : entry false policyL590k16h16 16 16 89869 84651 4 1202639 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_7 : entry false policyL590k16h16 16 16 84651 80998 4 1167305 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_8 : entry false policyL590k16h16 16 16 80998 78249 4 1141917 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_9 : entry false policyL590k16h16 16 16 78249 76350 4 1122433 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_10 : entry false policyL590k16h16 16 16 76350 75053 4 1108773 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_11 : entry false policyL590k16h16 16 16 75053 74086 4 1099345 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_12 : entry false policyL590k16h16 16 16 74086 73439 4 1092261 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_13 : entry false policyL590k16h16 16 16 73439 72776 4 1087497 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_14 : entry false policyL590k16h16 16 16 72776 72313 4 1082593 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_15 : entry false policyL590k16h16 16 16 72313 71965 4 1079155 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_16 : entry false policyL590k16h16 16 16 71965 71738 4 1076563 0 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_18 : entry false policyL590k16h16 16 16 71738 67108 4 1074871 0 77789 = true := by
  decide +kernel

private theorem partL590k16h16_19 : entry false policyL590k16h16 16 16 67108 64520 4 1039721 0 77789 = true := by
  decide +kernel

private theorem partL590k16h16_20 : entry false policyL590k16h16 16 16 64520 62994 4 1019543 0 77789 = true := by
  decide +kernel

private theorem partL590k16h16_21 : entry false policyL590k16h16 16 16 62994 62167 4 1007457 0 77789 = true := by
  decide +kernel

private theorem partL590k16h16_22 : entry false policyL590k16h16 16 16 62167 61690 4 1000845 0 77789 = true := by
  decide +kernel

private theorem partL590k16h16_23 : entry false policyL590k16h16 16 16 61690 61429 4 997011 0 77789 = true := by
  decide +kernel

private theorem partL590k16h16_25 : entry false policyL590k16h16 16 16 61429 58916 4 994907 0 38894 = true := by
  decide +kernel

private theorem partL590k16h16_26 : entry false policyL590k16h16 16 16 58916 57522 4 974417 0 38894 = true := by
  decide +kernel

private theorem partL590k16h16_27 : entry false policyL590k16h16 16 16 57522 56773 4 962861 0 38894 = true := by
  decide +kernel

private theorem partL590k16h16_28 : entry false policyL590k16h16 16 16 56773 56325 4 956595 0 38894 = true := by
  decide +kernel

private theorem partL590k16h16_29 : entry false policyL590k16h16 16 16 56325 56007 4 952827 0 38894 = true := by
  decide +kernel

private theorem partL590k16h16_31 : entry false policyL590k16h16 16 16 56007 54557 4 950143 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_32 : entry false policyL590k16h16 16 16 54557 53687 4 937809 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_33 : entry false policyL590k16h16 16 16 53687 53114 4 866055796384 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_34 : entry false policyL590k16h16 16 16 53114 52151 4 868603793972 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_35 : entry false policyL590k16h16 16 16 52151 50547 4 872893789866 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_36 : entry false policyL590k16h16 16 16 50547 47797 4 880061782878 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_37 : entry false policyL590k16h16 16 16 47797 43083 4 892417770428 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_38 : entry false policyL590k16h16 16 16 43083 35025 4 913801747568 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_39 : entry false policyL590k16h16 16 16 35025 20962 4 950971703080 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_40 : entry false policyL590k16h16 16 16 20962 0 3 582642 0 19447 = true := by
  decide +kernel

private theorem partL590k16h16_41 : entry false policyL590k16h16 16 16 56007 54694 4 903829 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_42 : entry false policyL590k16h16 16 16 54694 53905 4 891547 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_43 : entry false policyL590k16h16 16 16 53905 53434 4 884081 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_44 : entry false policyL590k16h16 16 16 53434 53139 4 879593 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_45 : entry false policyL590k16h16 16 16 53139 52746 4 792991669758 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_46 : entry false policyL590k16h16 16 16 52746 52088 4 794717667706 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_47 : entry false policyL590k16h16 16 16 52088 50980 4 797611664238 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_48 : entry false policyL590k16h16 16 16 50980 49102 4 802497658300 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_49 : entry false policyL590k16h16 16 16 49102 45886 4 810805647922 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_50 : entry false policyL590k16h16 16 16 45886 40404 4 825123629178 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_51 : entry false policyL590k16h16 16 16 40404 30951 4 849799593916 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_52 : entry false policyL590k16h16 16 16 30951 14092 4 893177519664 19447 38894 = true := by
  decide +kernel

private theorem partL590k16h16_53 : entry false policyL590k16h16 16 16 14092 0 2 309630 19447 38894 = true := by
  decide +kernel

private theorem chainL590k16h16_51 : ChainAt false policyL590k16h16 16 16 40404 19447 38894 :=
  ChainAt.cons partL590k16h16_51 (ChainAt.cons partL590k16h16_52 (ChainAt.endAt partL590k16h16_53))

private theorem chainL590k16h16_30 : ChainAt false policyL590k16h16 16 16 56007 0 38894 :=
  ChainAt.split (mid:=19447) (ChainAt.cons partL590k16h16_31 (ChainAt.cons partL590k16h16_32 (ChainAt.cons partL590k16h16_33 (ChainAt.cons partL590k16h16_34 (ChainAt.cons partL590k16h16_35 (ChainAt.cons partL590k16h16_36 (ChainAt.cons partL590k16h16_37 (ChainAt.cons partL590k16h16_38 (ChainAt.cons partL590k16h16_39 (ChainAt.endAt partL590k16h16_40)))))))))) (ChainAt.cons partL590k16h16_41 (ChainAt.cons partL590k16h16_42 (ChainAt.cons partL590k16h16_43 (ChainAt.cons partL590k16h16_44 (ChainAt.cons partL590k16h16_45 (ChainAt.cons partL590k16h16_46 (ChainAt.cons partL590k16h16_47 (ChainAt.cons partL590k16h16_48 (ChainAt.cons partL590k16h16_49 (ChainAt.cons partL590k16h16_50 (chainL590k16h16_51)))))))))))

private theorem chainL590k16h16_27 : ChainAt false policyL590k16h16 16 16 57522 0 38894 :=
  ChainAt.cons partL590k16h16_27 (ChainAt.cons partL590k16h16_28 (ChainAt.cons partL590k16h16_29 (chainL590k16h16_30)))

private theorem partL590k16h16_54 : entry false policyL590k16h16 16 16 61429 59174 4 904563 38894 77789 = true := by
  decide +kernel

private theorem partL590k16h16_55 : entry false policyL590k16h16 16 16 59174 57811 4 882351 38894 77789 = true := by
  decide +kernel

private theorem partL590k16h16_56 : entry false policyL590k16h16 16 16 57811 57011 4 868621 38894 77789 = true := by
  decide +kernel

private theorem partL590k16h16_57 : entry false policyL590k16h16 16 16 57011 56511 4 860451 38894 77789 = true := by
  decide +kernel

private theorem partL590k16h16_58 : entry false policyL590k16h16 16 16 56511 56116 4 855299 38894 77789 = true := by
  decide +kernel

private theorem partL590k16h16_60 : entry false policyL590k16h16 16 16 56116 54628 4 851205 38894 58341 = true := by
  decide +kernel

private theorem partL590k16h16_61 : entry false policyL590k16h16 16 16 54628 53690 4 835585 38894 58341 = true := by
  decide +kernel

private theorem partL590k16h16_62 : entry false policyL590k16h16 16 16 53690 53118 4 825571 38894 58341 = true := by
  decide +kernel

private theorem partL590k16h16_63 : entry false policyL590k16h16 16 16 53118 52737 4 819397 38894 58341 = true := by
  decide +kernel

private theorem partL590k16h16_65 : entry false policyL590k16h16 16 16 52737 49941 4 719991535244 38894 48617 = true := by
  decide +kernel

private theorem partL590k16h16_66 : entry false policyL590k16h16 16 16 49941 45028 4 732167516284 38894 48617 = true := by
  decide +kernel

private theorem partL590k16h16_67 : entry false policyL590k16h16 16 16 45028 36409 4 753763479536 38894 48617 = true := by
  decide +kernel

private theorem partL590k16h16_68 : entry false policyL590k16h16 16 16 36409 20814 4 792285400312 38894 48617 = true := by
  decide +kernel

private theorem partL590k16h16_69 : entry false policyL590k16h16 16 16 20814 0 3 248400 38894 48617 = true := by
  decide +kernel

private theorem partL590k16h16_70 : entry false policyL590k16h16 16 16 52737 50044 4 682885465032 48617 58341 = true := by
  decide +kernel

private theorem partL590k16h16_71 : entry false policyL590k16h16 16 16 50044 45264 4 694541444302 48617 58341 = true := by
  decide +kernel

private theorem partL590k16h16_72 : entry false policyL590k16h16 16 16 45264 36817 4 715413403304 48617 58341 = true := by
  decide +kernel

private theorem partL590k16h16_73 : entry false policyL590k16h16 16 16 36817 21317 4 752895311450 48617 58341 = true := by
  decide +kernel

private theorem chainL590k16h16_74 : ChainAt false policyL590k16h16 16 16 21317 48617 58341 :=
  ChainAt.close (by decide +kernel : min 58341 (Maple.exteriorCost 21317) < 48617)

private theorem chainL590k16h16_64 : ChainAt false policyL590k16h16 16 16 52737 38894 58341 :=
  ChainAt.split (mid:=48617) (ChainAt.cons partL590k16h16_65 (ChainAt.cons partL590k16h16_66 (ChainAt.cons partL590k16h16_67 (ChainAt.cons partL590k16h16_68 (ChainAt.endAt partL590k16h16_69))))) (ChainAt.cons partL590k16h16_70 (ChainAt.cons partL590k16h16_71 (ChainAt.cons partL590k16h16_72 (ChainAt.cons partL590k16h16_73 (chainL590k16h16_74)))))

private theorem partL590k16h16_75 : entry false policyL590k16h16 16 16 56116 54118 4 787085 58341 77789 = true := by
  decide +kernel

private theorem partL590k16h16_76 : entry false policyL590k16h16 16 16 54118 52794 4 762669 58341 77789 = true := by
  decide +kernel

private theorem partL590k16h16_77 : entry false policyL590k16h16 16 16 52794 51936 4 745967 58341 77789 = true := by
  decide +kernel

private theorem partL590k16h16_78 : entry false policyL590k16h16 16 16 51936 51331 4 649393384290 58341 77789 = true := by
  decide +kernel

private theorem partL590k16h16_79 : entry false policyL590k16h16 16 16 51331 50245 4 651995378968 58341 77789 = true := by
  decide +kernel

private theorem partL590k16h16_80 : entry false policyL590k16h16 16 16 50245 48339 4 656675369156 58341 77789 = true := by
  decide +kernel

private theorem partL590k16h16_81 : entry false policyL590k16h16 16 16 48339 44964 4 664915351066 58341 77789 = true := by
  decide +kernel

private theorem partL590k16h16_82 : entry false policyL590k16h16 16 16 44964 39029 4 679599315844 58341 77789 = true := by
  decide +kernel

private theorem partL590k16h16_83 : entry false policyL590k16h16 16 16 39029 27479 4 534138 58341 77789 = true := by
  decide +kernel

private theorem chainL590k16h16_84 : ChainAt false policyL590k16h16 16 16 27479 58341 77789 :=
  ChainAt.close (by decide +kernel : min 77789 (Maple.exteriorCost 27479) < 58341)

private theorem chainL590k16h16_59 : ChainAt false policyL590k16h16 16 16 56116 38894 77789 :=
  ChainAt.split (mid:=58341) (ChainAt.cons partL590k16h16_60 (ChainAt.cons partL590k16h16_61 (ChainAt.cons partL590k16h16_62 (ChainAt.cons partL590k16h16_63 (chainL590k16h16_64))))) (ChainAt.cons partL590k16h16_75 (ChainAt.cons partL590k16h16_76 (ChainAt.cons partL590k16h16_77 (ChainAt.cons partL590k16h16_78 (ChainAt.cons partL590k16h16_79 (ChainAt.cons partL590k16h16_80 (ChainAt.cons partL590k16h16_81 (ChainAt.cons partL590k16h16_82 (ChainAt.cons partL590k16h16_83 (chainL590k16h16_84))))))))))

private theorem chainL590k16h16_56 : ChainAt false policyL590k16h16 16 16 57811 38894 77789 :=
  ChainAt.cons partL590k16h16_56 (ChainAt.cons partL590k16h16_57 (ChainAt.cons partL590k16h16_58 (chainL590k16h16_59)))

private theorem chainL590k16h16_24 : ChainAt false policyL590k16h16 16 16 61429 0 77789 :=
  ChainAt.split (mid:=38894) (ChainAt.cons partL590k16h16_25 (ChainAt.cons partL590k16h16_26 (chainL590k16h16_27))) (ChainAt.cons partL590k16h16_54 (ChainAt.cons partL590k16h16_55 (chainL590k16h16_56)))

private theorem partL590k16h16_85 : entry false policyL590k16h16 16 16 71738 67397 4 900507 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_86 : entry false policyL590k16h16 16 16 67397 63930 4 852087 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_87 : entry false policyL590k16h16 16 16 63930 61143 4 810835 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_88 : entry false policyL590k16h16 16 16 61143 58852 4 775677 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_89 : entry false policyL590k16h16 16 16 58852 56870 4 745199 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_90 : entry false policyL590k16h16 16 16 56870 55205 4 717491 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_91 : entry false policyL590k16h16 16 16 55205 53630 4 693105 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_92 : entry false policyL590k16h16 16 16 53630 52169 5 668965 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_93 : entry false policyL590k16h16 16 16 52169 50307 5 645501 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_94 : entry false policyL590k16h16 16 16 50307 47737 5 613847 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_95 : entry false policyL590k16h16 16 16 47737 43656 4 566132 77789 1000000 = true := by
  decide +kernel

private theorem partL590k16h16_96 : entry false policyL590k16h16 16 16 43656 33470 4 611533087462 77789 1000000 = true := by
  decide +kernel

private theorem chainL590k16h16_97 : ChainAt false policyL590k16h16 16 16 33470 77789 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 33470) < 77789)

private theorem chainL590k16h16_94 : ChainAt false policyL590k16h16 16 16 50307 77789 1000000 :=
  ChainAt.cons partL590k16h16_94 (ChainAt.cons partL590k16h16_95 (ChainAt.cons partL590k16h16_96 (chainL590k16h16_97)))

private theorem chainL590k16h16_17 : ChainAt false policyL590k16h16 16 16 71738 0 1000000 :=
  ChainAt.split (mid:=77789) (ChainAt.cons partL590k16h16_18 (ChainAt.cons partL590k16h16_19 (ChainAt.cons partL590k16h16_20 (ChainAt.cons partL590k16h16_21 (ChainAt.cons partL590k16h16_22 (ChainAt.cons partL590k16h16_23 (chainL590k16h16_24))))))) (ChainAt.cons partL590k16h16_85 (ChainAt.cons partL590k16h16_86 (ChainAt.cons partL590k16h16_87 (ChainAt.cons partL590k16h16_88 (ChainAt.cons partL590k16h16_89 (ChainAt.cons partL590k16h16_90 (ChainAt.cons partL590k16h16_91 (ChainAt.cons partL590k16h16_92 (ChainAt.cons partL590k16h16_93 (chainL590k16h16_94))))))))))

private theorem chainL590k16h16_13 : ChainAt false policyL590k16h16 16 16 73439 0 1000000 :=
  ChainAt.cons partL590k16h16_13 (ChainAt.cons partL590k16h16_14 (ChainAt.cons partL590k16h16_15 (ChainAt.cons partL590k16h16_16 (chainL590k16h16_17))))

private theorem coverL590k16h16 : Covers false policyL590k16h16 16 16 :=
  ChainAt.cons partL590k16h16_0 (ChainAt.cons partL590k16h16_1 (ChainAt.cons partL590k16h16_2 (ChainAt.cons partL590k16h16_3 (ChainAt.cons partL590k16h16_4 (ChainAt.cons partL590k16h16_5 (ChainAt.cons partL590k16h16_6 (ChainAt.cons partL590k16h16_7 (ChainAt.cons partL590k16h16_8 (ChainAt.cons partL590k16h16_9 (ChainAt.cons partL590k16h16_10 (ChainAt.cons partL590k16h16_11 (ChainAt.cons partL590k16h16_12 (chainL590k16h16_13)))))))))))))

theorem rangeL590k16h16 : Section 590 596 16 16 :=
  section_of (p:=9460) (u:=101109) (P:=37471) coverL590k16h16 tollL590k16h16 gainL590k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
