module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 450 to 474, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL450k19h19 : Mid.Policy := ⟨450, 474, 36, 19, 14372, 108427, false⟩

private theorem gainL450k19h19 : WorstPoint.Gram.checkGain true 18 43973 450 25 = true := by
  decide +kernel

private theorem tollL450k19h19 : WorstPoint.crestToll policyL450k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL450k19h19_2 : entry false policyL450k19h19 19 19 254000 246065 5 1999 0 250000 = true := by
  decide +kernel

private theorem partL450k19h19_4 : entry false policyL450k19h19 19 19 246065 237758 5 1989199 0 125000 = true := by
  decide +kernel

private theorem partL450k19h19_5 : entry false policyL450k19h19 19 19 237758 234106 5 1955419 0 125000 = true := by
  decide +kernel

private theorem partL450k19h19_6 : entry false policyL450k19h19 19 19 234106 232412 5 1940383 0 125000 = true := by
  decide +kernel

private theorem partL450k19h19_8 : entry false policyL450k19h19 19 19 232412 226178 5 1933367 0 62500 = true := by
  decide +kernel

private theorem partL450k19h19_9 : entry false policyL450k19h19 19 19 226178 218376 5 1907329 0 62500 = true := by
  decide +kernel

private theorem partL450k19h19_10 : entry false policyL450k19h19 19 19 218376 214454 5 1874231 0 62500 = true := by
  decide +kernel

private theorem partL450k19h19_11 : entry false policyL450k19h19 19 19 214454 211495 5 1857369 0 62500 = true := by
  decide +kernel

private theorem partL450k19h19_13 : entry false policyL450k19h19 19 19 211495 205827 5 1844545 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_14 : entry false policyL450k19h19 19 19 205827 201622 5 1819729 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_15 : entry false policyL450k19h19 19 19 201622 198852 5 186045987138 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_16 : entry false policyL450k19h19 19 19 198852 195878 5 194995983708 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_17 : entry false policyL450k19h19 19 19 195878 190944 5 204639979964 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_18 : entry false policyL450k19h19 19 19 190944 184653 5 220725973610 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_19 : entry false policyL450k19h19 19 19 184653 174543 5 241389965240 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_20 : entry false policyL450k19h19 19 19 174543 159911 5 274969951102 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_21 : entry false policyL450k19h19 19 19 159911 140346 5 324423928978 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_22 : entry false policyL450k19h19 19 19 140346 114107 5 392229895740 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_23 : entry false policyL450k19h19 19 19 114107 79259 5 486473842662 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_24 : entry false policyL450k19h19 19 19 79259 36751 5 618333749452 0 31250 = true := by
  decide +kernel

private theorem partL450k19h19_25 : entry false policyL450k19h19 19 19 36751 0 3 771824 0 31250 = true := by
  decide +kernel

private theorem chainL450k19h19_13 : ChainAt false policyL450k19h19 19 19 211495 0 31250 :=
  ChainAt.cons partL450k19h19_13 (ChainAt.cons partL450k19h19_14 (ChainAt.cons partL450k19h19_15 (ChainAt.cons partL450k19h19_16 (ChainAt.cons partL450k19h19_17 (ChainAt.cons partL450k19h19_18 (ChainAt.cons partL450k19h19_19 (ChainAt.cons partL450k19h19_20 (ChainAt.cons partL450k19h19_21 (ChainAt.cons partL450k19h19_22 (ChainAt.cons partL450k19h19_23 (ChainAt.cons partL450k19h19_24 (ChainAt.endAt partL450k19h19_25))))))))))))

private theorem partL450k19h19_26 : entry false policyL450k19h19 19 19 211495 204846 5 1838893 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_27 : entry false policyL450k19h19 19 19 204846 200765 5 1808605 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_28 : entry false policyL450k19h19 19 19 200765 197919 5 78043867794 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_29 : entry false policyL450k19h19 19 19 197919 193179 5 87147863626 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_30 : entry false policyL450k19h19 19 19 193179 187188 5 102385856530 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_31 : entry false policyL450k19h19 19 19 187188 177439 5 121779847264 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_32 : entry false policyL450k19h19 19 19 177439 163456 5 153669831426 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_33 : entry false policyL450k19h19 19 19 163456 144857 5 200155806876 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_34 : entry false policyL450k19h19 19 19 144857 119946 5 263429770240 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_35 : entry false policyL450k19h19 19 19 119946 87729 5 350985711946 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_36 : entry false policyL450k19h19 19 19 87729 48472 5 469591612996 31250 62500 = true := by
  decide +kernel

private theorem partL450k19h19_37 : entry false policyL450k19h19 19 19 48472 4075 5 623793418932 31250 62500 = true := by
  decide +kernel

private theorem chainL450k19h19_38 : ChainAt false policyL450k19h19 19 19 4075 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 4075) < 31250)

private theorem chainL450k19h19_26 : ChainAt false policyL450k19h19 19 19 211495 31250 62500 :=
  ChainAt.cons partL450k19h19_26 (ChainAt.cons partL450k19h19_27 (ChainAt.cons partL450k19h19_28 (ChainAt.cons partL450k19h19_29 (ChainAt.cons partL450k19h19_30 (ChainAt.cons partL450k19h19_31 (ChainAt.cons partL450k19h19_32 (ChainAt.cons partL450k19h19_33 (ChainAt.cons partL450k19h19_34 (ChainAt.cons partL450k19h19_35 (ChainAt.cons partL450k19h19_36 (ChainAt.cons partL450k19h19_37 (chainL450k19h19_38))))))))))))

private theorem chainL450k19h19_12 : ChainAt false policyL450k19h19 19 19 211495 0 62500 :=
  ChainAt.split (mid:=31250) (chainL450k19h19_13) (chainL450k19h19_26)

private theorem partL450k19h19_39 : entry false policyL450k19h19 19 19 232412 225867 5 1928395 62500 125000 = true := by
  decide +kernel

private theorem partL450k19h19_40 : entry false policyL450k19h19 19 19 225867 216700 5 1899041 62500 125000 = true := by
  decide +kernel

private theorem partL450k19h19_41 : entry false policyL450k19h19 19 19 216700 210781 5 1857087 62500 125000 = true := by
  decide +kernel

private theorem partL450k19h19_42 : entry false policyL450k19h19 19 19 210781 208124 5 1829449 62500 125000 = true := by
  decide +kernel

private theorem partL450k19h19_43 : entry false policyL450k19h19 19 19 208124 206099 5 1816895 62500 125000 = true := by
  decide +kernel

private theorem partL450k19h19_45 : entry false policyL450k19h19 19 19 206099 200344 5 1807265 62500 93750 = true := by
  decide +kernel

private theorem partL450k19h19_46 : entry false policyL450k19h19 19 19 200344 195505 5 1779586 62500 93750 = true := by
  decide +kernel

private theorem partL450k19h19_47 : entry false policyL450k19h19 19 19 195505 189241 5 1755948 62500 93750 = true := by
  decide +kernel

private theorem partL450k19h19_48 : entry false policyL450k19h19 19 19 189241 179271 5 5111729940 62500 93750 = true := by
  decide +kernel

private theorem partL450k19h19_49 : entry false policyL450k19h19 19 19 179271 165208 5 37287711296 62500 93750 = true := by
  decide +kernel

private theorem partL450k19h19_50 : entry false policyL450k19h19 19 19 165208 145927 5 83401682738 62500 93750 = true := by
  decide +kernel

private theorem partL450k19h19_51 : entry false policyL450k19h19 19 19 145927 120944 5 148097638412 62500 93750 = true := by
  decide +kernel

private theorem partL450k19h19_52 : entry false policyL450k19h19 19 19 120944 88847 5 234669569132 62500 93750 = true := by
  decide +kernel

private theorem partL450k19h19_53 : entry false policyL450k19h19 19 19 88847 50469 5 351007449086 62500 93750 = true := by
  decide +kernel

private theorem partL450k19h19_54 : entry false policyL450k19h19 19 19 50469 7225 5 698446 62500 93750 = true := by
  decide +kernel

private theorem chainL450k19h19_55 : ChainAt false policyL450k19h19 19 19 7225 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 7225) < 62500)

private theorem partL450k19h19_56 : entry false policyL450k19h19 19 19 206099 199768 5 1799593 93750 125000 = true := by
  decide +kernel

private theorem partL450k19h19_57 : entry false policyL450k19h19 19 19 199768 194237 5 1767762 93750 125000 = true := by
  decide +kernel

private theorem partL450k19h19_58 : entry false policyL450k19h19 19 19 194237 187331 5 1739416 93750 125000 = true := by
  decide +kernel

private theorem partL450k19h19_59 : entry false policyL450k19h19 19 19 187331 175789 5 1703280 93750 125000 = true := by
  decide +kernel

private theorem partL450k19h19_60 : entry false policyL450k19h19 19 19 175789 159552 5 1640872 93750 125000 = true := by
  decide +kernel

private theorem partL450k19h19_61 : entry false policyL450k19h19 19 19 159552 138436 5 1548226 93750 125000 = true := by
  decide +kernel

private theorem partL450k19h19_62 : entry false policyL450k19h19 19 19 138436 109917 5 63023480322 93750 125000 = true := by
  decide +kernel

private theorem partL450k19h19_63 : entry false policyL450k19h19 19 19 109917 75214 5 162041376220 93750 125000 = true := by
  decide +kernel

private theorem partL450k19h19_64 : entry false policyL450k19h19 19 19 75214 36190 5 288737180222 93750 125000 = true := by
  decide +kernel

private theorem chainL450k19h19_65 : ChainAt false policyL450k19h19 19 19 36190 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 36190) < 93750)

private theorem chainL450k19h19_44 : ChainAt false policyL450k19h19 19 19 206099 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL450k19h19_45 (ChainAt.cons partL450k19h19_46 (ChainAt.cons partL450k19h19_47 (ChainAt.cons partL450k19h19_48 (ChainAt.cons partL450k19h19_49 (ChainAt.cons partL450k19h19_50 (ChainAt.cons partL450k19h19_51 (ChainAt.cons partL450k19h19_52 (ChainAt.cons partL450k19h19_53 (ChainAt.cons partL450k19h19_54 (chainL450k19h19_55))))))))))) (ChainAt.cons partL450k19h19_56 (ChainAt.cons partL450k19h19_57 (ChainAt.cons partL450k19h19_58 (ChainAt.cons partL450k19h19_59 (ChainAt.cons partL450k19h19_60 (ChainAt.cons partL450k19h19_61 (ChainAt.cons partL450k19h19_62 (ChainAt.cons partL450k19h19_63 (ChainAt.cons partL450k19h19_64 (chainL450k19h19_65))))))))))

private theorem chainL450k19h19_7 : ChainAt false policyL450k19h19 19 19 232412 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL450k19h19_8 (ChainAt.cons partL450k19h19_9 (ChainAt.cons partL450k19h19_10 (ChainAt.cons partL450k19h19_11 (chainL450k19h19_12))))) (ChainAt.cons partL450k19h19_39 (ChainAt.cons partL450k19h19_40 (ChainAt.cons partL450k19h19_41 (ChainAt.cons partL450k19h19_42 (ChainAt.cons partL450k19h19_43 (chainL450k19h19_44))))))

private theorem partL450k19h19_66 : entry false policyL450k19h19 19 19 246065 232378 5 1986921 125000 250000 = true := by
  decide +kernel

private theorem partL450k19h19_67 : entry false policyL450k19h19 19 19 232378 229558 5 1922499 125000 250000 = true := by
  decide +kernel

private theorem partL450k19h19_68 : entry false policyL450k19h19 19 19 229558 221002 5 1908915 125000 250000 = true := by
  decide +kernel

private theorem partL450k19h19_69 : entry false policyL450k19h19 19 19 221002 217992 5 1866999 125000 250000 = true := by
  decide +kernel

private theorem partL450k19h19_70 : entry false policyL450k19h19 19 19 217992 216591 5 1851991 125000 250000 = true := by
  decide +kernel

private theorem partL450k19h19_72 : entry false policyL450k19h19 19 19 216591 210497 5 1844957 125000 187500 = true := by
  decide +kernel

private theorem partL450k19h19_73 : entry false policyL450k19h19 19 19 210497 207097 5 1813993 125000 187500 = true := by
  decide +kernel

private theorem partL450k19h19_74 : entry false policyL450k19h19 19 19 207097 205221 5 1796447 125000 187500 = true := by
  decide +kernel

private theorem partL450k19h19_76 : entry false policyL450k19h19 19 19 205221 200139 5 1786679 125000 156250 = true := by
  decide +kernel

private theorem partL450k19h19_77 : entry false policyL450k19h19 19 19 200139 194943 5 1759900 125000 156250 = true := by
  decide +kernel

private theorem partL450k19h19_78 : entry false policyL450k19h19 19 19 194943 185022 5 1732020 125000 156250 = true := by
  decide +kernel

private theorem partL450k19h19_79 : entry false policyL450k19h19 19 19 185022 171887 5 1677272 125000 156250 = true := by
  decide +kernel

private theorem partL450k19h19_80 : entry false policyL450k19h19 19 19 171887 155323 5 1601364 125000 156250 = true := by
  decide +kernel

private theorem partL450k19h19_81 : entry false policyL450k19h19 19 19 155323 133111 5 1499054 125000 156250 = true := by
  decide +kernel

private theorem partL450k19h19_82 : entry false policyL450k19h19 19 19 133111 104027 5 1346914 125000 156250 = true := by
  decide +kernel

private theorem partL450k19h19_83 : entry false policyL450k19h19 19 19 104027 69269 5 72185179788 125000 156250 = true := by
  decide +kernel

private theorem partL450k19h19_84 : entry false policyL450k19h19 19 19 69269 28510 5 198698866984 125000 156250 = true := by
  decide +kernel

private theorem chainL450k19h19_85 : ChainAt false policyL450k19h19 19 19 28510 125000 156250 :=
  ChainAt.close (by decide +kernel : min 156250 (Maple.exteriorCost 28510) < 125000)

private theorem partL450k19h19_86 : entry false policyL450k19h19 19 19 205221 199149 5 1777363 156250 187500 = true := by
  decide +kernel

private theorem partL450k19h19_87 : entry false policyL450k19h19 19 19 199149 193594 5 1743698 156250 187500 = true := by
  decide +kernel

private theorem partL450k19h19_88 : entry false policyL450k19h19 19 19 193594 183476 5 1712192 156250 187500 = true := by
  decide +kernel

private theorem partL450k19h19_89 : entry false policyL450k19h19 19 19 183476 170367 5 1652894 156250 187500 = true := by
  decide +kernel

private theorem partL450k19h19_90 : entry false policyL450k19h19 19 19 170367 152964 5 1571904 156250 187500 = true := by
  decide +kernel

private theorem partL450k19h19_91 : entry false policyL450k19h19 19 19 152964 129257 5 1455516 156250 187500 = true := by
  decide +kernel

private theorem partL450k19h19_92 : entry false policyL450k19h19 19 19 129257 99941 5 1274458 156250 187500 = true := by
  decide +kernel

private theorem partL450k19h19_93 : entry false policyL450k19h19 19 19 99941 65730 5 985866 156250 187500 = true := by
  decide +kernel

private theorem chainL450k19h19_94 : ChainAt false policyL450k19h19 19 19 65730 156250 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 65730) < 156250)

private theorem chainL450k19h19_75 : ChainAt false policyL450k19h19 19 19 205221 125000 187500 :=
  ChainAt.split (mid:=156250) (ChainAt.cons partL450k19h19_76 (ChainAt.cons partL450k19h19_77 (ChainAt.cons partL450k19h19_78 (ChainAt.cons partL450k19h19_79 (ChainAt.cons partL450k19h19_80 (ChainAt.cons partL450k19h19_81 (ChainAt.cons partL450k19h19_82 (ChainAt.cons partL450k19h19_83 (ChainAt.cons partL450k19h19_84 (chainL450k19h19_85)))))))))) (ChainAt.cons partL450k19h19_86 (ChainAt.cons partL450k19h19_87 (ChainAt.cons partL450k19h19_88 (ChainAt.cons partL450k19h19_89 (ChainAt.cons partL450k19h19_90 (ChainAt.cons partL450k19h19_91 (ChainAt.cons partL450k19h19_92 (ChainAt.cons partL450k19h19_93 (chainL450k19h19_94)))))))))

private theorem partL450k19h19_95 : entry false policyL450k19h19 19 19 216591 208869 5 1831237 187500 250000 = true := by
  decide +kernel

private theorem partL450k19h19_96 : entry false policyL450k19h19 19 19 208869 205392 5 1788025 187500 250000 = true := by
  decide +kernel

private theorem partL450k19h19_97 : entry false policyL450k19h19 19 19 205392 203178 5 1768129 187500 250000 = true := by
  decide +kernel

private theorem partL450k19h19_99 : entry false policyL450k19h19 19 19 203178 197752 5 1755311 187500 218750 = true := by
  decide +kernel

private theorem partL450k19h19_100 : entry false policyL450k19h19 19 19 197752 187852 5 1723376 187500 218750 = true := by
  decide +kernel

private theorem partL450k19h19_101 : entry false policyL450k19h19 19 19 187852 175341 5 1663066 187500 218750 = true := by
  decide +kernel

private theorem partL450k19h19_102 : entry false policyL450k19h19 19 19 175341 158956 5 1582532 187500 218750 = true := by
  decide +kernel

private theorem partL450k19h19_103 : entry false policyL450k19h19 19 19 158956 137071 5 1468082 187500 218750 = true := by
  decide +kernel

private theorem partL450k19h19_104 : entry false policyL450k19h19 19 19 137071 109575 5 1293106 187500 218750 = true := by
  decide +kernel

private theorem partL450k19h19_105 : entry false policyL450k19h19 19 19 109575 76489 5 1007556 187500 218750 = true := by
  decide +kernel

private theorem chainL450k19h19_106 : ChainAt false policyL450k19h19 19 19 76489 187500 218750 :=
  ChainAt.close (by decide +kernel : min 218750 (Maple.exteriorCost 76489) < 187500)

private theorem partL450k19h19_107 : entry false policyL450k19h19 19 19 203178 196859 5 1743368 218750 250000 = true := by
  decide +kernel

private theorem partL450k19h19_108 : entry false policyL450k19h19 19 19 196859 184959 5 1703910 218750 250000 = true := by
  decide +kernel

private theorem partL450k19h19_109 : entry false policyL450k19h19 19 19 184959 169744 5 1626034 218750 250000 = true := by
  decide +kernel

private theorem partL450k19h19_110 : entry false policyL450k19h19 19 19 169744 149272 5 1518284 218750 250000 = true := by
  decide +kernel

private theorem partL450k19h19_111 : entry false policyL450k19h19 19 19 149272 123708 5 1353412 218750 250000 = true := by
  decide +kernel

private theorem partL450k19h19_112 : entry false policyL450k19h19 19 19 123708 92299 5 1091142 218750 250000 = true := by
  decide +kernel

private theorem chainL450k19h19_113 : ChainAt false policyL450k19h19 19 19 92299 218750 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 92299) < 218750)

private theorem chainL450k19h19_98 : ChainAt false policyL450k19h19 19 19 203178 187500 250000 :=
  ChainAt.split (mid:=218750) (ChainAt.cons partL450k19h19_99 (ChainAt.cons partL450k19h19_100 (ChainAt.cons partL450k19h19_101 (ChainAt.cons partL450k19h19_102 (ChainAt.cons partL450k19h19_103 (ChainAt.cons partL450k19h19_104 (ChainAt.cons partL450k19h19_105 (chainL450k19h19_106)))))))) (ChainAt.cons partL450k19h19_107 (ChainAt.cons partL450k19h19_108 (ChainAt.cons partL450k19h19_109 (ChainAt.cons partL450k19h19_110 (ChainAt.cons partL450k19h19_111 (ChainAt.cons partL450k19h19_112 (chainL450k19h19_113)))))))

private theorem chainL450k19h19_71 : ChainAt false policyL450k19h19 19 19 216591 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL450k19h19_72 (ChainAt.cons partL450k19h19_73 (ChainAt.cons partL450k19h19_74 (chainL450k19h19_75)))) (ChainAt.cons partL450k19h19_95 (ChainAt.cons partL450k19h19_96 (ChainAt.cons partL450k19h19_97 (chainL450k19h19_98))))

private theorem chainL450k19h19_3 : ChainAt false policyL450k19h19 19 19 246065 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL450k19h19_4 (ChainAt.cons partL450k19h19_5 (ChainAt.cons partL450k19h19_6 (chainL450k19h19_7)))) (ChainAt.cons partL450k19h19_66 (ChainAt.cons partL450k19h19_67 (ChainAt.cons partL450k19h19_68 (ChainAt.cons partL450k19h19_69 (ChainAt.cons partL450k19h19_70 (chainL450k19h19_71))))))

private theorem partL450k19h19_114 : entry false policyL450k19h19 19 19 254000 234330 5 1999 250000 500000 = true := by
  decide +kernel

private theorem partL450k19h19_115 : entry false policyL450k19h19 19 19 234330 231262 5 1918961 250000 500000 = true := by
  decide +kernel

private theorem partL450k19h19_116 : entry false policyL450k19h19 19 19 231262 223273 5 1901495 250000 500000 = true := by
  decide +kernel

private theorem partL450k19h19_117 : entry false policyL450k19h19 19 19 223273 221362 5 1854953 250000 500000 = true := by
  decide +kernel

private theorem partL450k19h19_119 : entry false policyL450k19h19 19 19 221362 213967 5 1843581 250000 375000 = true := by
  decide +kernel

private theorem partL450k19h19_120 : entry false policyL450k19h19 19 19 213967 211458 5 1798629 250000 375000 = true := by
  decide +kernel

private theorem partL450k19h19_121 : entry false policyL450k19h19 19 19 211458 210216 5 1783019 250000 375000 = true := by
  decide +kernel

private theorem partL450k19h19_123 : entry false policyL450k19h19 19 19 210216 204161 5 1775221 250000 312500 = true := by
  decide +kernel

private theorem partL450k19h19_124 : entry false policyL450k19h19 19 19 204161 200918 5 1736494 250000 312500 = true := by
  decide +kernel

private theorem partL450k19h19_125 : entry false policyL450k19h19 19 19 200918 192869 5 1715244 250000 312500 = true := by
  decide +kernel

private theorem partL450k19h19_126 : entry false policyL450k19h19 19 19 192869 183516 5 1660814 250000 312500 = true := by
  decide +kernel

private theorem partL450k19h19_127 : entry false policyL450k19h19 19 19 183516 171912 5 1594154 250000 312500 = true := by
  decide +kernel

private theorem partL450k19h19_128 : entry false policyL450k19h19 19 19 171912 155143 5 1505296 250000 312500 = true := by
  decide +kernel

private theorem partL450k19h19_129 : entry false policyL450k19h19 19 19 155143 134726 5 1360740 250000 312500 = true := by
  decide +kernel

private theorem partL450k19h19_130 : entry false policyL450k19h19 19 19 134726 109226 5 1141880 250000 312500 = true := by
  decide +kernel

private theorem chainL450k19h19_131 : ChainAt false policyL450k19h19 19 19 109226 250000 312500 :=
  ChainAt.close (by decide +kernel : min 312500 (Maple.exteriorCost 109226) < 250000)

private theorem chainL450k19h19_125 : ChainAt false policyL450k19h19 19 19 200918 250000 312500 :=
  ChainAt.cons partL450k19h19_125 (ChainAt.cons partL450k19h19_126 (ChainAt.cons partL450k19h19_127 (ChainAt.cons partL450k19h19_128 (ChainAt.cons partL450k19h19_129 (ChainAt.cons partL450k19h19_130 (chainL450k19h19_131))))))

private theorem partL450k19h19_132 : entry false policyL450k19h19 19 19 210216 202172 5 1749859 312500 375000 = true := by
  decide +kernel

private theorem partL450k19h19_133 : entry false policyL450k19h19 19 19 202172 191334 5 1690838 312500 375000 = true := by
  decide +kernel

private theorem partL450k19h19_134 : entry false policyL450k19h19 19 19 191334 178876 5 1605690 312500 375000 = true := by
  decide +kernel

private theorem partL450k19h19_135 : entry false policyL450k19h19 19 19 178876 161190 5 1497550 312500 375000 = true := by
  decide +kernel

private theorem partL450k19h19_136 : entry false policyL450k19h19 19 19 161190 139158 5 1315322 312500 375000 = true := by
  decide +kernel

private theorem partL450k19h19_137 : entry false policyL450k19h19 19 19 139158 104573 5 972278 312500 375000 = true := by
  decide +kernel

private theorem chainL450k19h19_138 : ChainAt false policyL450k19h19 19 19 104573 312500 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 104573) < 312500)

private theorem chainL450k19h19_134 : ChainAt false policyL450k19h19 19 19 191334 312500 375000 :=
  ChainAt.cons partL450k19h19_134 (ChainAt.cons partL450k19h19_135 (ChainAt.cons partL450k19h19_136 (ChainAt.cons partL450k19h19_137 (chainL450k19h19_138))))

private theorem chainL450k19h19_122 : ChainAt false policyL450k19h19 19 19 210216 250000 375000 :=
  ChainAt.split (mid:=312500) (ChainAt.cons partL450k19h19_123 (ChainAt.cons partL450k19h19_124 (chainL450k19h19_125))) (ChainAt.cons partL450k19h19_132 (ChainAt.cons partL450k19h19_133 (chainL450k19h19_134)))

private theorem partL450k19h19_139 : entry false policyL450k19h19 19 19 221362 209366 5 1805855 375000 500000 = true := by
  decide +kernel

private theorem partL450k19h19_140 : entry false policyL450k19h19 19 19 209366 198853 5 1710175 375000 500000 = true := by
  decide +kernel

private theorem partL450k19h19_141 : entry false policyL450k19h19 19 19 198853 188170 5 1617642 375000 500000 = true := by
  decide +kernel

private theorem partL450k19h19_142 : entry false policyL450k19h19 19 19 188170 174688 5 1512114 375000 500000 = true := by
  decide +kernel

private theorem partL450k19h19_143 : entry false policyL450k19h19 19 19 174688 153883 5 1352920 375000 500000 = true := by
  decide +kernel

private theorem partL450k19h19_144 : entry false policyL450k19h19 19 19 153883 114798 5 911934 375000 500000 = true := by
  decide +kernel

private theorem chainL450k19h19_145 : ChainAt false policyL450k19h19 19 19 114798 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 114798) < 375000)

private theorem chainL450k19h19_118 : ChainAt false policyL450k19h19 19 19 221362 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL450k19h19_119 (ChainAt.cons partL450k19h19_120 (ChainAt.cons partL450k19h19_121 (chainL450k19h19_122)))) (ChainAt.cons partL450k19h19_139 (ChainAt.cons partL450k19h19_140 (ChainAt.cons partL450k19h19_141 (ChainAt.cons partL450k19h19_142 (ChainAt.cons partL450k19h19_143 (ChainAt.cons partL450k19h19_144 (chainL450k19h19_145)))))))

private theorem chainL450k19h19_1 : ChainAt false policyL450k19h19 19 19 254000 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL450k19h19_2 (chainL450k19h19_3)) (ChainAt.cons partL450k19h19_114 (ChainAt.cons partL450k19h19_115 (ChainAt.cons partL450k19h19_116 (ChainAt.cons partL450k19h19_117 (chainL450k19h19_118)))))

private theorem partL450k19h19_146 : entry false policyL450k19h19 19 19 254000 238682 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL450k19h19_147 : entry false policyL450k19h19 19 19 238682 217176 5 1909939 500000 1000000 = true := by
  decide +kernel

private theorem partL450k19h19_148 : entry false policyL450k19h19 19 19 217176 195318 5 1694071 500000 1000000 = true := by
  decide +kernel

private theorem partL450k19h19_149 : entry false policyL450k19h19 19 19 195318 165745 5 1358678 500000 1000000 = true := by
  decide +kernel

private theorem chainL450k19h19_150 : ChainAt false policyL450k19h19 19 19 165745 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 165745) < 500000)

private theorem chainL450k19h19_0 : ChainAt false policyL450k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (chainL450k19h19_1) (ChainAt.cons partL450k19h19_146 (ChainAt.cons partL450k19h19_147 (ChainAt.cons partL450k19h19_148 (ChainAt.cons partL450k19h19_149 (chainL450k19h19_150)))))

private theorem coverL450k19h19 : Covers false policyL450k19h19 19 19 :=
  chainL450k19h19_0

theorem rangeL450k19h19 : Section 450 474 19 19 :=
  section_of (N:=450) (M:=474) (k:=19) (H:=19) (p:=14372) (u:=108427) (P:=43973) coverL450k19h19 tollL450k19h19 gainL450k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
