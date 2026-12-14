module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 500 to 537, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL500k19h19 : Mid.Policy := ⟨500, 537, 37, 19, 13136, 106029, false⟩

private theorem gainL500k19h19 : WorstPoint.Gram.checkGain true 18 44474 500 38 = true := by
  decide +kernel

private theorem tollL500k19h19 : WorstPoint.crestToll policyL500k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL500k19h19_1 : entry false policyL500k19h19 19 19 254000 250004 5 1999 0 500000 = true := by
  decide +kernel

private theorem partL500k19h19_3 : entry false policyL500k19h19 19 19 250004 235860 5 1999 0 250000 = true := by
  decide +kernel

private theorem partL500k19h19_4 : entry false policyL500k19h19 19 19 235860 231068 5 1947619 0 250000 = true := by
  decide +kernel

private theorem partL500k19h19_5 : entry false policyL500k19h19 19 19 231068 229040 5 1927783 0 250000 = true := by
  decide +kernel

private theorem partL500k19h19_6 : entry false policyL500k19h19 19 19 229040 224281 5 1919327 0 250000 = true := by
  decide +kernel

private theorem partL500k19h19_7 : entry false policyL500k19h19 19 19 224281 222223 5 1899335 0 250000 = true := by
  decide +kernel

private theorem partL500k19h19_9 : entry false policyL500k19h19 19 19 222223 213179 5 1890623 0 125000 = true := by
  decide +kernel

private theorem partL500k19h19_10 : entry false policyL500k19h19 19 19 213179 208422 5 1851855 0 125000 = true := by
  decide +kernel

private theorem partL500k19h19_11 : entry false policyL500k19h19 19 19 208422 205743 5 1831133 0 125000 = true := by
  decide +kernel

private theorem partL500k19h19_13 : entry false policyL500k19h19 19 19 205743 196634 5 1819359 0 62500 = true := by
  decide +kernel

private theorem partL500k19h19_14 : entry false policyL500k19h19 19 19 196634 190959 5 1778739 0 62500 = true := by
  decide +kernel

private theorem partL500k19h19_15 : entry false policyL500k19h19 19 19 190959 184683 5 1752957 0 62500 = true := by
  decide +kernel

private theorem partL500k19h19_16 : entry false policyL500k19h19 19 19 184683 180563 5 1723993 0 62500 = true := by
  decide +kernel

private theorem partL500k19h19_17 : entry false policyL500k19h19 19 19 180563 176956 5 1704711 0 62500 = true := by
  decide +kernel

private theorem partL500k19h19_18 : entry false policyL500k19h19 19 19 176956 174642 5 1687647 0 62500 = true := by
  decide +kernel

private theorem partL500k19h19_19 : entry false policyL500k19h19 19 19 174642 172230 5 1676609 0 62500 = true := by
  decide +kernel

private theorem partL500k19h19_21 : entry false policyL500k19h19 19 19 172230 165729 5 1665027 0 31250 = true := by
  decide +kernel

private theorem partL500k19h19_22 : entry false policyL500k19h19 19 19 165729 159804 5 325659959052 0 31250 = true := by
  decide +kernel

private theorem partL500k19h19_23 : entry false policyL500k19h19 19 19 159804 151726 5 345995950014 0 31250 = true := by
  decide +kernel

private theorem partL500k19h19_24 : entry false policyL500k19h19 19 19 151726 140293 5 374013937094 0 31250 = true := by
  decide +kernel

private theorem partL500k19h19_25 : entry false policyL500k19h19 19 19 140293 124196 5 414259917488 0 31250 = true := by
  decide +kernel

private theorem partL500k19h19_26 : entry false policyL500k19h19 19 19 124196 102606 5 472177886836 0 31250 = true := by
  decide +kernel

private theorem partL500k19h19_27 : entry false policyL500k19h19 19 19 102606 72831 5 552347838634 0 31250 = true := by
  decide +kernel

private theorem partL500k19h19_28 : entry false policyL500k19h19 19 19 72831 36180 5 668181752670 0 31250 = true := by
  decide +kernel

private theorem partL500k19h19_29 : entry false policyL500k19h19 19 19 36180 0 4 878551644392 0 31250 = true := by
  decide +kernel

private theorem chainL500k19h19_27 : ChainAt false policyL500k19h19 19 19 102606 0 31250 :=
  ChainAt.cons partL500k19h19_27 (ChainAt.cons partL500k19h19_28 (ChainAt.endAt partL500k19h19_29))

private theorem partL500k19h19_30 : entry false policyL500k19h19 19 19 172230 164724 5 1651669 31250 62500 = true := by
  decide +kernel

private theorem partL500k19h19_31 : entry false policyL500k19h19 19 19 164724 157514 5 216701829998 31250 62500 = true := by
  decide +kernel

private theorem partL500k19h19_32 : entry false policyL500k19h19 19 19 157514 147769 5 241201816722 31250 62500 = true := by
  decide +kernel

private theorem partL500k19h19_33 : entry false policyL500k19h19 19 19 147769 134783 5 274727797634 31250 62500 = true := by
  decide +kernel

private theorem partL500k19h19_34 : entry false policyL500k19h19 19 19 134783 117209 5 320175769860 31250 62500 = true := by
  decide +kernel

private theorem partL500k19h19_35 : entry false policyL500k19h19 19 19 117209 92657 5 383173727094 31250 62500 = true := by
  decide +kernel

private theorem partL500k19h19_36 : entry false policyL500k19h19 19 19 92657 61466 5 474335653778 31250 62500 = true := by
  decide +kernel

private theorem partL500k19h19_37 : entry false policyL500k19h19 19 19 61466 24964 5 596169522366 31250 62500 = true := by
  decide +kernel

private theorem partL500k19h19_38 : entry false policyL500k19h19 19 19 24964 0 3 459076 31250 62500 = true := by
  decide +kernel

private theorem chainL500k19h19_36 : ChainAt false policyL500k19h19 19 19 92657 31250 62500 :=
  ChainAt.cons partL500k19h19_36 (ChainAt.cons partL500k19h19_37 (ChainAt.endAt partL500k19h19_38))

private theorem chainL500k19h19_20 : ChainAt false policyL500k19h19 19 19 172230 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL500k19h19_21 (ChainAt.cons partL500k19h19_22 (ChainAt.cons partL500k19h19_23 (ChainAt.cons partL500k19h19_24 (ChainAt.cons partL500k19h19_25 (ChainAt.cons partL500k19h19_26 (chainL500k19h19_27))))))) (ChainAt.cons partL500k19h19_30 (ChainAt.cons partL500k19h19_31 (ChainAt.cons partL500k19h19_32 (ChainAt.cons partL500k19h19_33 (ChainAt.cons partL500k19h19_34 (ChainAt.cons partL500k19h19_35 (chainL500k19h19_36)))))))

private theorem chainL500k19h19_13 : ChainAt false policyL500k19h19 19 19 205743 0 62500 :=
  ChainAt.cons partL500k19h19_13 (ChainAt.cons partL500k19h19_14 (ChainAt.cons partL500k19h19_15 (ChainAt.cons partL500k19h19_16 (ChainAt.cons partL500k19h19_17 (ChainAt.cons partL500k19h19_18 (ChainAt.cons partL500k19h19_19 (chainL500k19h19_20)))))))

private theorem partL500k19h19_39 : entry false policyL500k19h19 19 19 205743 194315 5 1805565 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_40 : entry false policyL500k19h19 19 19 194315 184661 5 1750083 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_41 : entry false policyL500k19h19 19 19 184661 177707 5 1701689 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_42 : entry false policyL500k19h19 19 19 177707 172624 5 1665885 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_43 : entry false policyL500k19h19 19 19 172624 168041 5 1639177 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_44 : entry false policyL500k19h19 19 19 168041 164670 5 1614685 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_45 : entry false policyL500k19h19 19 19 164670 162214 5 1596407 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_46 : entry false policyL500k19h19 19 19 162214 159619 5 113965696910 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_47 : entry false policyL500k19h19 19 19 159619 156801 5 122681691266 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_48 : entry false policyL500k19h19 19 19 156801 152808 5 132183685012 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_49 : entry false policyL500k19h19 19 19 152808 147447 5 145713675910 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_50 : entry false policyL500k19h19 19 19 147447 140202 5 164001663226 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_51 : entry false policyL500k19h19 19 19 140202 131134 5 188945645164 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_52 : entry false policyL500k19h19 19 19 131134 116847 5 220553620896 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_53 : entry false policyL500k19h19 19 19 116847 98224 5 271257578192 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_54 : entry false policyL500k19h19 19 19 98224 75270 5 339139511832 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_55 : entry false policyL500k19h19 19 19 75270 49371 5 978496 62500 125000 = true := by
  decide +kernel

private theorem partL500k19h19_56 : entry false policyL500k19h19 19 19 49371 13704 5 682776 62500 125000 = true := by
  decide +kernel

private theorem chainL500k19h19_57 : ChainAt false policyL500k19h19 19 19 13704 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 13704) < 62500)

private theorem chainL500k19h19_53 : ChainAt false policyL500k19h19 19 19 116847 62500 125000 :=
  ChainAt.cons partL500k19h19_53 (ChainAt.cons partL500k19h19_54 (ChainAt.cons partL500k19h19_55 (ChainAt.cons partL500k19h19_56 (chainL500k19h19_57))))

private theorem chainL500k19h19_39 : ChainAt false policyL500k19h19 19 19 205743 62500 125000 :=
  ChainAt.cons partL500k19h19_39 (ChainAt.cons partL500k19h19_40 (ChainAt.cons partL500k19h19_41 (ChainAt.cons partL500k19h19_42 (ChainAt.cons partL500k19h19_43 (ChainAt.cons partL500k19h19_44 (ChainAt.cons partL500k19h19_45 (ChainAt.cons partL500k19h19_46 (ChainAt.cons partL500k19h19_47 (ChainAt.cons partL500k19h19_48 (ChainAt.cons partL500k19h19_49 (ChainAt.cons partL500k19h19_50 (ChainAt.cons partL500k19h19_51 (ChainAt.cons partL500k19h19_52 (chainL500k19h19_53))))))))))))))

private theorem chainL500k19h19_12 : ChainAt false policyL500k19h19 19 19 205743 0 125000 :=
  ChainAt.split (mid:=62500) (chainL500k19h19_13) (chainL500k19h19_39)

private theorem partL500k19h19_58 : entry false policyL500k19h19 19 19 222223 209327 5 1873047 125000 250000 = true := by
  decide +kernel

private theorem partL500k19h19_59 : entry false policyL500k19h19 19 19 209327 203100 5 1807977 125000 250000 = true := by
  decide +kernel

private theorem partL500k19h19_60 : entry false policyL500k19h19 19 19 203100 199874 5 1775561 125000 250000 = true := by
  decide +kernel

private theorem partL500k19h19_61 : entry false policyL500k19h19 19 19 199874 193542 5 1758493 125000 250000 = true := by
  decide +kernel

private theorem partL500k19h19_62 : entry false policyL500k19h19 19 19 193542 190331 5 1724415 125000 250000 = true := by
  decide +kernel

private theorem partL500k19h19_63 : entry false policyL500k19h19 19 19 190331 187947 5 1706827 125000 250000 = true := by
  decide +kernel

private theorem partL500k19h19_65 : entry false policyL500k19h19 19 19 187947 178324 5 1693631 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_66 : entry false policyL500k19h19 19 19 178324 170726 5 1639085 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_67 : entry false policyL500k19h19 19 19 170726 165663 5 1594449 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_68 : entry false policyL500k19h19 19 19 165663 161910 5 1563859 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_69 : entry false policyL500k19h19 19 19 161910 159014 5 1540715 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_70 : entry false policyL500k19h19 19 19 159014 157013 5 1522568 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_71 : entry false policyL500k19h19 19 19 157013 153747 5 1509874 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_72 : entry false policyL500k19h19 19 19 153747 148911 5 1488878 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_73 : entry false policyL500k19h19 19 19 148911 140766 5 1457114 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_74 : entry false policyL500k19h19 19 19 140766 129974 5 1401630 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_75 : entry false policyL500k19h19 19 19 129974 116037 5 3299326982 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_76 : entry false policyL500k19h19 19 19 116037 98716 5 51651265344 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_77 : entry false policyL500k19h19 19 19 98716 78368 5 113213169434 125000 187500 = true := by
  decide +kernel

private theorem partL500k19h19_78 : entry false policyL500k19h19 19 19 78368 51074 5 817484 125000 187500 = true := by
  decide +kernel

private theorem chainL500k19h19_79 : ChainAt false policyL500k19h19 19 19 51074 125000 187500 :=
  ChainAt.close (by decide +kernel : min 187500 (Maple.exteriorCost 51074) < 125000)

private theorem chainL500k19h19_76 : ChainAt false policyL500k19h19 19 19 116037 125000 187500 :=
  ChainAt.cons partL500k19h19_76 (ChainAt.cons partL500k19h19_77 (ChainAt.cons partL500k19h19_78 (chainL500k19h19_79)))

private theorem partL500k19h19_80 : entry false policyL500k19h19 19 19 187947 176225 5 1663659 187500 250000 = true := by
  decide +kernel

private theorem partL500k19h19_81 : entry false policyL500k19h19 19 19 176225 167787 5 1588399 187500 250000 = true := by
  decide +kernel

private theorem partL500k19h19_82 : entry false policyL500k19h19 19 19 167787 161491 5 1531183 187500 250000 = true := by
  decide +kernel

private theorem partL500k19h19_83 : entry false policyL500k19h19 19 19 161491 153773 5 1486565 187500 250000 = true := by
  decide +kernel

private theorem partL500k19h19_84 : entry false policyL500k19h19 19 19 153773 146481 5 1429284 187500 250000 = true := by
  decide +kernel

private theorem partL500k19h19_85 : entry false policyL500k19h19 19 19 146481 136989 5 1372130 187500 250000 = true := by
  decide +kernel

private theorem partL500k19h19_86 : entry false policyL500k19h19 19 19 136989 124768 5 1292388 187500 250000 = true := by
  decide +kernel

private theorem partL500k19h19_87 : entry false policyL500k19h19 19 19 124768 109841 5 1178070 187500 250000 = true := by
  decide +kernel

private theorem partL500k19h19_88 : entry false policyL500k19h19 19 19 109841 90795 5 1010938 187500 250000 = true := by
  decide +kernel

private theorem partL500k19h19_89 : entry false policyL500k19h19 19 19 90795 58961 5 685526 187500 250000 = true := by
  decide +kernel

private theorem chainL500k19h19_90 : ChainAt false policyL500k19h19 19 19 58961 187500 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 58961) < 187500)

private theorem chainL500k19h19_64 : ChainAt false policyL500k19h19 19 19 187947 125000 250000 :=
  ChainAt.split (mid:=187500) (ChainAt.cons partL500k19h19_65 (ChainAt.cons partL500k19h19_66 (ChainAt.cons partL500k19h19_67 (ChainAt.cons partL500k19h19_68 (ChainAt.cons partL500k19h19_69 (ChainAt.cons partL500k19h19_70 (ChainAt.cons partL500k19h19_71 (ChainAt.cons partL500k19h19_72 (ChainAt.cons partL500k19h19_73 (ChainAt.cons partL500k19h19_74 (ChainAt.cons partL500k19h19_75 (chainL500k19h19_76)))))))))))) (ChainAt.cons partL500k19h19_80 (ChainAt.cons partL500k19h19_81 (ChainAt.cons partL500k19h19_82 (ChainAt.cons partL500k19h19_83 (ChainAt.cons partL500k19h19_84 (ChainAt.cons partL500k19h19_85 (ChainAt.cons partL500k19h19_86 (ChainAt.cons partL500k19h19_87 (ChainAt.cons partL500k19h19_88 (ChainAt.cons partL500k19h19_89 (chainL500k19h19_90)))))))))))

private theorem chainL500k19h19_62 : ChainAt false policyL500k19h19 19 19 193542 125000 250000 :=
  ChainAt.cons partL500k19h19_62 (ChainAt.cons partL500k19h19_63 (chainL500k19h19_64))

private theorem chainL500k19h19_8 : ChainAt false policyL500k19h19 19 19 222223 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL500k19h19_9 (ChainAt.cons partL500k19h19_10 (ChainAt.cons partL500k19h19_11 (chainL500k19h19_12)))) (ChainAt.cons partL500k19h19_58 (ChainAt.cons partL500k19h19_59 (ChainAt.cons partL500k19h19_60 (ChainAt.cons partL500k19h19_61 (chainL500k19h19_62)))))

private theorem partL500k19h19_91 : entry false policyL500k19h19 19 19 250004 224527 5 1999 250000 500000 = true := by
  decide +kernel

private theorem partL500k19h19_92 : entry false policyL500k19h19 19 19 224527 213016 5 1862365 250000 500000 = true := by
  decide +kernel

private theorem partL500k19h19_93 : entry false policyL500k19h19 19 19 213016 209720 5 1792735 250000 500000 = true := by
  decide +kernel

private theorem partL500k19h19_94 : entry false policyL500k19h19 19 19 209720 208244 5 1772093 250000 500000 = true := by
  decide +kernel

private theorem partL500k19h19_96 : entry false policyL500k19h19 19 19 208244 200184 5 1762739 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_97 : entry false policyL500k19h19 19 19 200184 189645 5 1710383 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_98 : entry false policyL500k19h19 19 19 189645 183593 5 1638281 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_99 : entry false policyL500k19h19 19 19 183593 177656 5 1594721 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_100 : entry false policyL500k19h19 19 19 177656 169947 5 1550227 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_101 : entry false policyL500k19h19 19 19 169947 161652 5 1489457 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_102 : entry false policyL500k19h19 19 19 161652 155038 5 1419569 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_103 : entry false policyL500k19h19 19 19 155038 149469 5 1359759 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_104 : entry false policyL500k19h19 19 19 149469 144743 5 1305941 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_105 : entry false policyL500k19h19 19 19 144743 138627 5 1257256 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_106 : entry false policyL500k19h19 19 19 138627 128429 5 1189130 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_107 : entry false policyL500k19h19 19 19 128429 111362 5 1057146 250000 375000 = true := by
  decide +kernel

private theorem partL500k19h19_108 : entry false policyL500k19h19 19 19 111362 79224 5 683304 250000 375000 = true := by
  decide +kernel

private theorem chainL500k19h19_109 : ChainAt false policyL500k19h19 19 19 79224 250000 375000 :=
  ChainAt.close (by decide +kernel : min 375000 (Maple.exteriorCost 79224) < 250000)

private theorem chainL500k19h19_101 : ChainAt false policyL500k19h19 19 19 169947 250000 375000 :=
  ChainAt.cons partL500k19h19_101 (ChainAt.cons partL500k19h19_102 (ChainAt.cons partL500k19h19_103 (ChainAt.cons partL500k19h19_104 (ChainAt.cons partL500k19h19_105 (ChainAt.cons partL500k19h19_106 (ChainAt.cons partL500k19h19_107 (ChainAt.cons partL500k19h19_108 (chainL500k19h19_109))))))))

private theorem partL500k19h19_110 : entry false policyL500k19h19 19 19 208244 189085 5 1700731 375000 500000 = true := by
  decide +kernel

private theorem partL500k19h19_111 : entry false policyL500k19h19 19 19 189085 171162 5 1521723 375000 500000 = true := by
  decide +kernel

private theorem partL500k19h19_112 : entry false policyL500k19h19 19 19 171162 151388 5 1303721 375000 500000 = true := by
  decide +kernel

private theorem chainL500k19h19_113 : ChainAt false policyL500k19h19 19 19 151388 375000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 151388) < 375000)

private theorem chainL500k19h19_95 : ChainAt false policyL500k19h19 19 19 208244 250000 500000 :=
  ChainAt.split (mid:=375000) (ChainAt.cons partL500k19h19_96 (ChainAt.cons partL500k19h19_97 (ChainAt.cons partL500k19h19_98 (ChainAt.cons partL500k19h19_99 (ChainAt.cons partL500k19h19_100 (chainL500k19h19_101)))))) (ChainAt.cons partL500k19h19_110 (ChainAt.cons partL500k19h19_111 (ChainAt.cons partL500k19h19_112 (chainL500k19h19_113))))

private theorem chainL500k19h19_2 : ChainAt false policyL500k19h19 19 19 250004 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL500k19h19_3 (ChainAt.cons partL500k19h19_4 (ChainAt.cons partL500k19h19_5 (ChainAt.cons partL500k19h19_6 (ChainAt.cons partL500k19h19_7 (chainL500k19h19_8)))))) (ChainAt.cons partL500k19h19_91 (ChainAt.cons partL500k19h19_92 (ChainAt.cons partL500k19h19_93 (ChainAt.cons partL500k19h19_94 (chainL500k19h19_95)))))

private theorem partL500k19h19_114 : entry false policyL500k19h19 19 19 254000 229667 5 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL500k19h19_115 : entry false policyL500k19h19 19 19 229667 202499 5 1826387 500000 1000000 = true := by
  decide +kernel

private theorem partL500k19h19_116 : entry false policyL500k19h19 19 19 202499 169627 5 1494883 500000 1000000 = true := by
  decide +kernel

private theorem chainL500k19h19_117 : ChainAt false policyL500k19h19 19 19 169627 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 169627) < 500000)

private theorem chainL500k19h19_0 : ChainAt false policyL500k19h19 19 19 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL500k19h19_1 (chainL500k19h19_2)) (ChainAt.cons partL500k19h19_114 (ChainAt.cons partL500k19h19_115 (ChainAt.cons partL500k19h19_116 (chainL500k19h19_117))))

private theorem coverL500k19h19 : Covers false policyL500k19h19 19 19 :=
  chainL500k19h19_0

theorem rangeL500k19h19 : Section 500 537 19 19 :=
  section_of (N:=500) (M:=537) (k:=19) (H:=19) (p:=13136) (u:=106029) (P:=44474) coverL500k19h19 tollL500k19h19 gainL500k19h19
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
