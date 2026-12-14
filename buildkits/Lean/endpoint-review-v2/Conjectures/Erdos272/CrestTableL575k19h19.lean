module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 575 to 589, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL575k19h19 : Mid.Policy := ⟨575, 589, 8, 5, 11085, 104377, false⟩

private theorem gainL575k19h19 : WorstPoint.Gram.checkGain true 18 44747 575 15 = true := by
  decide +kernel

private theorem tollL575k19h19 : WorstPoint.crestToll policyL575k19h19 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL575k19h19_0 : entry false policyL575k19h19 19 19 254000 175158 5 999 0 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_1 : entry false policyL575k19h19 19 19 175158 165410 5 1677587 0 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_2 : entry false policyL575k19h19 19 19 165410 160345 5 1630337 0 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_3 : entry false policyL575k19h19 19 19 160345 157876 5 1605237 0 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_4 : entry false policyL575k19h19 19 19 157876 156403 5 1592857 0 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_5 : entry false policyL575k19h19 19 19 156403 155544 5 1585425 0 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_6 : entry false policyL575k19h19 19 19 155544 155072 5 1581075 0 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_7 : entry false policyL575k19h19 19 19 155072 154845 5 1578679 0 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_9 : entry false policyL575k19h19 19 19 154845 144481 5 1577525 0 191528 = true := by
  decide +kernel

private theorem partL575k19h19_10 : entry false policyL575k19h19 19 19 144481 140345 5 1523939 0 191528 = true := by
  decide +kernel

private theorem partL575k19h19_11 : entry false policyL575k19h19 19 19 140345 138864 5 1502017 0 191528 = true := by
  decide +kernel

private theorem partL575k19h19_12 : entry false policyL575k19h19 19 19 138864 138174 5 1494091 0 191528 = true := by
  decide +kernel

private theorem partL575k19h19_13 : entry false policyL575k19h19 19 19 138174 137886 5 1490383 0 191528 = true := by
  decide +kernel

private theorem partL575k19h19_14 : entry false policyL575k19h19 19 19 137886 137660 5 1488833 0 191528 = true := by
  decide +kernel

private theorem partL575k19h19_16 : entry false policyL575k19h19 19 19 137660 130746 5 1487615 0 95764 = true := by
  decide +kernel

private theorem partL575k19h19_17 : entry false policyL575k19h19 19 19 130746 127936 5 1449865 0 95764 = true := by
  decide +kernel

private theorem partL575k19h19_18 : entry false policyL575k19h19 19 19 127936 126519 5 1434237 0 95764 = true := by
  decide +kernel

private theorem partL575k19h19_19 : entry false policyL575k19h19 19 19 126519 125963 5 1426293 0 95764 = true := by
  decide +kernel

private theorem partL575k19h19_21 : entry false policyL575k19h19 19 19 125963 120617 5 1423163 0 47882 = true := by
  decide +kernel

private theorem partL575k19h19_22 : entry false policyL575k19h19 19 19 120617 113585 5 523201915910 0 47882 = true := by
  decide +kernel

private theorem partL575k19h19_23 : entry false policyL575k19h19 19 19 113585 104279 5 549609901214 0 47882 = true := by
  decide +kernel

private theorem partL575k19h19_24 : entry false policyL575k19h19 19 19 104279 92487 4 628119923320 0 47882 = true := by
  decide +kernel

private theorem partL575k19h19_25 : entry false policyL575k19h19 19 19 92487 77785 4 674933894910 0 47882 = true := by
  decide +kernel

private theorem partL575k19h19_26 : entry false policyL575k19h19 19 19 77785 59572 4 734887853996 0 47882 = true := by
  decide +kernel

private theorem partL575k19h19_27 : entry false policyL575k19h19 19 19 59572 37058 4 811845791650 0 47882 = true := by
  decide +kernel

private theorem partL575k19h19_28 : entry false policyL575k19h19 19 19 37058 5782 4 773530 0 47882 = true := by
  decide +kernel

private theorem partL575k19h19_29 : entry false policyL575k19h19 19 19 5782 0 2 307668 0 47882 = true := by
  decide +kernel

private theorem chainL575k19h19_27 : ChainAt false policyL575k19h19 19 19 59572 0 47882 :=
  ChainAt.cons partL575k19h19_27 (ChainAt.cons partL575k19h19_28 (ChainAt.endAt partL575k19h19_29))

private theorem partL575k19h19_30 : entry false policyL575k19h19 19 19 125963 120094 5 1380495 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_31 : entry false policyL575k19h19 19 19 120094 116265 5 349511692818 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_32 : entry false policyL575k19h19 19 19 116265 111533 5 363547681982 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_33 : entry false policyL575k19h19 19 19 111533 105884 5 381017667996 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_34 : entry false policyL575k19h19 19 19 105884 98955 5 402063650362 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_35 : entry false policyL575k19h19 19 19 98955 90613 4 470601669600 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_36 : entry false policyL575k19h19 19 19 90613 80568 4 503121639662 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_37 : entry false policyL575k19h19 19 19 80568 68596 4 542983598920 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_38 : entry false policyL575k19h19 19 19 68596 54120 5 546541496492 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_39 : entry false policyL575k19h19 19 19 54120 34618 5 800726 47882 95764 = true := by
  decide +kernel

private theorem partL575k19h19_40 : entry false policyL575k19h19 19 19 34618 1951 5 523542 47882 95764 = true := by
  decide +kernel

private theorem chainL575k19h19_41 : ChainAt false policyL575k19h19 19 19 1951 47882 95764 :=
  ChainAt.close (by decide +kernel : min 95764 (Maple.exteriorCost 1951) < 47882)

private theorem chainL575k19h19_36 : ChainAt false policyL575k19h19 19 19 90613 47882 95764 :=
  ChainAt.cons partL575k19h19_36 (ChainAt.cons partL575k19h19_37 (ChainAt.cons partL575k19h19_38 (ChainAt.cons partL575k19h19_39 (ChainAt.cons partL575k19h19_40 (chainL575k19h19_41)))))

private theorem chainL575k19h19_20 : ChainAt false policyL575k19h19 19 19 125963 0 95764 :=
  ChainAt.split (mid:=47882) (ChainAt.cons partL575k19h19_21 (ChainAt.cons partL575k19h19_22 (ChainAt.cons partL575k19h19_23 (ChainAt.cons partL575k19h19_24 (ChainAt.cons partL575k19h19_25 (ChainAt.cons partL575k19h19_26 (chainL575k19h19_27))))))) (ChainAt.cons partL575k19h19_30 (ChainAt.cons partL575k19h19_31 (ChainAt.cons partL575k19h19_32 (ChainAt.cons partL575k19h19_33 (ChainAt.cons partL575k19h19_34 (ChainAt.cons partL575k19h19_35 (chainL575k19h19_36)))))))

private theorem partL575k19h19_42 : entry false policyL575k19h19 19 19 137660 130666 5 1408767 95764 191528 = true := by
  decide +kernel

private theorem partL575k19h19_43 : entry false policyL575k19h19 19 19 130666 127061 5 1361757 95764 191528 = true := by
  decide +kernel

private theorem partL575k19h19_44 : entry false policyL575k19h19 19 19 127061 124875 5 1336769 95764 191528 = true := by
  decide +kernel

private theorem partL575k19h19_45 : entry false policyL575k19h19 19 19 124875 123750 5 1321349 95764 191528 = true := by
  decide +kernel

private theorem partL575k19h19_46 : entry false policyL575k19h19 19 19 123750 123207 5 1313329 95764 191528 = true := by
  decide +kernel

private theorem partL575k19h19_47 : entry false policyL575k19h19 19 19 123207 122925 5 1309439 95764 191528 = true := by
  decide +kernel

private theorem partL575k19h19_49 : entry false policyL575k19h19 19 19 122925 119816 5 1307411 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_50 : entry false policyL575k19h19 19 19 119816 118112 5 1284823 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_51 : entry false policyL575k19h19 19 19 118112 117030 5 1272241 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_52 : entry false policyL575k19h19 19 19 117030 116335 5 1264175 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_53 : entry false policyL575k19h19 19 19 116335 115621 5 190673449634 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_54 : entry false policyL575k19h19 19 19 115621 114789 5 193247446826 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_55 : entry false policyL575k19h19 19 19 114789 113741 5 196251443522 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_56 : entry false policyL575k19h19 19 19 113741 112515 5 200039439312 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_57 : entry false policyL575k19h19 19 19 112515 111054 5 204479434316 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_58 : entry false policyL575k19h19 19 19 111054 109281 5 209781428262 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_59 : entry false policyL575k19h19 19 19 109281 107211 5 216233420760 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_60 : entry false policyL575k19h19 19 19 107211 104694 5 223791411778 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_61 : entry false policyL575k19h19 19 19 104694 101614 5 233015400512 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_62 : entry false policyL575k19h19 19 19 101614 97932 5 244357386176 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_63 : entry false policyL575k19h19 19 19 97932 93404 5 257993368172 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_64 : entry false policyL575k19h19 19 19 93404 87992 5 274881344582 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_65 : entry false policyL575k19h19 19 19 87992 81343 5 295245313960 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_66 : entry false policyL575k19h19 19 19 81343 73272 5 320533271916 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_67 : entry false policyL575k19h19 19 19 73272 62472 5 860564 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_68 : entry false policyL575k19h19 19 19 62472 45595 5 714772 95764 143646 = true := by
  decide +kernel

private theorem partL575k19h19_69 : entry false policyL575k19h19 19 19 45595 9084 5 462110666688 95764 143646 = true := by
  decide +kernel

private theorem chainL575k19h19_70 : ChainAt false policyL575k19h19 19 19 9084 95764 143646 :=
  ChainAt.close (by decide +kernel : min 143646 (Maple.exteriorCost 9084) < 95764)

private theorem chainL575k19h19_67 : ChainAt false policyL575k19h19 19 19 73272 95764 143646 :=
  ChainAt.cons partL575k19h19_67 (ChainAt.cons partL575k19h19_68 (ChainAt.cons partL575k19h19_69 (chainL575k19h19_70)))

private theorem chainL575k19h19_53 : ChainAt false policyL575k19h19 19 19 116335 95764 143646 :=
  ChainAt.cons partL575k19h19_53 (ChainAt.cons partL575k19h19_54 (ChainAt.cons partL575k19h19_55 (ChainAt.cons partL575k19h19_56 (ChainAt.cons partL575k19h19_57 (ChainAt.cons partL575k19h19_58 (ChainAt.cons partL575k19h19_59 (ChainAt.cons partL575k19h19_60 (ChainAt.cons partL575k19h19_61 (ChainAt.cons partL575k19h19_62 (ChainAt.cons partL575k19h19_63 (ChainAt.cons partL575k19h19_64 (ChainAt.cons partL575k19h19_65 (ChainAt.cons partL575k19h19_66 (chainL575k19h19_67))))))))))))))

private theorem partL575k19h19_71 : entry false policyL575k19h19 19 19 122925 120403 5 1239577 143646 191528 = true := by
  decide +kernel

private theorem partL575k19h19_72 : entry false policyL575k19h19 19 19 120403 118867 5 1218067 143646 191528 = true := by
  decide +kernel

private theorem partL575k19h19_73 : entry false policyL575k19h19 19 19 118867 117978 5 1204719 143646 191528 = true := by
  decide +kernel

private theorem partL575k19h19_74 : entry false policyL575k19h19 19 19 117978 117219 5 1196903 143646 191528 = true := by
  decide +kernel

private theorem partL575k19h19_75 : entry false policyL575k19h19 19 19 117219 116732 5 1190177 143646 191528 = true := by
  decide +kernel

private theorem partL575k19h19_76 : entry false policyL575k19h19 19 19 116732 116430 5 1185835 143646 191528 = true := by
  decide +kernel

private theorem partL575k19h19_78 : entry false policyL575k19h19 19 19 116430 114587 5 1183131 143646 167587 = true := by
  decide +kernel

private theorem partL575k19h19_79 : entry false policyL575k19h19 19 19 114587 112580 5 27391193842 143646 167587 = true := by
  decide +kernel

private theorem partL575k19h19_80 : entry false policyL575k19h19 19 19 112580 110112 5 34519182438 143646 167587 = true := by
  decide +kernel

private theorem partL575k19h19_81 : entry false policyL575k19h19 19 19 110112 107034 5 43315167880 143646 167587 = true := by
  decide +kernel

private theorem partL575k19h19_82 : entry false policyL575k19h19 19 19 107034 103202 5 54333148822 143646 167587 = true := by
  decide +kernel

private theorem partL575k19h19_83 : entry false policyL575k19h19 19 19 103202 98329 5 68127123520 143646 167587 = true := by
  decide +kernel

private theorem partL575k19h19_84 : entry false policyL575k19h19 19 19 98329 92187 5 85793088376 143646 167587 = true := by
  decide +kernel

private theorem partL575k19h19_85 : entry false policyL575k19h19 19 19 92187 84211 5 108265038098 143646 167587 = true := by
  decide +kernel

private theorem partL575k19h19_86 : entry false policyL575k19h19 19 19 84211 73440 5 137798958454 143646 167587 = true := by
  decide +kernel

private theorem partL575k19h19_87 : entry false policyL575k19h19 19 19 73440 55880 5 178336798394 143646 167587 = true := by
  decide +kernel

private theorem chainL575k19h19_88 : ChainAt false policyL575k19h19 19 19 55880 143646 167587 :=
  ChainAt.close (by decide +kernel : min 167587 (Maple.exteriorCost 55880) < 143646)

private theorem partL575k19h19_89 : entry false policyL575k19h19 19 19 116430 114341 5 1135257 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_90 : entry false policyL575k19h19 19 19 114341 112891 5 1113993 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_91 : entry false policyL575k19h19 19 19 112891 111455 5 1098884 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_92 : entry false policyL575k19h19 19 19 111455 109641 5 1083618 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_93 : entry false policyL575k19h19 19 19 109641 107352 5 1063876 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_94 : entry false policyL575k19h19 19 19 107352 104436 5 1038168 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_95 : entry false policyL575k19h19 19 19 104436 100551 5 1003984 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_96 : entry false policyL575k19h19 19 19 100551 95544 5 955500 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_97 : entry false policyL575k19h19 19 19 95544 88714 5 11670898396 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_98 : entry false policyL575k19h19 19 19 88714 78971 5 36556812356 167587 191528 = true := by
  decide +kernel

private theorem partL575k19h19_99 : entry false policyL575k19h19 19 19 78971 58698 5 72554598806 167587 191528 = true := by
  decide +kernel

private theorem chainL575k19h19_100 : ChainAt false policyL575k19h19 19 19 58698 167587 191528 :=
  ChainAt.close (by decide +kernel : min 191528 (Maple.exteriorCost 58698) < 167587)

private theorem chainL575k19h19_77 : ChainAt false policyL575k19h19 19 19 116430 143646 191528 :=
  ChainAt.split (mid:=167587) (ChainAt.cons partL575k19h19_78 (ChainAt.cons partL575k19h19_79 (ChainAt.cons partL575k19h19_80 (ChainAt.cons partL575k19h19_81 (ChainAt.cons partL575k19h19_82 (ChainAt.cons partL575k19h19_83 (ChainAt.cons partL575k19h19_84 (ChainAt.cons partL575k19h19_85 (ChainAt.cons partL575k19h19_86 (ChainAt.cons partL575k19h19_87 (chainL575k19h19_88))))))))))) (ChainAt.cons partL575k19h19_89 (ChainAt.cons partL575k19h19_90 (ChainAt.cons partL575k19h19_91 (ChainAt.cons partL575k19h19_92 (ChainAt.cons partL575k19h19_93 (ChainAt.cons partL575k19h19_94 (ChainAt.cons partL575k19h19_95 (ChainAt.cons partL575k19h19_96 (ChainAt.cons partL575k19h19_97 (ChainAt.cons partL575k19h19_98 (ChainAt.cons partL575k19h19_99 (chainL575k19h19_100))))))))))))

private theorem chainL575k19h19_75 : ChainAt false policyL575k19h19 19 19 117219 143646 191528 :=
  ChainAt.cons partL575k19h19_75 (ChainAt.cons partL575k19h19_76 (chainL575k19h19_77))

private theorem chainL575k19h19_48 : ChainAt false policyL575k19h19 19 19 122925 95764 191528 :=
  ChainAt.split (mid:=143646) (ChainAt.cons partL575k19h19_49 (ChainAt.cons partL575k19h19_50 (ChainAt.cons partL575k19h19_51 (ChainAt.cons partL575k19h19_52 (chainL575k19h19_53))))) (ChainAt.cons partL575k19h19_71 (ChainAt.cons partL575k19h19_72 (ChainAt.cons partL575k19h19_73 (ChainAt.cons partL575k19h19_74 (chainL575k19h19_75)))))

private theorem chainL575k19h19_15 : ChainAt false policyL575k19h19 19 19 137660 0 191528 :=
  ChainAt.split (mid:=95764) (ChainAt.cons partL575k19h19_16 (ChainAt.cons partL575k19h19_17 (ChainAt.cons partL575k19h19_18 (ChainAt.cons partL575k19h19_19 (chainL575k19h19_20))))) (ChainAt.cons partL575k19h19_42 (ChainAt.cons partL575k19h19_43 (ChainAt.cons partL575k19h19_44 (ChainAt.cons partL575k19h19_45 (ChainAt.cons partL575k19h19_46 (ChainAt.cons partL575k19h19_47 (chainL575k19h19_48)))))))

private theorem chainL575k19h19_13 : ChainAt false policyL575k19h19 19 19 138174 0 191528 :=
  ChainAt.cons partL575k19h19_13 (ChainAt.cons partL575k19h19_14 (chainL575k19h19_15))

private theorem partL575k19h19_101 : entry false policyL575k19h19 19 19 154845 147094 5 1431569 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_102 : entry false policyL575k19h19 19 19 147094 141324 5 1370443 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_103 : entry false policyL575k19h19 19 19 141324 136985 5 1322353 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_104 : entry false policyL575k19h19 19 19 136985 133586 5 1284493 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_105 : entry false policyL575k19h19 19 19 133586 131051 5 1253681 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_106 : entry false policyL575k19h19 19 19 131051 129101 5 1229969 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_107 : entry false policyL575k19h19 19 19 129101 127222 5 1211265 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_108 : entry false policyL575k19h19 19 19 127222 125810 5 1192831 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_109 : entry false policyL575k19h19 19 19 125810 124678 5 1178697 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_110 : entry false policyL575k19h19 19 19 124678 123814 5 1167181 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_111 : entry false policyL575k19h19 19 19 123814 123161 5 1158275 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_112 : entry false policyL575k19h19 19 19 123161 122608 5 1151475 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_113 : entry false policyL575k19h19 19 19 122608 121991 5 1145671 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_114 : entry false policyL575k19h19 19 19 121991 121410 5 1139139 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_115 : entry false policyL575k19h19 19 19 121410 120937 5 1132937 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_116 : entry false policyL575k19h19 19 19 120937 120565 5 1127851 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_117 : entry false policyL575k19h19 19 19 120565 120286 5 1123825 191528 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_119 : entry false policyL575k19h19 19 19 120286 117761 5 1120791 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_120 : entry false policyL575k19h19 19 19 117761 115833 5 1092743 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_121 : entry false policyL575k19h19 19 19 115833 114431 5 1070553 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_122 : entry false policyL575k19h19 19 19 114431 113232 5 1053953 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_123 : entry false policyL575k19h19 19 19 113232 112347 5 1039423 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_124 : entry false policyL575k19h19 19 19 112347 111666 5 1028487 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_125 : entry false policyL575k19h19 19 19 111666 111137 5 1019943 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_126 : entry false policyL575k19h19 19 19 111137 110762 5 1013225 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_127 : entry false policyL575k19h19 19 19 110762 110462 5 1008419 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_128 : entry false policyL575k19h19 19 19 110462 110221 5 1004549 191528 235606 = true := by
  decide +kernel

private theorem partL575k19h19_130 : entry false policyL575k19h19 19 19 110221 108026 5 1001420 191528 213567 = true := by
  decide +kernel

private theorem partL575k19h19_131 : entry false policyL575k19h19 19 19 108026 105115 5 972164 191528 213567 = true := by
  decide +kernel

private theorem partL575k19h19_132 : entry false policyL575k19h19 19 19 105115 100963 5 930946 191528 213567 = true := by
  decide +kernel

private theorem partL575k19h19_133 : entry false policyL575k19h19 19 19 100963 95164 5 866062 191528 213567 = true := by
  decide +kernel

private theorem partL575k19h19_134 : entry false policyL575k19h19 19 19 95164 86243 5 756880 191528 213567 = true := by
  decide +kernel

private theorem chainL575k19h19_135 : ChainAt false policyL575k19h19 19 19 86243 191528 213567 :=
  ChainAt.close (by decide +kernel : min 213567 (Maple.exteriorCost 86243) < 191528)

private theorem chainL575k19h19_133 : ChainAt false policyL575k19h19 19 19 100963 191528 213567 :=
  ChainAt.cons partL575k19h19_133 (ChainAt.cons partL575k19h19_134 (chainL575k19h19_135))

private theorem partL575k19h19_136 : entry false policyL575k19h19 19 19 110221 106385 5 917927 213567 235606 = true := by
  decide +kernel

private theorem partL575k19h19_137 : entry false policyL575k19h19 19 19 106385 101513 5 850248 213567 235606 = true := by
  decide +kernel

private theorem partL575k19h19_138 : entry false policyL575k19h19 19 19 101513 92596 5 743878 213567 235606 = true := by
  decide +kernel

private theorem chainL575k19h19_139 : ChainAt false policyL575k19h19 19 19 92596 213567 235606 :=
  ChainAt.close (by decide +kernel : min 235606 (Maple.exteriorCost 92596) < 213567)

private theorem chainL575k19h19_129 : ChainAt false policyL575k19h19 19 19 110221 191528 235606 :=
  ChainAt.split (mid:=213567) (ChainAt.cons partL575k19h19_130 (ChainAt.cons partL575k19h19_131 (ChainAt.cons partL575k19h19_132 (chainL575k19h19_133)))) (ChainAt.cons partL575k19h19_136 (ChainAt.cons partL575k19h19_137 (ChainAt.cons partL575k19h19_138 (chainL575k19h19_139))))

private theorem chainL575k19h19_119 : ChainAt false policyL575k19h19 19 19 120286 191528 235606 :=
  ChainAt.cons partL575k19h19_119 (ChainAt.cons partL575k19h19_120 (ChainAt.cons partL575k19h19_121 (ChainAt.cons partL575k19h19_122 (ChainAt.cons partL575k19h19_123 (ChainAt.cons partL575k19h19_124 (ChainAt.cons partL575k19h19_125 (ChainAt.cons partL575k19h19_126 (ChainAt.cons partL575k19h19_127 (ChainAt.cons partL575k19h19_128 (chainL575k19h19_129))))))))))

private theorem partL575k19h19_140 : entry false policyL575k19h19 19 19 120286 114458 5 986357 235606 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_141 : entry false policyL575k19h19 19 19 114458 107554 5 885237 235606 1000000 = true := by
  decide +kernel

private theorem partL575k19h19_142 : entry false policyL575k19h19 19 19 107554 97796 5 715673 235606 1000000 = true := by
  decide +kernel

private theorem chainL575k19h19_143 : ChainAt false policyL575k19h19 19 19 97796 235606 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 97796) < 235606)

private theorem chainL575k19h19_140 : ChainAt false policyL575k19h19 19 19 120286 235606 1000000 :=
  ChainAt.cons partL575k19h19_140 (ChainAt.cons partL575k19h19_141 (ChainAt.cons partL575k19h19_142 (chainL575k19h19_143)))

private theorem chainL575k19h19_118 : ChainAt false policyL575k19h19 19 19 120286 191528 1000000 :=
  ChainAt.split (mid:=235606) (chainL575k19h19_119) (chainL575k19h19_140)

private theorem chainL575k19h19_105 : ChainAt false policyL575k19h19 19 19 133586 191528 1000000 :=
  ChainAt.cons partL575k19h19_105 (ChainAt.cons partL575k19h19_106 (ChainAt.cons partL575k19h19_107 (ChainAt.cons partL575k19h19_108 (ChainAt.cons partL575k19h19_109 (ChainAt.cons partL575k19h19_110 (ChainAt.cons partL575k19h19_111 (ChainAt.cons partL575k19h19_112 (ChainAt.cons partL575k19h19_113 (ChainAt.cons partL575k19h19_114 (ChainAt.cons partL575k19h19_115 (ChainAt.cons partL575k19h19_116 (ChainAt.cons partL575k19h19_117 (chainL575k19h19_118)))))))))))))

private theorem chainL575k19h19_8 : ChainAt false policyL575k19h19 19 19 154845 0 1000000 :=
  ChainAt.split (mid:=191528) (ChainAt.cons partL575k19h19_9 (ChainAt.cons partL575k19h19_10 (ChainAt.cons partL575k19h19_11 (ChainAt.cons partL575k19h19_12 (chainL575k19h19_13))))) (ChainAt.cons partL575k19h19_101 (ChainAt.cons partL575k19h19_102 (ChainAt.cons partL575k19h19_103 (ChainAt.cons partL575k19h19_104 (chainL575k19h19_105)))))

private theorem coverL575k19h19 : Covers false policyL575k19h19 19 19 :=
  ChainAt.cons partL575k19h19_0 (ChainAt.cons partL575k19h19_1 (ChainAt.cons partL575k19h19_2 (ChainAt.cons partL575k19h19_3 (ChainAt.cons partL575k19h19_4 (ChainAt.cons partL575k19h19_5 (ChainAt.cons partL575k19h19_6 (ChainAt.cons partL575k19h19_7 (chainL575k19h19_8))))))))

theorem rangeL575k19h19 : Section 575 589 19 19 :=
  section_of (p:=11085) (u:=104377) (P:=44747) coverL575k19h19 tollL575k19h19 gainL575k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
