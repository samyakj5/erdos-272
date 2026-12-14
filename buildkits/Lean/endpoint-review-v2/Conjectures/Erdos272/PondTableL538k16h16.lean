module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 538 to 574, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL538k16h16 : Mid.Policy := ⟨538, 574, 37, 16, 10843, 101098, false⟩

private theorem gainL538k16h16 : WorstPoint.Gram.checkGain true 15 36117 538 37 = true := by
  decide +kernel

private theorem tollL538k16h16 : WorstPoint.crestToll policyL538k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL538k16h16_1 : entry false policyL538k16h16 16 16 254000 231923 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL538k16h16_2 : entry false policyL538k16h16 16 16 231923 223221 4 1931337 0 500000 = true := by
  decide +kernel

private theorem partL538k16h16_3 : entry false policyL538k16h16 16 16 223221 219245 4 1894853 0 500000 = true := by
  decide +kernel

private theorem partL538k16h16_4 : entry false policyL538k16h16 16 16 219245 216981 4 1877947 0 500000 = true := by
  decide +kernel

private theorem partL538k16h16_6 : entry false policyL538k16h16 16 16 216981 201246 4 1868251 0 250000 = true := by
  decide +kernel

private theorem partL538k16h16_7 : entry false policyL538k16h16 16 16 201246 192088 4 1799421 0 250000 = true := by
  decide +kernel

private theorem partL538k16h16_8 : entry false policyL538k16h16 16 16 192088 187063 4 1758115 0 250000 = true := by
  decide +kernel

private theorem partL538k16h16_9 : entry false policyL538k16h16 16 16 187063 185093 4 1735033 0 250000 = true := by
  decide +kernel

private theorem partL538k16h16_10 : entry false policyL538k16h16 16 16 185093 183284 4 1725899 0 250000 = true := by
  decide +kernel

private theorem partL538k16h16_11 : entry false policyL538k16h16 16 16 183284 177690 4 1717469 0 250000 = true := by
  decide +kernel

private theorem partL538k16h16_12 : entry false policyL538k16h16 16 16 177690 174267 4 1691133 0 250000 = true := by
  decide +kernel

private theorem partL538k16h16_13 : entry false policyL538k16h16 16 16 174267 172007 4 1674813 0 250000 = true := by
  decide +kernel

private theorem partL538k16h16_14 : entry false policyL538k16h16 16 16 172007 169908 4 1663951 0 250000 = true := by
  decide +kernel

private theorem partL538k16h16_16 : entry false policyL538k16h16 16 16 169908 157441 4 1653797 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_17 : entry false policyL538k16h16 16 16 157441 147570 4 1592155 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_18 : entry false policyL538k16h16 16 16 147570 139725 4 1541595 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_19 : entry false policyL538k16h16 16 16 139725 133690 4 1500195 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_20 : entry false policyL538k16h16 16 16 133690 129574 4 1467547 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_21 : entry false policyL538k16h16 16 16 129574 126128 4 1444857 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_22 : entry false policyL538k16h16 16 16 126128 123227 4 1425583 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_23 : entry false policyL538k16h16 16 16 123227 115720 4 1409151 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_24 : entry false policyL538k16h16 16 16 115720 106592 4 1365707 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_25 : entry false policyL538k16h16 16 16 106592 99647 4 1310939 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_26 : entry false policyL538k16h16 16 16 99647 95140 4 1267679 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_27 : entry false policyL538k16h16 16 16 95140 91975 4 1238793 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_28 : entry false policyL538k16h16 16 16 91975 89898 5 1218097 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_29 : entry false policyL538k16h16 16 16 89898 88418 5 1204321 0 125000 = true := by
  decide +kernel

private theorem partL538k16h16_31 : entry false policyL538k16h16 16 16 88418 79718 5 1194409 0 62500 = true := by
  decide +kernel

private theorem partL538k16h16_32 : entry false policyL538k16h16 16 16 79718 72859 5 1134377 0 62500 = true := by
  decide +kernel

private theorem partL538k16h16_33 : entry false policyL538k16h16 16 16 72859 67860 5 1084699 0 62500 = true := by
  decide +kernel

private theorem partL538k16h16_34 : entry false policyL538k16h16 16 16 67860 64080 5 1047001 0 62500 = true := by
  decide +kernel

private theorem partL538k16h16_35 : entry false policyL538k16h16 16 16 64080 61191 5 1017563 0 62500 = true := by
  decide +kernel

private theorem partL538k16h16_36 : entry false policyL538k16h16 16 16 61191 59338 5 994475 0 62500 = true := by
  decide +kernel

private theorem partL538k16h16_38 : entry false policyL538k16h16 16 16 59338 55640 5 979377 0 31250 = true := by
  decide +kernel

private theorem partL538k16h16_39 : entry false policyL538k16h16 16 16 55640 52283 5 786387734912 0 31250 = true := by
  decide +kernel

private theorem partL538k16h16_40 : entry false policyL538k16h16 16 16 52283 47079 5 800725720344 0 31250 = true := by
  decide +kernel

private theorem partL538k16h16_41 : entry false policyL538k16h16 16 16 47079 39279 5 823171696078 0 31250 = true := by
  decide +kernel

private theorem partL538k16h16_42 : entry false policyL538k16h16 16 16 39279 27119 4 905931703688 0 31250 = true := by
  decide +kernel

private theorem partL538k16h16_43 : entry false policyL538k16h16 16 16 27119 4346 4 663714 0 31250 = true := by
  decide +kernel

private theorem partL538k16h16_44 : entry false policyL538k16h16 16 16 4346 0 2 268698 0 31250 = true := by
  decide +kernel

private theorem chainL538k16h16_41 : ChainAt false policyL538k16h16 16 16 47079 0 31250 :=
  ChainAt.cons partL538k16h16_41 (ChainAt.cons partL538k16h16_42 (ChainAt.cons partL538k16h16_43 (ChainAt.endAt partL538k16h16_44)))

private theorem partL538k16h16_45 : entry false policyL538k16h16 16 16 59338 53671 5 906141 31250 62500 = true := by
  decide +kernel

private theorem partL538k16h16_46 : entry false policyL538k16h16 16 16 53671 49828 5 850217 31250 62500 = true := by
  decide +kernel

private theorem partL538k16h16_47 : entry false policyL538k16h16 16 16 49828 45056 5 691463501360 31250 62500 = true := by
  decide +kernel

private theorem partL538k16h16_48 : entry false policyL538k16h16 16 16 45056 37814 5 711751468310 31250 62500 = true := by
  decide +kernel

private theorem partL538k16h16_49 : entry false policyL538k16h16 16 16 37814 24466 4 666608 31250 62500 = true := by
  decide +kernel

private theorem partL538k16h16_50 : entry false policyL538k16h16 16 16 24466 0 4 448766 31250 62500 = true := by
  decide +kernel

private theorem chainL538k16h16_48 : ChainAt false policyL538k16h16 16 16 45056 31250 62500 :=
  ChainAt.cons partL538k16h16_48 (ChainAt.cons partL538k16h16_49 (ChainAt.endAt partL538k16h16_50))

private theorem chainL538k16h16_37 : ChainAt false policyL538k16h16 16 16 59338 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL538k16h16_38 (ChainAt.cons partL538k16h16_39 (ChainAt.cons partL538k16h16_40 (chainL538k16h16_41)))) (ChainAt.cons partL538k16h16_45 (ChainAt.cons partL538k16h16_46 (ChainAt.cons partL538k16h16_47 (chainL538k16h16_48))))

private theorem partL538k16h16_51 : entry false policyL538k16h16 16 16 88418 77518 5 1094529 62500 125000 = true := by
  decide +kernel

private theorem partL538k16h16_52 : entry false policyL538k16h16 16 16 77518 68981 5 999435 62500 125000 = true := by
  decide +kernel

private theorem partL538k16h16_53 : entry false policyL538k16h16 16 16 68981 62345 5 916971 62500 125000 = true := by
  decide +kernel

private theorem partL538k16h16_54 : entry false policyL538k16h16 16 16 62345 57298 5 846343 62500 125000 = true := by
  decide +kernel

private theorem partL538k16h16_55 : entry false policyL538k16h16 16 16 57298 53574 5 787567 62500 125000 = true := by
  decide +kernel

private theorem partL538k16h16_56 : entry false policyL538k16h16 16 16 53574 49907 5 740583 62500 125000 = true := by
  decide +kernel

private theorem partL538k16h16_57 : entry false policyL538k16h16 16 16 49907 46587 5 690480 62500 125000 = true := by
  decide +kernel

private theorem partL538k16h16_58 : entry false policyL538k16h16 16 16 46587 39795 5 640900 62500 125000 = true := by
  decide +kernel

private theorem partL538k16h16_59 : entry false policyL538k16h16 16 16 39795 25256 5 520314 62500 125000 = true := by
  decide +kernel

private theorem chainL538k16h16_60 : ChainAt false policyL538k16h16 16 16 25256 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 25256) < 62500)

private theorem chainL538k16h16_30 : ChainAt false policyL538k16h16 16 16 88418 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL538k16h16_31 (ChainAt.cons partL538k16h16_32 (ChainAt.cons partL538k16h16_33 (ChainAt.cons partL538k16h16_34 (ChainAt.cons partL538k16h16_35 (ChainAt.cons partL538k16h16_36 (chainL538k16h16_37))))))) (ChainAt.cons partL538k16h16_51 (ChainAt.cons partL538k16h16_52 (ChainAt.cons partL538k16h16_53 (ChainAt.cons partL538k16h16_54 (ChainAt.cons partL538k16h16_55 (ChainAt.cons partL538k16h16_56 (ChainAt.cons partL538k16h16_57 (ChainAt.cons partL538k16h16_58 (ChainAt.cons partL538k16h16_59 (chainL538k16h16_60))))))))))

private theorem chainL538k16h16_27 : ChainAt false policyL538k16h16 16 16 95140 0 125000 :=
  ChainAt.cons partL538k16h16_27 (ChainAt.cons partL538k16h16_28 (ChainAt.cons partL538k16h16_29 (chainL538k16h16_30)))

private theorem partL538k16h16_61 : entry false policyL538k16h16 16 16 169908 152156 4 1589553 125000 250000 = true := by
  decide +kernel

private theorem partL538k16h16_62 : entry false policyL538k16h16 16 16 152156 134077 4 1478519 125000 250000 = true := by
  decide +kernel

private theorem partL538k16h16_63 : entry false policyL538k16h16 16 16 134077 116524 4 1353971 125000 250000 = true := by
  decide +kernel

private theorem partL538k16h16_64 : entry false policyL538k16h16 16 16 116524 102851 4 1217751 125000 250000 = true := by
  decide +kernel

private theorem partL538k16h16_65 : entry false policyL538k16h16 16 16 102851 91963 4 1096499 125000 250000 = true := by
  decide +kernel

private theorem partL538k16h16_66 : entry false policyL538k16h16 16 16 91963 80137 5 985693 125000 250000 = true := by
  decide +kernel

private theorem partL538k16h16_67 : entry false policyL538k16h16 16 16 80137 66715 5 842107 125000 250000 = true := by
  decide +kernel

private theorem partL538k16h16_68 : entry false policyL538k16h16 16 16 66715 50843 5 615473 125000 250000 = true := by
  decide +kernel

private theorem chainL538k16h16_69 : ChainAt false policyL538k16h16 16 16 50843 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 50843) < 125000)

private theorem chainL538k16h16_15 : ChainAt false policyL538k16h16 16 16 169908 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL538k16h16_16 (ChainAt.cons partL538k16h16_17 (ChainAt.cons partL538k16h16_18 (ChainAt.cons partL538k16h16_19 (ChainAt.cons partL538k16h16_20 (ChainAt.cons partL538k16h16_21 (ChainAt.cons partL538k16h16_22 (ChainAt.cons partL538k16h16_23 (ChainAt.cons partL538k16h16_24 (ChainAt.cons partL538k16h16_25 (ChainAt.cons partL538k16h16_26 (chainL538k16h16_27)))))))))))) (ChainAt.cons partL538k16h16_61 (ChainAt.cons partL538k16h16_62 (ChainAt.cons partL538k16h16_63 (ChainAt.cons partL538k16h16_64 (ChainAt.cons partL538k16h16_65 (ChainAt.cons partL538k16h16_66 (ChainAt.cons partL538k16h16_67 (ChainAt.cons partL538k16h16_68 (chainL538k16h16_69)))))))))

private theorem chainL538k16h16_13 : ChainAt false policyL538k16h16 16 16 174267 0 250000 :=
  ChainAt.cons partL538k16h16_13 (ChainAt.cons partL538k16h16_14 (chainL538k16h16_15))

private theorem partL538k16h16_70 : entry false policyL538k16h16 16 16 216981 186979 4 1817137 250000 500000 = true := by
  decide +kernel

private theorem partL538k16h16_71 : entry false policyL538k16h16 16 16 186979 173856 4 1619301 250000 500000 = true := by
  decide +kernel

private theorem partL538k16h16_72 : entry false policyL538k16h16 16 16 173856 150284 4 1520727 250000 500000 = true := by
  decide +kernel

private theorem partL538k16h16_73 : entry false policyL538k16h16 16 16 150284 123650 4 1314041 250000 500000 = true := by
  decide +kernel

private theorem partL538k16h16_74 : entry false policyL538k16h16 16 16 123650 94671 4 982915 250000 500000 = true := by
  decide +kernel

private theorem chainL538k16h16_75 : ChainAt false policyL538k16h16 16 16 94671 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 94671) < 250000)

private theorem chainL538k16h16_5 : ChainAt false policyL538k16h16 16 16 216981 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL538k16h16_6 (ChainAt.cons partL538k16h16_7 (ChainAt.cons partL538k16h16_8 (ChainAt.cons partL538k16h16_9 (ChainAt.cons partL538k16h16_10 (ChainAt.cons partL538k16h16_11 (ChainAt.cons partL538k16h16_12 (chainL538k16h16_13)))))))) (ChainAt.cons partL538k16h16_70 (ChainAt.cons partL538k16h16_71 (ChainAt.cons partL538k16h16_72 (ChainAt.cons partL538k16h16_73 (ChainAt.cons partL538k16h16_74 (chainL538k16h16_75))))))

private theorem partL538k16h16_76 : entry false policyL538k16h16 16 16 254000 210180 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL538k16h16_77 : entry false policyL538k16h16 16 16 210180 158814 4 1607397 500000 1000000 = true := by
  decide +kernel

private theorem chainL538k16h16_78 : ChainAt false policyL538k16h16 16 16 158814 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 158814) < 500000)

private theorem chainL538k16h16_0 : ChainAt false policyL538k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL538k16h16_1 (ChainAt.cons partL538k16h16_2 (ChainAt.cons partL538k16h16_3 (ChainAt.cons partL538k16h16_4 (chainL538k16h16_5))))) (ChainAt.cons partL538k16h16_76 (ChainAt.cons partL538k16h16_77 (chainL538k16h16_78)))

private theorem coverL538k16h16 : Covers false policyL538k16h16 16 16 :=
  chainL538k16h16_0

theorem rangeL538k16h16 : Section 538 574 16 16 :=
  section_of (N:=538) (M:=574) (k:=16) (H:=16) (p:=10843) (u:=101098) (P:=36117) coverL538k16h16 tollL538k16h16 gainL538k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
