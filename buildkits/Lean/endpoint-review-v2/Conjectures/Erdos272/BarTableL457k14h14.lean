module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 457 to 462, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL457k14h14 : Mid.Policy := ⟨457, 462, 36, 14, 11060, 101544, false⟩

private theorem gainL457k14h14 : WorstPoint.Gram.checkGain true 13 30177 457 6 = true := by
  decide +kernel

private theorem tollL457k14h14 : WorstPoint.crestToll policyL457k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL457k14h14_1 : entry false policyL457k14h14 14 14 254000 242499 3 1999 0 500000 = true := by
  decide +kernel

private theorem partL457k14h14_2 : entry false policyL457k14h14 14 14 242499 240272 3 1974769 0 500000 = true := by
  decide +kernel

private theorem partL457k14h14_3 : entry false policyL457k14h14 14 14 240272 238987 3 1965703 0 500000 = true := by
  decide +kernel

private theorem partL457k14h14_5 : entry false policyL457k14h14 14 14 238987 223439 3 1960453 0 250000 = true := by
  decide +kernel

private theorem partL457k14h14_6 : entry false policyL457k14h14 14 14 223439 208044 3 5251901025 0 250000 = true := by
  decide +kernel

private theorem partL457k14h14_7 : entry false policyL457k14h14 14 14 208044 199571 3 5251834725 0 250000 = true := by
  decide +kernel

private theorem partL457k14h14_8 : entry false policyL457k14h14 14 14 199571 195056 3 5051796987 0 250000 = true := by
  decide +kernel

private theorem partL457k14h14_9 : entry false policyL457k14h14 14 14 195056 191971 3 5051776657 0 250000 = true := by
  decide +kernel

private theorem partL457k14h14_10 : entry false policyL457k14h14 14 14 191971 190629 3 5051762631 0 250000 = true := by
  decide +kernel

private theorem partL457k14h14_12 : entry false policyL457k14h14 14 14 190629 175818 3 4649756093 0 125000 = true := by
  decide +kernel

private theorem partL457k14h14_13 : entry false policyL457k14h14 14 14 175818 162470 3 4449686677 0 125000 = true := by
  decide +kernel

private theorem partL457k14h14_14 : entry false policyL457k14h14 14 14 162470 152890 3 4449621753 0 125000 = true := by
  decide +kernel

private theorem partL457k14h14_15 : entry false policyL457k14h14 14 14 152890 144563 3 4249573297 0 125000 = true := by
  decide +kernel

private theorem partL457k14h14_16 : entry false policyL457k14h14 14 14 144563 137818 3 4249530107 0 125000 = true := by
  decide +kernel

private theorem partL457k14h14_17 : entry false policyL457k14h14 14 14 137818 132418 3 4251494205 0 125000 = true := by
  decide +kernel

private theorem partL457k14h14_18 : entry false policyL457k14h14 14 14 132418 128631 3 4251464823 0 125000 = true := by
  decide +kernel

private theorem partL457k14h14_19 : entry false policyL457k14h14 14 14 128631 125595 3 4251443859 0 125000 = true := by
  decide +kernel

private theorem partL457k14h14_21 : entry false policyL457k14h14 14 14 125595 114066 4 4051426627 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_22 : entry false policyL457k14h14 14 14 114066 98788 4 4251360199 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_23 : entry false policyL457k14h14 14 14 98788 84814 4 4271266495 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_24 : entry false policyL457k14h14 14 14 84814 74463 4 4271174185 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_25 : entry false policyL457k14h14 14 14 74463 66935 4 4273100791 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_26 : entry false policyL457k14h14 14 14 66935 61471 4 4273044145 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_27 : entry false policyL457k14h14 14 14 61471 57728 4 4273001007 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_28 : entry false policyL457k14h14 14 14 57728 55251 4 4292970361 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_29 : entry false policyL457k14h14 14 14 55251 53121 4 4092949315 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_30 : entry false policyL457k14h14 14 14 53121 51579 4 4092931013 0 62500 = true := by
  decide +kernel

private theorem partL457k14h14_32 : entry false policyL457k14h14 14 14 51579 47634 4 3892917335 0 31250 = true := by
  decide +kernel

private theorem partL457k14h14_33 : entry false policyL457k14h14 14 14 47634 45281 4 3892881903 0 31250 = true := by
  decide +kernel

private theorem partL457k14h14_34 : entry false policyL457k14h14 14 14 45281 43659 4 3892860067 0 31250 = true := by
  decide +kernel

private theorem partL457k14h14_36 : entry false policyL457k14h14 14 14 43659 41616 4 3892844683 0 15625 = true := by
  decide +kernel

private theorem partL457k14h14_37 : entry false policyL457k14h14 14 14 41616 38164 4 891429712430 0 15625 = true := by
  decide +kernel

private theorem partL457k14h14_38 : entry false policyL457k14h14 14 14 38164 31856 4 907055693480 0 15625 = true := by
  decide +kernel

private theorem partL457k14h14_39 : entry false policyL457k14h14 14 14 31856 20202 4 935971654900 0 15625 = true := by
  decide +kernel

private theorem partL457k14h14_40 : entry false policyL457k14h14 14 14 20202 569 3 1044359617894 0 15625 = true := by
  decide +kernel

private theorem partL457k14h14_41 : entry false policyL457k14h14 14 14 569 0 2 100416 0 15625 = true := by
  decide +kernel

private theorem partL457k14h14_42 : entry false policyL457k14h14 14 14 43659 41445 4 3892798115 15625 31250 = true := by
  decide +kernel

private theorem partL457k14h14_43 : entry false policyL457k14h14 14 14 41445 37988 4 831227601708 15625 31250 = true := by
  decide +kernel

private theorem partL457k14h14_44 : entry false policyL457k14h14 14 14 37988 31656 4 846711578508 15625 31250 = true := by
  decide +kernel

private theorem partL457k14h14_45 : entry false policyL457k14h14 14 14 31656 20053 4 875429530122 15625 31250 = true := by
  decide +kernel

private theorem partL457k14h14_46 : entry false policyL457k14h14 14 14 20053 0 3 479900 15625 31250 = true := by
  decide +kernel

private theorem chainL457k14h14_35 : ChainAt false policyL457k14h14 14 14 43659 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL457k14h14_36 (ChainAt.cons partL457k14h14_37 (ChainAt.cons partL457k14h14_38 (ChainAt.cons partL457k14h14_39 (ChainAt.cons partL457k14h14_40 (ChainAt.endAt partL457k14h14_41)))))) (ChainAt.cons partL457k14h14_42 (ChainAt.cons partL457k14h14_43 (ChainAt.cons partL457k14h14_44 (ChainAt.cons partL457k14h14_45 (ChainAt.endAt partL457k14h14_46)))))

private theorem partL457k14h14_47 : entry false policyL457k14h14 14 14 51579 46722 4 4092832627 31250 62500 = true := by
  decide +kernel

private theorem partL457k14h14_48 : entry false policyL457k14h14 14 14 46722 43531 4 4092779731 31250 62500 = true := by
  decide +kernel

private theorem partL457k14h14_49 : entry false policyL457k14h14 14 14 43531 41183 4 4092742715 31250 62500 = true := by
  decide +kernel

private theorem partL457k14h14_50 : entry false policyL457k14h14 14 14 41183 39746 4 4092714115 31250 62500 = true := by
  decide +kernel

private theorem partL457k14h14_51 : entry false policyL457k14h14 14 14 39746 38351 4 778269470142 31250 62500 = true := by
  decide +kernel

private theorem partL457k14h14_52 : entry false policyL457k14h14 14 14 38351 35796 4 673738 31250 62500 = true := by
  decide +kernel

private theorem partL457k14h14_53 : entry false policyL457k14h14 14 14 35796 30268 4 639028 31250 62500 = true := by
  decide +kernel

private theorem partL457k14h14_54 : entry false policyL457k14h14 14 14 30268 17920 4 555552 31250 62500 = true := by
  decide +kernel

private theorem partL457k14h14_55 : entry false policyL457k14h14 14 14 17920 1405 2 269060 31250 62500 = true := by
  decide +kernel

private theorem chainL457k14h14_56 : ChainAt false policyL457k14h14 14 14 1405 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 1405) < 31250)

private theorem chainL457k14h14_31 : ChainAt false policyL457k14h14 14 14 51579 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL457k14h14_32 (ChainAt.cons partL457k14h14_33 (ChainAt.cons partL457k14h14_34 (chainL457k14h14_35)))) (ChainAt.cons partL457k14h14_47 (ChainAt.cons partL457k14h14_48 (ChainAt.cons partL457k14h14_49 (ChainAt.cons partL457k14h14_50 (ChainAt.cons partL457k14h14_51 (ChainAt.cons partL457k14h14_52 (ChainAt.cons partL457k14h14_53 (ChainAt.cons partL457k14h14_54 (ChainAt.cons partL457k14h14_55 (chainL457k14h14_56))))))))))

private theorem chainL457k14h14_27 : ChainAt false policyL457k14h14 14 14 61471 0 62500 :=
  ChainAt.cons partL457k14h14_27 (ChainAt.cons partL457k14h14_28 (ChainAt.cons partL457k14h14_29 (ChainAt.cons partL457k14h14_30 (chainL457k14h14_31))))

private theorem partL457k14h14_57 : entry false policyL457k14h14 14 14 125595 105371 4 4251369219 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_58 : entry false policyL457k14h14 14 14 105371 87894 4 4451230609 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_59 : entry false policyL457k14h14 14 14 87894 74834 4 4473094645 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_60 : entry false policyL457k14h14 14 14 74834 64996 4 4672979049 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_61 : entry false policyL457k14h14 14 14 64996 58406 4 4672880033 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_62 : entry false policyL457k14h14 14 14 58406 53792 4 4474805387 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_63 : entry false policyL457k14h14 14 14 53792 49493 4 4494747927 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_64 : entry false policyL457k14h14 14 14 49493 45379 4 4294688835 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_65 : entry false policyL457k14h14 14 14 45379 41504 4 4294625915 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_66 : entry false policyL457k14h14 14 14 41504 37693 4 553898 62500 125000 = true := by
  decide +kernel

private theorem partL457k14h14_67 : entry false policyL457k14h14 14 14 37693 28185 4 474548 62500 125000 = true := by
  decide +kernel

private theorem chainL457k14h14_68 : ChainAt false policyL457k14h14 14 14 28185 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 28185) < 62500)

private theorem chainL457k14h14_63 : ChainAt false policyL457k14h14 14 14 53792 62500 125000 :=
  ChainAt.cons partL457k14h14_63 (ChainAt.cons partL457k14h14_64 (ChainAt.cons partL457k14h14_65 (ChainAt.cons partL457k14h14_66 (ChainAt.cons partL457k14h14_67 (chainL457k14h14_68)))))

private theorem chainL457k14h14_20 : ChainAt false policyL457k14h14 14 14 125595 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL457k14h14_21 (ChainAt.cons partL457k14h14_22 (ChainAt.cons partL457k14h14_23 (ChainAt.cons partL457k14h14_24 (ChainAt.cons partL457k14h14_25 (ChainAt.cons partL457k14h14_26 (chainL457k14h14_27))))))) (ChainAt.cons partL457k14h14_57 (ChainAt.cons partL457k14h14_58 (ChainAt.cons partL457k14h14_59 (ChainAt.cons partL457k14h14_60 (ChainAt.cons partL457k14h14_61 (ChainAt.cons partL457k14h14_62 (chainL457k14h14_63)))))))

private theorem chainL457k14h14_13 : ChainAt false policyL457k14h14 14 14 175818 0 125000 :=
  ChainAt.cons partL457k14h14_13 (ChainAt.cons partL457k14h14_14 (ChainAt.cons partL457k14h14_15 (ChainAt.cons partL457k14h14_16 (ChainAt.cons partL457k14h14_17 (ChainAt.cons partL457k14h14_18 (ChainAt.cons partL457k14h14_19 (chainL457k14h14_20)))))))

private theorem partL457k14h14_69 : entry false policyL457k14h14 14 14 190629 172234 3 4851713319 125000 250000 = true := by
  decide +kernel

private theorem partL457k14h14_70 : entry false policyL457k14h14 14 14 172234 155862 3 4651608075 125000 250000 = true := by
  decide +kernel

private theorem partL457k14h14_71 : entry false policyL457k14h14 14 14 155862 142555 3 4451506967 125000 250000 = true := by
  decide +kernel

private theorem partL457k14h14_72 : entry false policyL457k14h14 14 14 142555 125115 3 4451418495 125000 250000 = true := by
  decide +kernel

private theorem partL457k14h14_73 : entry false policyL457k14h14 14 14 125115 110687 4 4451291121 125000 250000 = true := by
  decide +kernel

private theorem partL457k14h14_74 : entry false policyL457k14h14 14 14 110687 97573 4 4653172611 125000 250000 = true := by
  decide +kernel

private theorem partL457k14h14_75 : entry false policyL457k14h14 14 14 97573 83896 4 4853049581 125000 250000 = true := by
  decide +kernel

private theorem partL457k14h14_76 : entry false policyL457k14h14 14 14 83896 69834 4 4672895941 125000 250000 = true := by
  decide +kernel

private theorem partL457k14h14_77 : entry false policyL457k14h14 14 14 69834 54367 4 4674683757 125000 250000 = true := by
  decide +kernel

private theorem chainL457k14h14_78 : ChainAt false policyL457k14h14 14 14 54367 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 54367) < 125000)

private theorem chainL457k14h14_70 : ChainAt false policyL457k14h14 14 14 172234 125000 250000 :=
  ChainAt.cons partL457k14h14_70 (ChainAt.cons partL457k14h14_71 (ChainAt.cons partL457k14h14_72 (ChainAt.cons partL457k14h14_73 (ChainAt.cons partL457k14h14_74 (ChainAt.cons partL457k14h14_75 (ChainAt.cons partL457k14h14_76 (ChainAt.cons partL457k14h14_77 (chainL457k14h14_78))))))))

private theorem chainL457k14h14_11 : ChainAt false policyL457k14h14 14 14 190629 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL457k14h14_12 (chainL457k14h14_13)) (ChainAt.cons partL457k14h14_69 (chainL457k14h14_70))

private theorem partL457k14h14_79 : entry false policyL457k14h14 14 14 238987 207881 3 1945069 250000 500000 = true := by
  decide +kernel

private theorem partL457k14h14_80 : entry false policyL457k14h14 14 14 207881 189280 3 5451765879 250000 500000 = true := by
  decide +kernel

private theorem partL457k14h14_81 : entry false policyL457k14h14 14 14 189280 178812 3 5051640751 250000 500000 = true := by
  decide +kernel

private theorem partL457k14h14_82 : entry false policyL457k14h14 14 14 178812 161276 3 4851563889 250000 500000 = true := by
  decide +kernel

private theorem partL457k14h14_83 : entry false policyL457k14h14 14 14 161276 146826 3 1416273 250000 500000 = true := by
  decide +kernel

private theorem partL457k14h14_84 : entry false policyL457k14h14 14 14 146826 130385 4 1279093 250000 500000 = true := by
  decide +kernel

private theorem partL457k14h14_85 : entry false policyL457k14h14 14 14 130385 108780 4 1084795 250000 500000 = true := by
  decide +kernel

private theorem chainL457k14h14_86 : ChainAt false policyL457k14h14 14 14 108780 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 108780) < 250000)

private theorem chainL457k14h14_4 : ChainAt false policyL457k14h14 14 14 238987 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL457k14h14_5 (ChainAt.cons partL457k14h14_6 (ChainAt.cons partL457k14h14_7 (ChainAt.cons partL457k14h14_8 (ChainAt.cons partL457k14h14_9 (ChainAt.cons partL457k14h14_10 (chainL457k14h14_11))))))) (ChainAt.cons partL457k14h14_79 (ChainAt.cons partL457k14h14_80 (ChainAt.cons partL457k14h14_81 (ChainAt.cons partL457k14h14_82 (ChainAt.cons partL457k14h14_83 (ChainAt.cons partL457k14h14_84 (ChainAt.cons partL457k14h14_85 (chainL457k14h14_86))))))))

private theorem partL457k14h14_87 : entry false policyL457k14h14 14 14 254000 219227 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL457k14h14_88 : entry false policyL457k14h14 14 14 219227 182656 3 1717485 500000 1000000 = true := by
  decide +kernel

private theorem chainL457k14h14_89 : ChainAt false policyL457k14h14 14 14 182656 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 182656) < 500000)

private theorem chainL457k14h14_0 : ChainAt false policyL457k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL457k14h14_1 (ChainAt.cons partL457k14h14_2 (ChainAt.cons partL457k14h14_3 (chainL457k14h14_4)))) (ChainAt.cons partL457k14h14_87 (ChainAt.cons partL457k14h14_88 (chainL457k14h14_89)))

private theorem coverL457k14h14 : Covers false policyL457k14h14 14 14 :=
  chainL457k14h14_0

theorem rangeL457k14h14 : Section 457 462 14 14 :=
  section_of (N:=457) (M:=462) (k:=14) (H:=14) (p:=11060) (u:=101544) (P:=30177) coverL457k14h14 tollL457k14h14 gainL457k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
