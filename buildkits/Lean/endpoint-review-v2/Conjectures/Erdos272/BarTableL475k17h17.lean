module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 475 to 487, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL475k17h17 : Mid.Policy := ⟨475, 487, 36, 17, 12439, 105033, false⟩

private theorem gainL475k17h17 : WorstPoint.Gram.checkGain true 16 38527 475 13 = true := by
  decide +kernel

private theorem tollL475k17h17 : WorstPoint.crestToll policyL475k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL475k17h17_1 : entry false policyL475k17h17 17 17 254000 240303 4 6254006255 0 500000 = true := by
  decide +kernel

private theorem partL475k17h17_2 : entry false policyL475k17h17 17 17 240303 235800 4 6055971885 0 500000 = true := by
  decide +kernel

private theorem partL475k17h17_3 : entry false policyL475k17h17 17 17 235800 233916 4 6055953425 0 500000 = true := by
  decide +kernel

private theorem partL475k17h17_5 : entry false policyL475k17h17 17 17 233916 219282 4 5653945249 0 250000 = true := by
  decide +kernel

private theorem partL475k17h17_6 : entry false policyL475k17h17 17 17 219282 209241 4 5653883757 0 250000 = true := by
  decide +kernel

private theorem partL475k17h17_7 : entry false policyL475k17h17 17 17 209241 204410 4 5453840169 0 250000 = true := by
  decide +kernel

private theorem partL475k17h17_8 : entry false policyL475k17h17 17 17 204410 201490 4 5453818923 0 250000 = true := by
  decide +kernel

private theorem partL475k17h17_10 : entry false policyL475k17h17 17 17 201490 190103 4 5253805759 0 125000 = true := by
  decide +kernel

private theorem partL475k17h17_11 : entry false policyL475k17h17 17 17 190103 181820 4 5251754285 0 125000 = true := by
  decide +kernel

private theorem partL475k17h17_12 : entry false policyL475k17h17 17 17 181820 173503 4 5051715667 0 125000 = true := by
  decide +kernel

private theorem partL475k17h17_13 : entry false policyL475k17h17 17 17 173503 167410 4 4851675999 0 125000 = true := by
  decide +kernel

private theorem partL475k17h17_14 : entry false policyL475k17h17 17 17 167410 162256 4 4853646485 0 125000 = true := by
  decide +kernel

private theorem partL475k17h17_15 : entry false policyL475k17h17 17 17 162256 158557 4 4853621095 0 125000 = true := by
  decide +kernel

private theorem partL475k17h17_16 : entry false policyL475k17h17 17 17 158557 156771 4 4853602623 0 125000 = true := by
  decide +kernel

private theorem partL475k17h17_17 : entry false policyL475k17h17 17 17 156771 154219 4 4853593627 0 125000 = true := by
  decide +kernel

private theorem partL475k17h17_18 : entry false policyL475k17h17 17 17 154219 152884 4 4853580683 0 125000 = true := by
  decide +kernel

private theorem partL475k17h17_20 : entry false policyL475k17h17 17 17 152884 142962 4 4651573667 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_21 : entry false policyL475k17h17 17 17 142962 135792 4 4653522067 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_22 : entry false policyL475k17h17 17 17 135792 130621 5 4653483653 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_23 : entry false policyL475k17h17 17 17 130621 126175 5 4653455315 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_24 : entry false policyL475k17h17 17 17 126175 123277 5 4673430519 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_25 : entry false policyL475k17h17 17 17 123277 118267 5 4673414107 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_26 : entry false policyL475k17h17 17 17 118267 113414 5 4673385273 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_27 : entry false policyL475k17h17 17 17 113414 108467 5 4673356753 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_28 : entry false policyL475k17h17 17 17 108467 103857 5 4673327047 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_29 : entry false policyL475k17h17 17 17 103857 100660 5 4673298749 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_30 : entry false policyL475k17h17 17 17 100660 97734 5 4675278755 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_31 : entry false policyL475k17h17 17 17 97734 94054 5 584209839706 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_32 : entry false policyL475k17h17 17 17 94054 89015 5 598393830122 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_33 : entry false policyL475k17h17 17 17 89015 82122 5 617977816392 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_34 : entry false policyL475k17h17 17 17 82122 72807 5 645073796350 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_35 : entry false policyL475k17h17 17 17 72807 60949 5 682277766588 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_36 : entry false policyL475k17h17 17 17 60949 46248 5 730673723188 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_37 : entry false policyL475k17h17 17 17 46248 25587 4 865214 0 62500 = true := by
  decide +kernel

private theorem partL475k17h17_38 : entry false policyL475k17h17 17 17 25587 0 3 644838 0 62500 = true := by
  decide +kernel

private theorem chainL475k17h17_27 : ChainAt false policyL475k17h17 17 17 113414 0 62500 :=
  ChainAt.cons partL475k17h17_27 (ChainAt.cons partL475k17h17_28 (ChainAt.cons partL475k17h17_29 (ChainAt.cons partL475k17h17_30 (ChainAt.cons partL475k17h17_31 (ChainAt.cons partL475k17h17_32 (ChainAt.cons partL475k17h17_33 (ChainAt.cons partL475k17h17_34 (ChainAt.cons partL475k17h17_35 (ChainAt.cons partL475k17h17_36 (ChainAt.cons partL475k17h17_37 (ChainAt.endAt partL475k17h17_38)))))))))))

private theorem partL475k17h17_39 : entry false policyL475k17h17 17 17 152884 140259 4 4853535485 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_40 : entry false policyL475k17h17 17 17 140259 130576 4 4853461417 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_41 : entry false policyL475k17h17 17 17 130576 119760 5 4873401697 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_42 : entry false policyL475k17h17 17 17 119760 111671 5 4873331447 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_43 : entry false policyL475k17h17 17 17 111671 104299 5 4873276085 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_44 : entry false policyL475k17h17 17 17 104299 98414 5 4875223181 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_45 : entry false policyL475k17h17 17 17 98414 93710 5 4875179025 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_46 : entry false policyL475k17h17 17 17 93710 90299 5 4875142341 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_47 : entry false policyL475k17h17 17 17 90299 86915 5 381801491806 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_48 : entry false policyL475k17h17 17 17 86915 82818 5 394621476600 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_49 : entry false policyL475k17h17 17 17 82818 77642 5 410247457152 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_50 : entry false policyL475k17h17 17 17 77642 71271 5 430157430730 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_51 : entry false policyL475k17h17 17 17 71271 62425 5 939916 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_52 : entry false policyL475k17h17 17 17 62425 49807 5 847236 62500 125000 = true := by
  decide +kernel

private theorem partL475k17h17_53 : entry false policyL475k17h17 17 17 49807 28928 5 689052 62500 125000 = true := by
  decide +kernel

private theorem chainL475k17h17_54 : ChainAt false policyL475k17h17 17 17 28928 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 28928) < 62500)

private theorem chainL475k17h17_46 : ChainAt false policyL475k17h17 17 17 93710 62500 125000 :=
  ChainAt.cons partL475k17h17_46 (ChainAt.cons partL475k17h17_47 (ChainAt.cons partL475k17h17_48 (ChainAt.cons partL475k17h17_49 (ChainAt.cons partL475k17h17_50 (ChainAt.cons partL475k17h17_51 (ChainAt.cons partL475k17h17_52 (ChainAt.cons partL475k17h17_53 (chainL475k17h17_54))))))))

private theorem chainL475k17h17_19 : ChainAt false policyL475k17h17 17 17 152884 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL475k17h17_20 (ChainAt.cons partL475k17h17_21 (ChainAt.cons partL475k17h17_22 (ChainAt.cons partL475k17h17_23 (ChainAt.cons partL475k17h17_24 (ChainAt.cons partL475k17h17_25 (ChainAt.cons partL475k17h17_26 (chainL475k17h17_27)))))))) (ChainAt.cons partL475k17h17_39 (ChainAt.cons partL475k17h17_40 (ChainAt.cons partL475k17h17_41 (ChainAt.cons partL475k17h17_42 (ChainAt.cons partL475k17h17_43 (ChainAt.cons partL475k17h17_44 (ChainAt.cons partL475k17h17_45 (chainL475k17h17_46))))))))

private theorem chainL475k17h17_13 : ChainAt false policyL475k17h17 17 17 173503 0 125000 :=
  ChainAt.cons partL475k17h17_13 (ChainAt.cons partL475k17h17_14 (ChainAt.cons partL475k17h17_15 (ChainAt.cons partL475k17h17_16 (ChainAt.cons partL475k17h17_17 (ChainAt.cons partL475k17h17_18 (chainL475k17h17_19))))))

private theorem partL475k17h17_55 : entry false policyL475k17h17 17 17 201490 184080 4 5453772519 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_56 : entry false policyL475k17h17 17 17 184080 170105 4 5053677015 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_57 : entry false policyL475k17h17 17 17 170105 159390 4 5053595787 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_58 : entry false policyL475k17h17 17 17 159390 151445 4 5053529991 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_59 : entry false policyL475k17h17 17 17 151445 142120 4 4853478715 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_60 : entry false policyL475k17h17 17 17 142120 133596 4 5053416091 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_61 : entry false policyL475k17h17 17 17 133596 126842 5 5055355517 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_62 : entry false policyL475k17h17 17 17 126842 121637 5 5055305031 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_63 : entry false policyL475k17h17 17 17 121637 117405 5 5055264393 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_64 : entry false policyL475k17h17 17 17 117405 113595 5 5075230117 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_65 : entry false policyL475k17h17 17 17 113595 110376 5 5075198169 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_66 : entry false policyL475k17h17 17 17 110376 107373 5 5075170305 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_67 : entry false policyL475k17h17 17 17 107373 104348 5 5075143517 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_68 : entry false policyL475k17h17 17 17 104348 101209 5 5075115685 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_69 : entry false policyL475k17h17 17 17 101209 98068 5 5075085815 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_70 : entry false policyL475k17h17 17 17 98068 94931 5 5075054801 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_71 : entry false policyL475k17h17 17 17 94931 91774 5 5075022569 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_72 : entry false policyL475k17h17 17 17 91774 89011 5 5074988693 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_73 : entry false policyL475k17h17 17 17 89011 85910 5 5074957697 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_74 : entry false policyL475k17h17 17 17 85910 83229 5 5074921181 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_75 : entry false policyL475k17h17 17 17 83229 78922 5 882826 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_76 : entry false policyL475k17h17 17 17 78922 71718 5 825310 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_77 : entry false policyL475k17h17 17 17 71718 58735 5 713246 125000 250000 = true := by
  decide +kernel

private theorem partL475k17h17_78 : entry false policyL475k17h17 17 17 58735 29773 5 275790578330 125000 250000 = true := by
  decide +kernel

private theorem chainL475k17h17_79 : ChainAt false policyL475k17h17 17 17 29773 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 29773) < 125000)

private theorem chainL475k17h17_72 : ChainAt false policyL475k17h17 17 17 91774 125000 250000 :=
  ChainAt.cons partL475k17h17_72 (ChainAt.cons partL475k17h17_73 (ChainAt.cons partL475k17h17_74 (ChainAt.cons partL475k17h17_75 (ChainAt.cons partL475k17h17_76 (ChainAt.cons partL475k17h17_77 (ChainAt.cons partL475k17h17_78 (chainL475k17h17_79)))))))

private theorem chainL475k17h17_58 : ChainAt false policyL475k17h17 17 17 159390 125000 250000 :=
  ChainAt.cons partL475k17h17_58 (ChainAt.cons partL475k17h17_59 (ChainAt.cons partL475k17h17_60 (ChainAt.cons partL475k17h17_61 (ChainAt.cons partL475k17h17_62 (ChainAt.cons partL475k17h17_63 (ChainAt.cons partL475k17h17_64 (ChainAt.cons partL475k17h17_65 (ChainAt.cons partL475k17h17_66 (ChainAt.cons partL475k17h17_67 (ChainAt.cons partL475k17h17_68 (ChainAt.cons partL475k17h17_69 (ChainAt.cons partL475k17h17_70 (ChainAt.cons partL475k17h17_71 (chainL475k17h17_72))))))))))))))

private theorem chainL475k17h17_9 : ChainAt false policyL475k17h17 17 17 201490 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL475k17h17_10 (ChainAt.cons partL475k17h17_11 (ChainAt.cons partL475k17h17_12 (chainL475k17h17_13)))) (ChainAt.cons partL475k17h17_55 (ChainAt.cons partL475k17h17_56 (ChainAt.cons partL475k17h17_57 (chainL475k17h17_58))))

private theorem partL475k17h17_80 : entry false policyL475k17h17 17 17 233916 208098 4 1916617 250000 500000 = true := by
  decide +kernel

private theorem partL475k17h17_81 : entry false policyL475k17h17 17 17 208098 192139 4 5855767665 250000 500000 = true := by
  decide +kernel

private theorem partL475k17h17_82 : entry false policyL475k17h17 17 17 192139 183252 4 5453661203 250000 500000 = true := by
  decide +kernel

private theorem partL475k17h17_83 : entry false policyL475k17h17 17 17 183252 172719 4 5453597667 250000 500000 = true := by
  decide +kernel

private theorem partL475k17h17_84 : entry false policyL475k17h17 17 17 172719 157158 4 5253516983 250000 500000 = true := by
  decide +kernel

private theorem partL475k17h17_85 : entry false policyL475k17h17 17 17 157158 140709 4 5255384629 250000 500000 = true := by
  decide +kernel

private theorem partL475k17h17_86 : entry false policyL475k17h17 17 17 140709 122840 5 5255218313 250000 500000 = true := by
  decide +kernel

private theorem partL475k17h17_87 : entry false policyL475k17h17 17 17 122840 104897 5 969157 250000 500000 = true := by
  decide +kernel

private theorem chainL475k17h17_88 : ChainAt false policyL475k17h17 17 17 104897 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 104897) < 250000)

private theorem chainL475k17h17_4 : ChainAt false policyL475k17h17 17 17 233916 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL475k17h17_5 (ChainAt.cons partL475k17h17_6 (ChainAt.cons partL475k17h17_7 (ChainAt.cons partL475k17h17_8 (chainL475k17h17_9))))) (ChainAt.cons partL475k17h17_80 (ChainAt.cons partL475k17h17_81 (ChainAt.cons partL475k17h17_82 (ChainAt.cons partL475k17h17_83 (ChainAt.cons partL475k17h17_84 (ChainAt.cons partL475k17h17_85 (ChainAt.cons partL475k17h17_86 (ChainAt.cons partL475k17h17_87 (chainL475k17h17_88)))))))))

private theorem partL475k17h17_89 : entry false policyL475k17h17 17 17 254000 221930 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL475k17h17_90 : entry false policyL475k17h17 17 17 221930 185909 4 1747215 500000 1000000 = true := by
  decide +kernel

private theorem chainL475k17h17_91 : ChainAt false policyL475k17h17 17 17 185909 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 185909) < 500000)

private theorem chainL475k17h17_0 : ChainAt false policyL475k17h17 17 17 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL475k17h17_1 (ChainAt.cons partL475k17h17_2 (ChainAt.cons partL475k17h17_3 (chainL475k17h17_4)))) (ChainAt.cons partL475k17h17_89 (ChainAt.cons partL475k17h17_90 (chainL475k17h17_91)))

private theorem coverL475k17h17 : Covers false policyL475k17h17 17 17 :=
  chainL475k17h17_0

theorem rangeL475k17h17 : Section 475 487 17 17 :=
  section_of (N:=475) (M:=487) (k:=17) (H:=17) (p:=12439) (u:=105033) (P:=38527) coverL475k17h17 tollL475k17h17 gainL475k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
