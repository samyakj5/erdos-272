module

public import Conjectures.Erdos272.RiseChain

/-! Refined column bounds for boards 632 to 660, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW632k15h15 : Mid.Policy := ⟨632, 660, 8, 5, 9185, 96059, false⟩

private theorem gainW632k15h15 : WorstPoint.Gram.checkGain false 15 31757 632 29 = true := by
  decide +kernel

private theorem tollW632k15h15 : WorstPoint.hitToll policyW632k15h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW632k15h15_0 : entry false policyW632k15h15 15 15 254000 146299 3 999 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_1 : entry false policyW632k15h15 15 15 146299 121632 3 1533165 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_2 : entry false policyW632k15h15 15 15 121632 103727 3 1398233 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_3 : entry false policyW632k15h15 15 15 103727 90983 3 1291469 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_4 : entry false policyW632k15h15 15 15 90983 82769 4 1209737 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_5 : entry false policyW632k15h15 15 15 82769 76415 4 1153987 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_6 : entry false policyW632k15h15 15 15 76415 71132 4 1108933 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_7 : entry false policyW632k15h15 15 15 71132 66681 4 1070025 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_8 : entry false policyW632k15h15 15 15 66681 62947 4 1036109 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_9 : entry false policyW632k15h15 15 15 62947 59747 4 1006771 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_10 : entry false policyW632k15h15 15 15 59747 57173 4 980929 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_11 : entry false policyW632k15h15 15 15 57173 55097 4 959637 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_12 : entry false policyW632k15h15 15 15 55097 53355 4 942113 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_13 : entry false policyW632k15h15 15 15 53355 51981 4 927151 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_14 : entry false policyW632k15h15 15 15 51981 50871 4 915175 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_15 : entry false policyW632k15h15 15 15 50871 49896 4 905387 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_16 : entry false policyW632k15h15 15 15 49896 49068 4 896699 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_17 : entry false policyW632k15h15 15 15 49068 48393 4 889253 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_18 : entry false policyW632k15h15 15 15 48393 47866 4 883139 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_19 : entry false policyW632k15h15 15 15 47866 47466 4 878333 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_20 : entry false policyW632k15h15 15 15 47466 47022 4 874669 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_21 : entry false policyW632k15h15 15 15 47022 46681 4 870585 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_22 : entry false policyW632k15h15 15 15 46681 46418 4 867433 0 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_24 : entry false policyW632k15h15 15 15 46418 43019 4 864995 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_25 : entry false policyW632k15h15 15 15 43019 40506 4 832843 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_26 : entry false policyW632k15h15 15 15 40506 38774 4 808247 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_27 : entry false policyW632k15h15 15 15 38774 37461 4 790847 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_28 : entry false policyW632k15h15 15 15 37461 36571 4 777395 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_29 : entry false policyW632k15h15 15 15 36571 35895 4 768143 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_30 : entry false policyW632k15h15 15 15 35895 35399 4 761041 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_31 : entry false policyW632k15h15 15 15 35399 35061 4 755787 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_32 : entry false policyW632k15h15 15 15 35061 34823 4 752185 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_33 : entry false policyW632k15h15 15 15 34823 34488 4 749639 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_34 : entry false policyW632k15h15 15 15 34488 34261 4 746039 0 48800 = true := by
  decide +kernel

private theorem partW632k15h15_36 : entry false policyW632k15h15 15 15 34261 32503 4 743591 0 24400 = true := by
  decide +kernel

private theorem partW632k15h15_37 : entry false policyW632k15h15 15 15 32503 31227 4 724345 0 24400 = true := by
  decide +kernel

private theorem partW632k15h15_38 : entry false policyW632k15h15 15 15 31227 30339 4 710049 0 24400 = true := by
  decide +kernel

private theorem partW632k15h15_39 : entry false policyW632k15h15 15 15 30339 29673 4 699925 0 24400 = true := by
  decide +kernel

private theorem partW632k15h15_40 : entry false policyW632k15h15 15 15 29673 29176 4 692237 0 24400 = true := by
  decide +kernel

private theorem partW632k15h15_41 : entry false policyW632k15h15 15 15 29176 28819 4 686441 0 24400 = true := by
  decide +kernel

private theorem partW632k15h15_42 : entry false policyW632k15h15 15 15 28819 28521 4 682249 0 24400 = true := by
  decide +kernel

private theorem partW632k15h15_44 : entry false policyW632k15h15 15 15 28521 27515 4 678729 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_45 : entry false policyW632k15h15 15 15 27515 26779 4 666707 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_46 : entry false policyW632k15h15 15 15 26779 26234 4 657773 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_47 : entry false policyW632k15h15 15 15 26234 25812 4 651079 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_48 : entry false policyW632k15h15 15 15 25812 25501 4 645847 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_49 : entry false policyW632k15h15 15 15 25501 25247 4 641963 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_50 : entry false policyW632k15h15 15 15 25247 24923 4 638774 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_51 : entry false policyW632k15h15 15 15 24923 24064 4 634682 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_52 : entry false policyW632k15h15 15 15 24064 21867 4 623704 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_53 : entry false policyW632k15h15 15 15 21867 16161 4 594700 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_54 : entry false policyW632k15h15 15 15 16161 414 3 511704 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_55 : entry false policyW632k15h15 15 15 414 0 2 84588 0 12200 = true := by
  decide +kernel

private theorem partW632k15h15_56 : entry false policyW632k15h15 15 15 28521 27150 4 627045 12200 24400 = true := by
  decide +kernel

private theorem partW632k15h15_57 : entry false policyW632k15h15 15 15 27150 26101 4 608459 12200 24400 = true := by
  decide +kernel

private theorem partW632k15h15_58 : entry false policyW632k15h15 15 15 26101 24508 4 593826 12200 24400 = true := by
  decide +kernel

private theorem partW632k15h15_59 : entry false policyW632k15h15 15 15 24508 20305 4 570854 12200 24400 = true := by
  decide +kernel

private theorem partW632k15h15_60 : entry false policyW632k15h15 15 15 20305 9033 4 504964 12200 24400 = true := by
  decide +kernel

private theorem partW632k15h15_61 : entry false policyW632k15h15 15 15 9033 0 2 245600 12200 24400 = true := by
  decide +kernel

private theorem chainW632k15h15_43 : ChainAt false policyW632k15h15 15 15 28521 0 24400 :=
  ChainAt.split (mid:=12200) (ChainAt.cons partW632k15h15_44 (ChainAt.cons partW632k15h15_45 (ChainAt.cons partW632k15h15_46 (ChainAt.cons partW632k15h15_47 (ChainAt.cons partW632k15h15_48 (ChainAt.cons partW632k15h15_49 (ChainAt.cons partW632k15h15_50 (ChainAt.cons partW632k15h15_51 (ChainAt.cons partW632k15h15_52 (ChainAt.cons partW632k15h15_53 (ChainAt.cons partW632k15h15_54 (ChainAt.endAt partW632k15h15_55)))))))))))) (ChainAt.cons partW632k15h15_56 (ChainAt.cons partW632k15h15_57 (ChainAt.cons partW632k15h15_58 (ChainAt.cons partW632k15h15_59 (ChainAt.cons partW632k15h15_60 (ChainAt.endAt partW632k15h15_61))))))

private theorem chainW632k15h15_41 : ChainAt false policyW632k15h15 15 15 29176 0 24400 :=
  ChainAt.cons partW632k15h15_41 (ChainAt.cons partW632k15h15_42 (chainW632k15h15_43))

private theorem partW632k15h15_62 : entry false policyW632k15h15 15 15 34261 31814 4 648121 24400 48800 = true := by
  decide +kernel

private theorem partW632k15h15_63 : entry false policyW632k15h15 15 15 31814 29896 4 614323 24400 48800 = true := by
  decide +kernel

private theorem partW632k15h15_64 : entry false policyW632k15h15 15 15 29896 28366 4 586341 24400 48800 = true := by
  decide +kernel

private theorem partW632k15h15_65 : entry false policyW632k15h15 15 15 28366 27132 4 562921 24400 48800 = true := by
  decide +kernel

private theorem partW632k15h15_66 : entry false policyW632k15h15 15 15 27132 25022 4 543218 24400 48800 = true := by
  decide +kernel

private theorem partW632k15h15_67 : entry false policyW632k15h15 15 15 25022 19346 4 507560 24400 48800 = true := by
  decide +kernel

private theorem partW632k15h15_68 : entry false policyW632k15h15 15 15 19346 2602 3 393640 24400 48800 = true := by
  decide +kernel

private theorem chainW632k15h15_69 : ChainAt false policyW632k15h15 15 15 2602 24400 48800 :=
  ChainAt.close (by decide +kernel : min 48800 (Maple.exteriorCost 2602) < 24400)

private theorem chainW632k15h15_67 : ChainAt false policyW632k15h15 15 15 25022 24400 48800 :=
  ChainAt.cons partW632k15h15_67 (ChainAt.cons partW632k15h15_68 (chainW632k15h15_69))

private theorem chainW632k15h15_35 : ChainAt false policyW632k15h15 15 15 34261 0 48800 :=
  ChainAt.split (mid:=24400) (ChainAt.cons partW632k15h15_36 (ChainAt.cons partW632k15h15_37 (ChainAt.cons partW632k15h15_38 (ChainAt.cons partW632k15h15_39 (ChainAt.cons partW632k15h15_40 (chainW632k15h15_41)))))) (ChainAt.cons partW632k15h15_62 (ChainAt.cons partW632k15h15_63 (ChainAt.cons partW632k15h15_64 (ChainAt.cons partW632k15h15_65 (ChainAt.cons partW632k15h15_66 (chainW632k15h15_67))))))

private theorem chainW632k15h15_27 : ChainAt false policyW632k15h15 15 15 38774 0 48800 :=
  ChainAt.cons partW632k15h15_27 (ChainAt.cons partW632k15h15_28 (ChainAt.cons partW632k15h15_29 (ChainAt.cons partW632k15h15_30 (ChainAt.cons partW632k15h15_31 (ChainAt.cons partW632k15h15_32 (ChainAt.cons partW632k15h15_33 (ChainAt.cons partW632k15h15_34 (chainW632k15h15_35))))))))

private theorem partW632k15h15_70 : entry false policyW632k15h15 15 15 46418 41762 4 702311 48800 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_71 : entry false policyW632k15h15 15 15 41762 37233 4 636823 48800 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_72 : entry false policyW632k15h15 15 15 37233 32567 4 564325 48800 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_73 : entry false policyW632k15h15 15 15 32567 27346 4 475231 48800 1000000 = true := by
  decide +kernel

private theorem partW632k15h15_74 : entry false policyW632k15h15 15 15 27346 16483 4 338838 48800 1000000 = true := by
  decide +kernel

private theorem chainW632k15h15_75 : ChainAt false policyW632k15h15 15 15 16483 48800 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 16483) < 48800)

private theorem chainW632k15h15_73 : ChainAt false policyW632k15h15 15 15 32567 48800 1000000 :=
  ChainAt.cons partW632k15h15_73 (ChainAt.cons partW632k15h15_74 (chainW632k15h15_75))

private theorem chainW632k15h15_23 : ChainAt false policyW632k15h15 15 15 46418 0 1000000 :=
  ChainAt.split (mid:=48800) (ChainAt.cons partW632k15h15_24 (ChainAt.cons partW632k15h15_25 (ChainAt.cons partW632k15h15_26 (chainW632k15h15_27)))) (ChainAt.cons partW632k15h15_70 (ChainAt.cons partW632k15h15_71 (ChainAt.cons partW632k15h15_72 (chainW632k15h15_73))))

private theorem chainW632k15h15_13 : ChainAt false policyW632k15h15 15 15 53355 0 1000000 :=
  ChainAt.cons partW632k15h15_13 (ChainAt.cons partW632k15h15_14 (ChainAt.cons partW632k15h15_15 (ChainAt.cons partW632k15h15_16 (ChainAt.cons partW632k15h15_17 (ChainAt.cons partW632k15h15_18 (ChainAt.cons partW632k15h15_19 (ChainAt.cons partW632k15h15_20 (ChainAt.cons partW632k15h15_21 (ChainAt.cons partW632k15h15_22 (chainW632k15h15_23))))))))))

private theorem coverW632k15h15 : Covers false policyW632k15h15 15 15 :=
  ChainAt.cons partW632k15h15_0 (ChainAt.cons partW632k15h15_1 (ChainAt.cons partW632k15h15_2 (ChainAt.cons partW632k15h15_3 (ChainAt.cons partW632k15h15_4 (ChainAt.cons partW632k15h15_5 (ChainAt.cons partW632k15h15_6 (ChainAt.cons partW632k15h15_7 (ChainAt.cons partW632k15h15_8 (ChainAt.cons partW632k15h15_9 (ChainAt.cons partW632k15h15_10 (ChainAt.cons partW632k15h15_11 (ChainAt.cons partW632k15h15_12 (chainW632k15h15_13)))))))))))))

theorem rangeW632k15h15 : Section false 632 660 15 15 :=
  section_of (p:=9185) (u:=96059) (P:=31757) coverW632k15h15 tollW632k15h15 gainW632k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseCheck
