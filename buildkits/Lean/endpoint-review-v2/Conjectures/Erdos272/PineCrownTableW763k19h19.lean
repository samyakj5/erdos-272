module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 763 to 769, witness sizes 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW763k19h19 : Mid.Policy := ⟨763, 769, 8, 5, 8686, 97978, false⟩

private theorem gainW763k19h19 : WorstPoint.Gram.checkGain false 19 42047 763 7 = true := by
  decide +kernel

private theorem tollW763k19h19 : WorstPoint.hitToll policyW763k19h19 19 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW763k19h19_0 : entry false policyW763k19h19 19 19 254000 135622 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_1 : entry false policyW763k19h19 19 19 135622 114831 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_2 : entry false policyW763k19h19 19 19 114831 98331 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_3 : entry false policyW763k19h19 19 19 98331 88467 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_4 : entry false policyW763k19h19 19 19 88467 82346 5 1999 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_5 : entry false policyW763k19h19 19 19 82346 76939 5 1291289 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_6 : entry false policyW763k19h19 19 19 76939 72842 5 1156243 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_7 : entry false policyW763k19h19 19 19 72842 70086 5 1102001 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_8 : entry false policyW763k19h19 19 19 70086 67981 5 1071833 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_9 : entry false policyW763k19h19 19 19 67981 66590 5 1050975 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_10 : entry false policyW763k19h19 19 19 66590 65629 5 1038007 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_11 : entry false policyW763k19h19 19 19 65629 64980 5 1029375 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_12 : entry false policyW763k19h19 19 19 64980 64543 5 1023683 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_13 : entry false policyW763k19h19 19 19 64543 64270 5 1019907 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_14 : entry false policyW763k19h19 19 19 64270 64029 5 1017573 0 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_16 : entry false policyW763k19h19 19 19 64029 60304 5 1015525 0 68757 = true := by
  decide +kernel

private theorem partW763k19h19_17 : entry false policyW763k19h19 19 19 60304 58055 5 985077 0 68757 = true := by
  decide +kernel

private theorem partW763k19h19_18 : entry false policyW763k19h19 19 19 58055 56718 5 966587 0 68757 = true := by
  decide +kernel

private theorem partW763k19h19_19 : entry false policyW763k19h19 19 19 56718 55992 5 955423 0 68757 = true := by
  decide +kernel

private theorem partW763k19h19_20 : entry false policyW763k19h19 19 19 55992 55599 5 949307 0 68757 = true := by
  decide +kernel

private theorem partW763k19h19_22 : entry false policyW763k19h19 19 19 55599 53511 5 945979 0 34378 = true := by
  decide +kernel

private theorem partW763k19h19_23 : entry false policyW763k19h19 19 19 53511 51946 5 928098 0 34378 = true := by
  decide +kernel

private theorem partW763k19h19_24 : entry false policyW763k19h19 19 19 51946 49273 5 914468 0 34378 = true := by
  decide +kernel

private theorem partW763k19h19_25 : entry false policyW763k19h19 19 19 49273 44642 5 890702 0 34378 = true := by
  decide +kernel

private theorem partW763k19h19_26 : entry false policyW763k19h19 19 19 44642 36713 5 847948 0 34378 = true := by
  decide +kernel

private theorem partW763k19h19_27 : entry false policyW763k19h19 19 19 36713 22034 4 769226 0 34378 = true := by
  decide +kernel

private theorem partW763k19h19_28 : entry false policyW763k19h19 19 19 22034 0 3 596556 0 34378 = true := by
  decide +kernel

private theorem chainW763k19h19_27 : ChainAt false policyW763k19h19 19 19 36713 0 34378 :=
  ChainAt.cons partW763k19h19_27 (ChainAt.endAt partW763k19h19_28)

private theorem partW763k19h19_29 : entry false policyW763k19h19 19 19 55599 54760 5 945979 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_30 : entry false policyW763k19h19 19 19 54760 54206 5 938837 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_31 : entry false policyW763k19h19 19 19 54206 53869 5 934089 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_32 : entry false policyW763k19h19 19 19 53869 53595 5 931189 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_33 : entry false policyW763k19h19 19 19 53595 53194 5 928824 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_34 : entry false policyW763k19h19 19 19 53194 52495 5 925354 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_35 : entry false policyW763k19h19 19 19 52495 51331 5 919272 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_36 : entry false policyW763k19h19 19 19 51331 49305 5 909054 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_37 : entry false policyW763k19h19 19 19 49305 45701 5 890990 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_38 : entry false policyW763k19h19 19 19 45701 39522 5 857912 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_39 : entry false policyW763k19h19 19 19 39522 28286 4 798006 34378 68757 = true := by
  decide +kernel

private theorem partW763k19h19_40 : entry false policyW763k19h19 19 19 28286 5607 4 675538 34378 68757 = true := by
  decide +kernel

private theorem chainW763k19h19_41 : ChainAt false policyW763k19h19 19 19 5607 34378 68757 :=
  ChainAt.close (by decide +kernel : min 68757 (Maple.exteriorCost 5607) < 34378)

private theorem chainW763k19h19_34 : ChainAt false policyW763k19h19 19 19 53194 34378 68757 :=
  ChainAt.cons partW763k19h19_34 (ChainAt.cons partW763k19h19_35 (ChainAt.cons partW763k19h19_36 (ChainAt.cons partW763k19h19_37 (ChainAt.cons partW763k19h19_38 (ChainAt.cons partW763k19h19_39 (ChainAt.cons partW763k19h19_40 (chainW763k19h19_41)))))))

private theorem chainW763k19h19_21 : ChainAt false policyW763k19h19 19 19 55599 0 68757 :=
  ChainAt.split (mid:=34378) (ChainAt.cons partW763k19h19_22 (ChainAt.cons partW763k19h19_23 (ChainAt.cons partW763k19h19_24 (ChainAt.cons partW763k19h19_25 (ChainAt.cons partW763k19h19_26 (chainW763k19h19_27)))))) (ChainAt.cons partW763k19h19_29 (ChainAt.cons partW763k19h19_30 (ChainAt.cons partW763k19h19_31 (ChainAt.cons partW763k19h19_32 (ChainAt.cons partW763k19h19_33 (chainW763k19h19_34))))))

private theorem partW763k19h19_42 : entry false policyW763k19h19 19 19 64029 62472 5 1015525 68757 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_43 : entry false policyW763k19h19 19 19 62472 61125 5 1002611 68757 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_44 : entry false policyW763k19h19 19 19 61125 60207 5 991741 68757 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_45 : entry false policyW763k19h19 19 19 60207 59489 5 984287 68757 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_46 : entry false policyW763k19h19 19 19 59489 58959 5 978417 68757 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_47 : entry false policyW763k19h19 19 19 58959 58584 5 974061 68757 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_48 : entry false policyW763k19h19 19 19 58584 58292 5 970967 68757 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_49 : entry false policyW763k19h19 19 19 58292 57997 5 968551 68757 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_51 : entry false policyW763k19h19 19 19 57997 56293 5 966105 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_52 : entry false policyW763k19h19 19 19 56293 55270 5 951847 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_53 : entry false policyW763k19h19 19 19 55270 54589 5 943185 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_54 : entry false policyW763k19h19 19 19 54589 54047 5 937373 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_55 : entry false policyW763k19h19 19 19 54047 53705 5 932723 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_56 : entry false policyW763k19h19 19 19 53705 53392 5 929775 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_57 : entry false policyW763k19h19 19 19 53392 52869 5 927070 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_58 : entry false policyW763k19h19 19 19 52869 51933 5 922532 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_59 : entry false policyW763k19h19 19 19 51933 50311 5 914354 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_60 : entry false policyW763k19h19 19 19 50311 47387 5 900006 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_61 : entry false policyW763k19h19 19 19 47387 42041 5 873544 68757 96197 = true := by
  decide +kernel

private theorem partW763k19h19_62 : entry false policyW763k19h19 19 19 42041 31369 5 822958 68757 96197 = true := by
  decide +kernel

private theorem chainW763k19h19_63 : ChainAt false policyW763k19h19 19 19 31369 68757 96197 :=
  ChainAt.close (by decide +kernel : min 96197 (Maple.exteriorCost 31369) < 68757)

private theorem chainW763k19h19_53 : ChainAt false policyW763k19h19 19 19 55270 68757 96197 :=
  ChainAt.cons partW763k19h19_53 (ChainAt.cons partW763k19h19_54 (ChainAt.cons partW763k19h19_55 (ChainAt.cons partW763k19h19_56 (ChainAt.cons partW763k19h19_57 (ChainAt.cons partW763k19h19_58 (ChainAt.cons partW763k19h19_59 (ChainAt.cons partW763k19h19_60 (ChainAt.cons partW763k19h19_61 (ChainAt.cons partW763k19h19_62 (chainW763k19h19_63))))))))))

private theorem partW763k19h19_64 : entry false policyW763k19h19 19 19 57997 55778 5 966105 96197 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_65 : entry false policyW763k19h19 19 19 55778 53886 5 947497 96197 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_66 : entry false policyW763k19h19 19 19 53886 51692 5 931337 96197 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_67 : entry false policyW763k19h19 19 19 51692 47745 5 912236 96197 1000000 = true := by
  decide +kernel

private theorem partW763k19h19_68 : entry false policyW763k19h19 19 19 47745 38745 5 876826 96197 1000000 = true := by
  decide +kernel

private theorem chainW763k19h19_69 : ChainAt false policyW763k19h19 19 19 38745 96197 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 38745) < 96197)

private theorem chainW763k19h19_66 : ChainAt false policyW763k19h19 19 19 53886 96197 1000000 :=
  ChainAt.cons partW763k19h19_66 (ChainAt.cons partW763k19h19_67 (ChainAt.cons partW763k19h19_68 (chainW763k19h19_69)))

private theorem chainW763k19h19_50 : ChainAt false policyW763k19h19 19 19 57997 68757 1000000 :=
  ChainAt.split (mid:=96197) (ChainAt.cons partW763k19h19_51 (ChainAt.cons partW763k19h19_52 (chainW763k19h19_53))) (ChainAt.cons partW763k19h19_64 (ChainAt.cons partW763k19h19_65 (chainW763k19h19_66)))

private theorem chainW763k19h19_15 : ChainAt false policyW763k19h19 19 19 64029 0 1000000 :=
  ChainAt.split (mid:=68757) (ChainAt.cons partW763k19h19_16 (ChainAt.cons partW763k19h19_17 (ChainAt.cons partW763k19h19_18 (ChainAt.cons partW763k19h19_19 (ChainAt.cons partW763k19h19_20 (chainW763k19h19_21)))))) (ChainAt.cons partW763k19h19_42 (ChainAt.cons partW763k19h19_43 (ChainAt.cons partW763k19h19_44 (ChainAt.cons partW763k19h19_45 (ChainAt.cons partW763k19h19_46 (ChainAt.cons partW763k19h19_47 (ChainAt.cons partW763k19h19_48 (ChainAt.cons partW763k19h19_49 (chainW763k19h19_50)))))))))

private theorem chainW763k19h19_13 : ChainAt false policyW763k19h19 19 19 64543 0 1000000 :=
  ChainAt.cons partW763k19h19_13 (ChainAt.cons partW763k19h19_14 (chainW763k19h19_15))

private theorem coverW763k19h19 : Covers false policyW763k19h19 19 19 :=
  ChainAt.cons partW763k19h19_0 (ChainAt.cons partW763k19h19_1 (ChainAt.cons partW763k19h19_2 (ChainAt.cons partW763k19h19_3 (ChainAt.cons partW763k19h19_4 (ChainAt.cons partW763k19h19_5 (ChainAt.cons partW763k19h19_6 (ChainAt.cons partW763k19h19_7 (ChainAt.cons partW763k19h19_8 (ChainAt.cons partW763k19h19_9 (ChainAt.cons partW763k19h19_10 (ChainAt.cons partW763k19h19_11 (ChainAt.cons partW763k19h19_12 (chainW763k19h19_13)))))))))))))

theorem rangeW763k19h19 : Section false 763 769 19 19 :=
  section_of (p:=8686) (u:=97978) (P:=42047) coverW763k19h19 tollW763k19h19 gainW763k19h19
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
