module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 475 to 487, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL475k16h16 : Mid.Policy := ⟨475, 487, 36, 16, 11867, 103603, false⟩

private theorem gainL475k16h16 : WorstPoint.Gram.checkGain true 15 35741 475 13 = true := by
  decide +kernel

private theorem tollL475k16h16 : WorstPoint.crestToll policyL475k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL475k16h16_1 : entry false policyL475k16h16 16 16 254000 238852 4 6052006053 0 500000 = true := by
  decide +kernel

private theorem partL475k16h16_2 : entry false policyL475k16h16 16 16 238852 234573 4 6053965953 0 500000 = true := by
  decide +kernel

private theorem partL475k16h16_3 : entry false policyL475k16h16 16 16 234573 232096 4 5853948163 0 500000 = true := by
  decide +kernel

private theorem partL475k16h16_4 : entry false policyL475k16h16 16 16 232096 228415 4 6053938107 0 500000 = true := by
  decide +kernel

private theorem partL475k16h16_5 : entry false policyL475k16h16 16 16 228415 227072 4 6053922765 0 500000 = true := by
  decide +kernel

private theorem partL475k16h16_6 : entry false policyL475k16h16 16 16 227072 225775 4 5851916935 0 500000 = true := by
  decide +kernel

private theorem partL475k16h16_8 : entry false policyL475k16h16 16 16 225775 209809 4 5451911083 0 250000 = true := by
  decide +kernel

private theorem partL475k16h16_9 : entry false policyL475k16h16 16 16 209809 202082 4 5451842649 0 250000 = true := by
  decide +kernel

private theorem partL475k16h16_10 : entry false policyL475k16h16 16 16 202082 197937 4 5251808393 0 250000 = true := by
  decide +kernel

private theorem partL475k16h16_11 : entry false policyL475k16h16 16 16 197937 194015 4 5251789857 0 250000 = true := by
  decide +kernel

private theorem partL475k16h16_12 : entry false policyL475k16h16 16 16 194015 192153 4 5251772137 0 250000 = true := by
  decide +kernel

private theorem partL475k16h16_13 : entry false policyL475k16h16 16 16 192153 190728 4 5251763663 0 250000 = true := by
  decide +kernel

private theorem partL475k16h16_15 : entry false policyL475k16h16 16 16 190728 178500 4 5051756949 0 125000 = true := by
  decide +kernel

private theorem partL475k16h16_16 : entry false policyL475k16h16 16 16 178500 166571 4 4851699823 0 125000 = true := by
  decide +kernel

private theorem partL475k16h16_17 : entry false policyL475k16h16 16 16 166571 157637 4 4651642177 0 125000 = true := by
  decide +kernel

private theorem partL475k16h16_18 : entry false policyL475k16h16 16 16 157637 149916 4 4651597793 0 125000 = true := by
  decide +kernel

private theorem partL475k16h16_19 : entry false policyL475k16h16 16 16 149916 144497 4 4651558411 0 125000 = true := by
  decide +kernel

private theorem partL475k16h16_20 : entry false policyL475k16h16 16 16 144497 139939 4 4651530163 0 125000 = true := by
  decide +kernel

private theorem partL475k16h16_21 : entry false policyL475k16h16 16 16 139939 137159 4 4651505989 0 125000 = true := by
  decide +kernel

private theorem partL475k16h16_22 : entry false policyL475k16h16 16 16 137159 134480 4 4651491051 0 125000 = true := by
  decide +kernel

private theorem partL475k16h16_23 : entry false policyL475k16h16 16 16 134480 132791 4 4451476313 0 125000 = true := by
  decide +kernel

private theorem partL475k16h16_25 : entry false policyL475k16h16 16 16 132791 122239 4 4451467071 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_26 : entry false policyL475k16h16 16 16 122239 112569 4 4451407959 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_27 : entry false policyL475k16h16 16 16 112569 103821 4 4473351527 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_28 : entry false policyL475k16h16 16 16 103821 97485 5 4473298325 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_29 : entry false policyL475k16h16 16 16 97485 91546 5 4473258377 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_30 : entry false policyL475k16h16 16 16 91546 86298 5 4473219737 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_31 : entry false policyL475k16h16 16 16 86298 82232 5 4473184535 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_32 : entry false policyL475k16h16 16 16 82232 79130 5 4475156521 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_33 : entry false policyL475k16h16 16 16 79130 76928 5 4495134699 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_34 : entry false policyL475k16h16 16 16 76928 74960 5 4495118931 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_35 : entry false policyL475k16h16 16 16 74960 73634 5 4495104649 0 62500 = true := by
  decide +kernel

private theorem partL475k16h16_37 : entry false policyL475k16h16 16 16 73634 69205 4 739129829552 0 31250 = true := by
  decide +kernel

private theorem partL475k16h16_38 : entry false policyL475k16h16 16 16 69205 62645 4 757599814872 0 31250 = true := by
  decide +kernel

private theorem partL475k16h16_39 : entry false policyL475k16h16 16 16 62645 53108 4 785289791448 0 31250 = true := by
  decide +kernel

private theorem partL475k16h16_40 : entry false policyL475k16h16 16 16 53108 39374 4 826289753096 0 31250 = true := by
  decide +kernel

private theorem partL475k16h16_41 : entry false policyL475k16h16 16 16 39374 19483 4 886991685706 0 31250 = true := by
  decide +kernel

private theorem partL475k16h16_42 : entry false policyL475k16h16 16 16 19483 0 3 563328 0 31250 = true := by
  decide +kernel

private theorem chainL475k16h16_41 : ChainAt false policyL475k16h16 16 16 39374 0 31250 :=
  ChainAt.cons partL475k16h16_41 (ChainAt.endAt partL475k16h16_42)

private theorem partL475k16h16_43 : entry false policyL475k16h16 16 16 73634 68625 5 4495037423 31250 62500 = true := by
  decide +kernel

private theorem partL475k16h16_44 : entry false policyL475k16h16 16 16 68625 64289 4 641177631664 31250 62500 = true := by
  decide +kernel

private theorem partL475k16h16_45 : entry false policyL475k16h16 16 16 64289 58142 4 659121611228 31250 62500 = true := by
  decide +kernel

private theorem partL475k16h16_46 : entry false policyL475k16h16 16 16 58142 49507 4 684849579500 31250 62500 = true := by
  decide +kernel

private theorem partL475k16h16_47 : entry false policyL475k16h16 16 16 49507 37234 4 721591528022 31250 62500 = true := by
  decide +kernel

private theorem partL475k16h16_48 : entry false policyL475k16h16 16 16 37234 17329 4 658814 31250 62500 = true := by
  decide +kernel

private theorem partL475k16h16_49 : entry false policyL475k16h16 16 16 17329 0 2 244052 31250 62500 = true := by
  decide +kernel

private theorem chainL475k16h16_47 : ChainAt false policyL475k16h16 16 16 49507 31250 62500 :=
  ChainAt.cons partL475k16h16_47 (ChainAt.cons partL475k16h16_48 (ChainAt.endAt partL475k16h16_49))

private theorem chainL475k16h16_36 : ChainAt false policyL475k16h16 16 16 73634 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL475k16h16_37 (ChainAt.cons partL475k16h16_38 (ChainAt.cons partL475k16h16_39 (ChainAt.cons partL475k16h16_40 (chainL475k16h16_41))))) (ChainAt.cons partL475k16h16_43 (ChainAt.cons partL475k16h16_44 (ChainAt.cons partL475k16h16_45 (ChainAt.cons partL475k16h16_46 (chainL475k16h16_47)))))

private theorem chainL475k16h16_27 : ChainAt false policyL475k16h16 16 16 112569 0 62500 :=
  ChainAt.cons partL475k16h16_27 (ChainAt.cons partL475k16h16_28 (ChainAt.cons partL475k16h16_29 (ChainAt.cons partL475k16h16_30 (ChainAt.cons partL475k16h16_31 (ChainAt.cons partL475k16h16_32 (ChainAt.cons partL475k16h16_33 (ChainAt.cons partL475k16h16_34 (ChainAt.cons partL475k16h16_35 (chainL475k16h16_36)))))))))

private theorem partL475k16h16_50 : entry false policyL475k16h16 16 16 132791 115631 4 4653415389 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_51 : entry false policyL475k16h16 16 16 115631 103631 4 4673303315 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_52 : entry false policyL475k16h16 16 16 103631 95101 5 4673218059 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_53 : entry false policyL475k16h16 16 16 95101 87459 5 4875153327 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_54 : entry false policyL475k16h16 16 16 87459 81341 5 4875091417 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_55 : entry false policyL475k16h16 16 16 81341 76980 5 4875038801 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_56 : entry false policyL475k16h16 16 16 76980 73444 5 4894999365 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_57 : entry false policyL475k16h16 16 16 73444 70897 5 4894965997 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_58 : entry false policyL475k16h16 16 16 70897 69040 5 4894941107 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_59 : entry false policyL475k16h16 16 16 69040 67792 5 4894922465 62500 125000 = true := by
  decide +kernel

private theorem partL475k16h16_61 : entry false policyL475k16h16 16 16 67792 62506 5 4694909485 62500 93750 = true := by
  decide +kernel

private theorem partL475k16h16_62 : entry false policyL475k16h16 16 16 62506 57926 5 500921349058 62500 93750 = true := by
  decide +kernel

private theorem partL475k16h16_63 : entry false policyL475k16h16 16 16 57926 51597 5 519335314498 62500 93750 = true := by
  decide +kernel

private theorem partL475k16h16_64 : entry false policyL475k16h16 16 16 51597 42227 4 714104 62500 93750 = true := by
  decide +kernel

private theorem partL475k16h16_65 : entry false policyL475k16h16 16 16 42227 25649 4 567330 62500 93750 = true := by
  decide +kernel

private theorem chainL475k16h16_66 : ChainAt false policyL475k16h16 16 16 25649 62500 93750 :=
  ChainAt.close (by decide +kernel : min 93750 (Maple.exteriorCost 25649) < 62500)

private theorem partL475k16h16_67 : entry false policyL475k16h16 16 16 67792 61272 5 4894805531 93750 125000 = true := by
  decide +kernel

private theorem partL475k16h16_68 : entry false policyL475k16h16 16 16 61272 56090 5 4694712471 93750 125000 = true := by
  decide +kernel

private theorem partL475k16h16_69 : entry false policyL475k16h16 16 16 56090 47545 5 619814 93750 125000 = true := by
  decide +kernel

private theorem partL475k16h16_70 : entry false policyL475k16h16 16 16 47545 28391 5 445630852318 93750 125000 = true := by
  decide +kernel

private theorem chainL475k16h16_71 : ChainAt false policyL475k16h16 16 16 28391 93750 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 28391) < 93750)

private theorem chainL475k16h16_60 : ChainAt false policyL475k16h16 16 16 67792 62500 125000 :=
  ChainAt.split (mid:=93750) (ChainAt.cons partL475k16h16_61 (ChainAt.cons partL475k16h16_62 (ChainAt.cons partL475k16h16_63 (ChainAt.cons partL475k16h16_64 (ChainAt.cons partL475k16h16_65 (chainL475k16h16_66)))))) (ChainAt.cons partL475k16h16_67 (ChainAt.cons partL475k16h16_68 (ChainAt.cons partL475k16h16_69 (ChainAt.cons partL475k16h16_70 (chainL475k16h16_71)))))

private theorem chainL475k16h16_52 : ChainAt false policyL475k16h16 16 16 103631 62500 125000 :=
  ChainAt.cons partL475k16h16_52 (ChainAt.cons partL475k16h16_53 (ChainAt.cons partL475k16h16_54 (ChainAt.cons partL475k16h16_55 (ChainAt.cons partL475k16h16_56 (ChainAt.cons partL475k16h16_57 (ChainAt.cons partL475k16h16_58 (ChainAt.cons partL475k16h16_59 (chainL475k16h16_60))))))))

private theorem chainL475k16h16_24 : ChainAt false policyL475k16h16 16 16 132791 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL475k16h16_25 (ChainAt.cons partL475k16h16_26 (chainL475k16h16_27))) (ChainAt.cons partL475k16h16_50 (ChainAt.cons partL475k16h16_51 (chainL475k16h16_52)))

private theorem partL475k16h16_72 : entry false policyL475k16h16 16 16 190728 172779 4 5051714063 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_73 : entry false policyL475k16h16 16 16 172779 157369 4 4851611505 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_74 : entry false policyL475k16h16 16 16 157369 145332 4 4851516993 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_75 : entry false policyL475k16h16 16 16 145332 130103 4 4853437909 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_76 : entry false policyL475k16h16 16 16 130103 117753 4 4853329503 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_77 : entry false policyL475k16h16 16 16 117753 109519 4 4853232761 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_78 : entry false policyL475k16h16 16 16 109519 103426 4 5055162721 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_79 : entry false policyL475k16h16 16 16 103426 97712 5 4873106819 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_80 : entry false policyL475k16h16 16 16 97712 91030 5 5075051209 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_81 : entry false policyL475k16h16 16 16 91030 83492 5 4874980279 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_82 : entry false policyL475k16h16 16 16 83492 75357 5 5074891243 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_83 : entry false policyL475k16h16 16 16 75357 65983 5 4894777787 125000 250000 = true := by
  decide +kernel

private theorem partL475k16h16_84 : entry false policyL475k16h16 16 16 65983 55070 5 4896603741 125000 250000 = true := by
  decide +kernel

private theorem chainL475k16h16_85 : ChainAt false policyL475k16h16 16 16 55070 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55070) < 125000)

private theorem chainL475k16h16_84 : ChainAt false policyL475k16h16 16 16 65983 125000 250000 :=
  ChainAt.cons partL475k16h16_84 (chainL475k16h16_85)

private theorem chainL475k16h16_14 : ChainAt false policyL475k16h16 16 16 190728 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL475k16h16_15 (ChainAt.cons partL475k16h16_16 (ChainAt.cons partL475k16h16_17 (ChainAt.cons partL475k16h16_18 (ChainAt.cons partL475k16h16_19 (ChainAt.cons partL475k16h16_20 (ChainAt.cons partL475k16h16_21 (ChainAt.cons partL475k16h16_22 (ChainAt.cons partL475k16h16_23 (chainL475k16h16_24)))))))))) (ChainAt.cons partL475k16h16_72 (ChainAt.cons partL475k16h16_73 (ChainAt.cons partL475k16h16_74 (ChainAt.cons partL475k16h16_75 (ChainAt.cons partL475k16h16_76 (ChainAt.cons partL475k16h16_77 (ChainAt.cons partL475k16h16_78 (ChainAt.cons partL475k16h16_79 (ChainAt.cons partL475k16h16_80 (ChainAt.cons partL475k16h16_81 (ChainAt.cons partL475k16h16_82 (ChainAt.cons partL475k16h16_83 (chainL475k16h16_84)))))))))))))

private theorem chainL475k16h16_13 : ChainAt false policyL475k16h16 16 16 192153 0 250000 :=
  ChainAt.cons partL475k16h16_13 (chainL475k16h16_14)

private theorem partL475k16h16_86 : entry false policyL475k16h16 16 16 225775 203310 4 1869699 250000 500000 = true := by
  decide +kernel

private theorem partL475k16h16_87 : entry false policyL475k16h16 16 16 203310 186467 4 5651736605 250000 500000 = true := by
  decide +kernel

private theorem partL475k16h16_88 : entry false policyL475k16h16 16 16 186467 176729 4 5453621071 250000 500000 = true := by
  decide +kernel

private theorem partL475k16h16_89 : entry false policyL475k16h16 16 16 176729 157979 4 5253548359 250000 500000 = true := by
  decide +kernel

private theorem partL475k16h16_90 : entry false policyL475k16h16 16 16 157979 141474 4 1386855 250000 500000 = true := by
  decide +kernel

private theorem partL475k16h16_91 : entry false policyL475k16h16 16 16 141474 124399 4 1221649 250000 500000 = true := by
  decide +kernel

private theorem partL475k16h16_92 : entry false policyL475k16h16 16 16 124399 106607 4 995291 250000 500000 = true := by
  decide +kernel

private theorem chainL475k16h16_93 : ChainAt false policyL475k16h16 16 16 106607 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 106607) < 250000)

private theorem chainL475k16h16_91 : ChainAt false policyL475k16h16 16 16 141474 250000 500000 :=
  ChainAt.cons partL475k16h16_91 (ChainAt.cons partL475k16h16_92 (chainL475k16h16_93))

private theorem chainL475k16h16_7 : ChainAt false policyL475k16h16 16 16 225775 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL475k16h16_8 (ChainAt.cons partL475k16h16_9 (ChainAt.cons partL475k16h16_10 (ChainAt.cons partL475k16h16_11 (ChainAt.cons partL475k16h16_12 (chainL475k16h16_13)))))) (ChainAt.cons partL475k16h16_86 (ChainAt.cons partL475k16h16_87 (ChainAt.cons partL475k16h16_88 (ChainAt.cons partL475k16h16_89 (ChainAt.cons partL475k16h16_90 (chainL475k16h16_91))))))

private theorem partL475k16h16_94 : entry false policyL475k16h16 16 16 254000 219124 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL475k16h16_95 : entry false policyL475k16h16 16 16 219124 179198 4 1716327 500000 1000000 = true := by
  decide +kernel

private theorem chainL475k16h16_96 : ChainAt false policyL475k16h16 16 16 179198 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 179198) < 500000)

private theorem chainL475k16h16_0 : ChainAt false policyL475k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL475k16h16_1 (ChainAt.cons partL475k16h16_2 (ChainAt.cons partL475k16h16_3 (ChainAt.cons partL475k16h16_4 (ChainAt.cons partL475k16h16_5 (ChainAt.cons partL475k16h16_6 (chainL475k16h16_7))))))) (ChainAt.cons partL475k16h16_94 (ChainAt.cons partL475k16h16_95 (chainL475k16h16_96)))

private theorem coverL475k16h16 : Covers false policyL475k16h16 16 16 :=
  chainL475k16h16_0

theorem rangeL475k16h16 : Section 475 487 16 16 :=
  section_of (N:=475) (M:=487) (k:=16) (H:=16) (p:=11867) (u:=103603) (P:=35741) coverL475k16h16 tollL475k16h16 gainL475k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
