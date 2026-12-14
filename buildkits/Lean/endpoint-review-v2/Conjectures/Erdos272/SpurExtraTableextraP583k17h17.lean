module

public import Conjectures.Erdos272.SpurExtraForceChain

/-! Refined column bounds for boards 583 to 589, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
open Conjectures.Erdos272.ShortBound.SpurForceCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraP583k17h17 : Mid.Policy := ⟨583, 589, 29, 17, 10041, 98750, false⟩

private theorem gainextraP583k17h17 : WorstPoint.Gram.checkGain false 17 35241 583 7 = true := by
  decide +kernel

private theorem tollextraP583k17h17 : WorstPoint.crestToll policyextraP583k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraP583k17h17_0 : entry false policyextraP583k17h17 17 17 254000 164618 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_1 : entry false policyextraP583k17h17 17 17 164618 140611 4 1626927 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_2 : entry false policyextraP583k17h17 17 17 140611 128074 4 1503927 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_3 : entry false policyextraP583k17h17 17 17 128074 121274 4 1435499 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_4 : entry false policyextraP583k17h17 17 17 121274 110792 4 1396979 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_5 : entry false policyextraP583k17h17 17 17 110792 101887 4 1335419 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_6 : entry false policyextraP583k17h17 17 17 101887 95922 4 1280791 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_7 : entry false policyextraP583k17h17 17 17 95922 91956 4 1242853 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_8 : entry false policyextraP583k17h17 17 17 91956 89321 4 1216971 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_9 : entry false policyextraP583k17h17 17 17 89321 87573 4 1199467 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_10 : entry false policyextraP583k17h17 17 17 87573 86539 4 1187711 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_11 : entry false policyextraP583k17h17 17 17 86539 85969 4 1180703 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_12 : entry false policyextraP583k17h17 17 17 85969 85526 4 1176821 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_13 : entry false policyextraP583k17h17 17 17 85526 85283 4 1173795 0 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_15 : entry false policyextraP583k17h17 17 17 85283 80070 4 1172133 0 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_16 : entry false policyextraP583k17h17 17 17 80070 77508 4 1135867 0 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_17 : entry false policyextraP583k17h17 17 17 77508 76060 5 1117613 0 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_18 : entry false policyextraP583k17h17 17 17 76060 75154 5 1107161 0 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_19 : entry false policyextraP583k17h17 17 17 75154 74657 5 1100571 0 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_20 : entry false policyextraP583k17h17 17 17 74657 74114 5 1096939 0 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_21 : entry false policyextraP583k17h17 17 17 74114 73839 5 1092957 0 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_23 : entry false policyextraP583k17h17 17 17 73839 70719 5 1090935 0 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_24 : entry false policyextraP583k17h17 17 17 70719 68727 5 1067723 0 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_25 : entry false policyextraP583k17h17 17 17 68727 67427 5 1052635 0 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_26 : entry false policyextraP583k17h17 17 17 67427 66580 5 1042671 0 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_27 : entry false policyextraP583k17h17 17 17 66580 65983 5 1036127 0 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_28 : entry false policyextraP583k17h17 17 17 65983 65572 5 1031489 0 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_29 : entry false policyextraP583k17h17 17 17 65572 65339 5 1028283 0 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_31 : entry false policyextraP583k17h17 17 17 65339 61317 4 804995831454 0 23536 = true := by
  decide +kernel

private theorem partextraP583k17h17_32 : entry false policyextraP583k17h17 17 17 61317 55297 4 822361816852 0 23536 = true := by
  decide +kernel

private theorem partextraP583k17h17_33 : entry false policyextraP583k17h17 17 17 55297 46221 4 848661793274 0 23536 = true := by
  decide +kernel

private theorem partextraP583k17h17_34 : entry false policyextraP583k17h17 17 17 46221 32530 4 889047753010 0 23536 = true := by
  decide +kernel

private theorem partextraP583k17h17_35 : entry false policyextraP583k17h17 17 17 32530 11444 4 951769677212 0 23536 = true := by
  decide +kernel

private theorem partextraP583k17h17_36 : entry false policyextraP583k17h17 17 17 11444 0 2 431908 0 23536 = true := by
  decide +kernel

private theorem partextraP583k17h17_37 : entry false policyextraP583k17h17 17 17 65339 63403 4 714673692758 23536 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_38 : entry false policyextraP583k17h17 17 17 63403 60627 4 722889684112 23536 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_39 : entry false policyextraP583k17h17 17 17 60627 56507 4 734733671220 23536 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_40 : entry false policyextraP583k17h17 17 17 56507 50396 4 752451650896 23536 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_41 : entry false policyextraP583k17h17 17 17 50396 41271 4 779047617688 23536 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_42 : entry false policyextraP583k17h17 17 17 41271 27525 4 819499559240 23536 47073 = true := by
  decide +kernel

private theorem partextraP583k17h17_43 : entry false policyextraP583k17h17 17 17 27525 2951 4 555382 23536 47073 = true := by
  decide +kernel

private theorem chainextraP583k17h17_44 : ChainAt false policyextraP583k17h17 17 17 2951 23536 47073 :=
  ChainAt.close (by decide +kernel : min 47073 (Maple.exteriorCost 2951) < 23536)

private theorem chainextraP583k17h17_30 : ChainAt false policyextraP583k17h17 17 17 65339 0 47073 :=
  ChainAt.split (mid:=23536) (ChainAt.cons partextraP583k17h17_31 (ChainAt.cons partextraP583k17h17_32 (ChainAt.cons partextraP583k17h17_33 (ChainAt.cons partextraP583k17h17_34 (ChainAt.cons partextraP583k17h17_35 (ChainAt.endAt partextraP583k17h17_36)))))) (ChainAt.cons partextraP583k17h17_37 (ChainAt.cons partextraP583k17h17_38 (ChainAt.cons partextraP583k17h17_39 (ChainAt.cons partextraP583k17h17_40 (ChainAt.cons partextraP583k17h17_41 (ChainAt.cons partextraP583k17h17_42 (ChainAt.cons partextraP583k17h17_43 (chainextraP583k17h17_44))))))))

private theorem chainextraP583k17h17_27 : ChainAt false policyextraP583k17h17 17 17 66580 0 47073 :=
  ChainAt.cons partextraP583k17h17_27 (ChainAt.cons partextraP583k17h17_28 (ChainAt.cons partextraP583k17h17_29 (chainextraP583k17h17_30)))

private theorem partextraP583k17h17_45 : entry false policyextraP583k17h17 17 17 73839 71194 5 1000203 47073 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_46 : entry false policyextraP583k17h17 17 17 71194 69495 5 976433 47073 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_47 : entry false policyextraP583k17h17 17 17 69495 68264 5 960817 47073 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_48 : entry false policyextraP583k17h17 17 17 68264 67390 5 949325 47073 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_49 : entry false policyextraP583k17h17 17 17 67390 66780 5 941071 47073 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_50 : entry false policyextraP583k17h17 17 17 66780 66399 5 935261 47073 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_51 : entry false policyextraP583k17h17 17 17 66399 66073 5 931613 47073 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_52 : entry false policyextraP583k17h17 17 17 66073 65773 5 928477 47073 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_54 : entry false policyextraP583k17h17 17 17 65773 64011 5 925583 47073 70610 = true := by
  decide +kernel

private theorem partextraP583k17h17_55 : entry false policyextraP583k17h17 17 17 64011 62886 5 908367 47073 70610 = true := by
  decide +kernel

private theorem partextraP583k17h17_56 : entry false policyextraP583k17h17 17 17 62886 61874 4 635657532838 47073 70610 = true := by
  decide +kernel

private theorem partextraP583k17h17_57 : entry false policyextraP583k17h17 17 17 61874 60411 4 639911526894 47073 70610 = true := by
  decide +kernel

private theorem partextraP583k17h17_58 : entry false policyextraP583k17h17 17 17 60411 58344 4 646077518080 47073 70610 = true := by
  decide +kernel

private theorem partextraP583k17h17_59 : entry false policyextraP583k17h17 17 17 58344 55288 4 654823505154 47073 70610 = true := by
  decide +kernel

private theorem partextraP583k17h17_60 : entry false policyextraP583k17h17 17 17 55288 50682 4 667829484924 47073 70610 = true := by
  decide +kernel

private theorem partextraP583k17h17_61 : entry false policyextraP583k17h17 17 17 50682 43843 4 687603451476 47073 70610 = true := by
  decide +kernel

private theorem partextraP583k17h17_62 : entry false policyextraP583k17h17 17 17 43843 33350 4 675874 47073 70610 = true := by
  decide +kernel

private theorem partextraP583k17h17_63 : entry false policyextraP583k17h17 17 17 33350 13547 4 505430 47073 70610 = true := by
  decide +kernel

private theorem chainextraP583k17h17_64 : ChainAt false policyextraP583k17h17 17 17 13547 47073 70610 :=
  ChainAt.close (by decide +kernel : min 70610 (Maple.exteriorCost 13547) < 47073)

private theorem chainextraP583k17h17_63 : ChainAt false policyextraP583k17h17 17 17 33350 47073 70610 :=
  ChainAt.cons partextraP583k17h17_63 (chainextraP583k17h17_64)

private theorem partextraP583k17h17_65 : entry false policyextraP583k17h17 17 17 65773 63442 5 857563 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_66 : entry false policyextraP583k17h17 17 17 63442 61795 5 830885 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_67 : entry false policyextraP583k17h17 17 17 61795 60405 5 811393 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_68 : entry false policyextraP583k17h17 17 17 60405 59408 5 794485 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_69 : entry false policyextraP583k17h17 17 17 59408 58548 4 561693343774 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_70 : entry false policyextraP583k17h17 17 17 58548 57309 4 565285336470 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_71 : entry false policyextraP583k17h17 17 17 57309 55365 4 570473325616 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_72 : entry false policyextraP583k17h17 17 17 55365 52443 4 578643307732 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_73 : entry false policyextraP583k17h17 17 17 52443 48153 4 590987278564 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_74 : entry false policyextraP583k17h17 17 17 48153 40458 4 620102 70610 94147 = true := by
  decide +kernel

private theorem partextraP583k17h17_75 : entry false policyextraP583k17h17 17 17 40458 25070 4 465208 70610 94147 = true := by
  decide +kernel

private theorem chainextraP583k17h17_76 : ChainAt false policyextraP583k17h17 17 17 25070 70610 94147 :=
  ChainAt.close (by decide +kernel : min 94147 (Maple.exteriorCost 25070) < 70610)

private theorem chainextraP583k17h17_74 : ChainAt false policyextraP583k17h17 17 17 48153 70610 94147 :=
  ChainAt.cons partextraP583k17h17_74 (ChainAt.cons partextraP583k17h17_75 (chainextraP583k17h17_76))

private theorem chainextraP583k17h17_53 : ChainAt false policyextraP583k17h17 17 17 65773 47073 94147 :=
  ChainAt.split (mid:=70610) (ChainAt.cons partextraP583k17h17_54 (ChainAt.cons partextraP583k17h17_55 (ChainAt.cons partextraP583k17h17_56 (ChainAt.cons partextraP583k17h17_57 (ChainAt.cons partextraP583k17h17_58 (ChainAt.cons partextraP583k17h17_59 (ChainAt.cons partextraP583k17h17_60 (ChainAt.cons partextraP583k17h17_61 (ChainAt.cons partextraP583k17h17_62 (chainextraP583k17h17_63)))))))))) (ChainAt.cons partextraP583k17h17_65 (ChainAt.cons partextraP583k17h17_66 (ChainAt.cons partextraP583k17h17_67 (ChainAt.cons partextraP583k17h17_68 (ChainAt.cons partextraP583k17h17_69 (ChainAt.cons partextraP583k17h17_70 (ChainAt.cons partextraP583k17h17_71 (ChainAt.cons partextraP583k17h17_72 (ChainAt.cons partextraP583k17h17_73 (chainextraP583k17h17_74))))))))))

private theorem chainextraP583k17h17_49 : ChainAt false policyextraP583k17h17 17 17 67390 47073 94147 :=
  ChainAt.cons partextraP583k17h17_49 (ChainAt.cons partextraP583k17h17_50 (ChainAt.cons partextraP583k17h17_51 (ChainAt.cons partextraP583k17h17_52 (chainextraP583k17h17_53))))

private theorem chainextraP583k17h17_22 : ChainAt false policyextraP583k17h17 17 17 73839 0 94147 :=
  ChainAt.split (mid:=47073) (ChainAt.cons partextraP583k17h17_23 (ChainAt.cons partextraP583k17h17_24 (ChainAt.cons partextraP583k17h17_25 (ChainAt.cons partextraP583k17h17_26 (chainextraP583k17h17_27))))) (ChainAt.cons partextraP583k17h17_45 (ChainAt.cons partextraP583k17h17_46 (ChainAt.cons partextraP583k17h17_47 (ChainAt.cons partextraP583k17h17_48 (chainextraP583k17h17_49)))))

private theorem partextraP583k17h17_77 : entry false policyextraP583k17h17 17 17 85283 81502 4 996539 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_78 : entry false policyextraP583k17h17 17 17 81502 78252 5 958005 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_79 : entry false policyextraP583k17h17 17 17 78252 75376 5 923261 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_80 : entry false policyextraP583k17h17 17 17 75376 72864 5 891077 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_81 : entry false policyextraP583k17h17 17 17 72864 70428 5 861701 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_82 : entry false policyextraP583k17h17 17 17 70428 68137 5 831927 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_83 : entry false policyextraP583k17h17 17 17 68137 65966 5 802599 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_84 : entry false policyextraP583k17h17 17 17 65966 63830 5 773445 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_85 : entry false policyextraP583k17h17 17 17 63830 61837 5 743257 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_86 : entry false policyextraP583k17h17 17 17 61837 59681 5 713517 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_87 : entry false policyextraP583k17h17 17 17 59681 57420 5 679301 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_88 : entry false policyextraP583k17h17 17 17 57420 55083 5 640625 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_89 : entry false policyextraP583k17h17 17 17 55083 51594 4 596778 94147 1000000 = true := by
  decide +kernel

private theorem partextraP583k17h17_90 : entry false policyextraP583k17h17 17 17 51594 44548 4 520598 94147 1000000 = true := by
  decide +kernel

private theorem chainextraP583k17h17_91 : ChainAt false policyextraP583k17h17 17 17 44548 94147 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 44548) < 94147)

private theorem chainextraP583k17h17_89 : ChainAt false policyextraP583k17h17 17 17 55083 94147 1000000 :=
  ChainAt.cons partextraP583k17h17_89 (ChainAt.cons partextraP583k17h17_90 (chainextraP583k17h17_91))

private theorem chainextraP583k17h17_14 : ChainAt false policyextraP583k17h17 17 17 85283 0 1000000 :=
  ChainAt.split (mid:=94147) (ChainAt.cons partextraP583k17h17_15 (ChainAt.cons partextraP583k17h17_16 (ChainAt.cons partextraP583k17h17_17 (ChainAt.cons partextraP583k17h17_18 (ChainAt.cons partextraP583k17h17_19 (ChainAt.cons partextraP583k17h17_20 (ChainAt.cons partextraP583k17h17_21 (chainextraP583k17h17_22)))))))) (ChainAt.cons partextraP583k17h17_77 (ChainAt.cons partextraP583k17h17_78 (ChainAt.cons partextraP583k17h17_79 (ChainAt.cons partextraP583k17h17_80 (ChainAt.cons partextraP583k17h17_81 (ChainAt.cons partextraP583k17h17_82 (ChainAt.cons partextraP583k17h17_83 (ChainAt.cons partextraP583k17h17_84 (ChainAt.cons partextraP583k17h17_85 (ChainAt.cons partextraP583k17h17_86 (ChainAt.cons partextraP583k17h17_87 (ChainAt.cons partextraP583k17h17_88 (chainextraP583k17h17_89)))))))))))))

private theorem chainextraP583k17h17_13 : ChainAt false policyextraP583k17h17 17 17 85526 0 1000000 :=
  ChainAt.cons partextraP583k17h17_13 (chainextraP583k17h17_14)

private theorem coverextraP583k17h17 : Covers false policyextraP583k17h17 17 17 :=
  ChainAt.cons partextraP583k17h17_0 (ChainAt.cons partextraP583k17h17_1 (ChainAt.cons partextraP583k17h17_2 (ChainAt.cons partextraP583k17h17_3 (ChainAt.cons partextraP583k17h17_4 (ChainAt.cons partextraP583k17h17_5 (ChainAt.cons partextraP583k17h17_6 (ChainAt.cons partextraP583k17h17_7 (ChainAt.cons partextraP583k17h17_8 (ChainAt.cons partextraP583k17h17_9 (ChainAt.cons partextraP583k17h17_10 (ChainAt.cons partextraP583k17h17_11 (ChainAt.cons partextraP583k17h17_12 (chainextraP583k17h17_13)))))))))))))

theorem rangeextraP583k17h17 : Section false 583 589 17 17 :=
  section_of (k:=17) (H:=17) (N:=583) (M:=589) (p:=10041) (u:=98750) (P:=35241) coverextraP583k17h17 tollextraP583k17h17 gainextraP583k17h17
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraForceCheck
