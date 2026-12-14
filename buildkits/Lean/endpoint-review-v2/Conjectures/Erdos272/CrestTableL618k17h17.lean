module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 618 to 631, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL618k17h17 : Mid.Policy := ⟨618, 631, 8, 5, 9622, 101157, false⟩

private theorem gainL618k17h17 : WorstPoint.Gram.checkGain true 16 39707 618 14 = true := by
  decide +kernel

private theorem tollL618k17h17 : WorstPoint.crestToll policyL618k17h17 17 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL618k17h17_0 : entry false policyL618k17h17 17 17 254000 154186 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_1 : entry false policyL618k17h17 17 17 154186 132214 4 1574173 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_2 : entry false policyL618k17h17 17 17 132214 120252 4 1457961 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_3 : entry false policyL618k17h17 17 17 120252 107958 4 1390607 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_4 : entry false policyL618k17h17 17 17 107958 98633 4 1317791 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_5 : entry false policyL618k17h17 17 17 98633 92358 4 1259747 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_6 : entry false policyL618k17h17 17 17 92358 88149 4 1219131 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_7 : entry false policyL618k17h17 17 17 88149 85349 4 1191107 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_8 : entry false policyL618k17h17 17 17 85349 83485 4 1172095 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_9 : entry false policyL618k17h17 17 17 83485 82366 4 1159263 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_10 : entry false policyL618k17h17 17 17 82366 81703 4 1151491 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_11 : entry false policyL618k17h17 17 17 81703 81245 4 1146861 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_12 : entry false policyL618k17h17 17 17 81245 80962 4 1143653 0 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_14 : entry false policyL618k17h17 17 17 80962 75928 4 1141665 0 88858 = true := by
  decide +kernel

private theorem partL618k17h17_15 : entry false policyL618k17h17 17 17 75928 73162 4 1105713 0 88858 = true := by
  decide +kernel

private theorem partL618k17h17_16 : entry false policyL618k17h17 17 17 73162 71756 4 1085451 0 88858 = true := by
  decide +kernel

private theorem partL618k17h17_17 : entry false policyL618k17h17 17 17 71756 71031 4 1075005 0 88858 = true := by
  decide +kernel

private theorem partL618k17h17_18 : entry false policyL618k17h17 17 17 71031 70634 4 1069577 0 88858 = true := by
  decide +kernel

private theorem partL618k17h17_20 : entry false policyL618k17h17 17 17 70634 67898 4 1066595 0 44429 = true := by
  decide +kernel

private theorem partL618k17h17_21 : entry false policyL618k17h17 17 17 67898 66521 4 1045801 0 44429 = true := by
  decide +kernel

private theorem partL618k17h17_22 : entry false policyL618k17h17 17 17 66521 65811 4 1035179 0 44429 = true := by
  decide +kernel

private theorem partL618k17h17_23 : entry false policyL618k17h17 17 17 65811 65431 4 1029659 0 44429 = true := by
  decide +kernel

private theorem partL618k17h17_25 : entry false policyL618k17h17 17 17 65431 63234 4 811815838504 0 22214 = true := by
  decide +kernel

private theorem partL618k17h17_26 : entry false policyL618k17h17 17 17 63234 59812 4 821315830680 0 22214 = true := by
  decide +kernel

private theorem partL618k17h17_27 : entry false policyL618k17h17 17 17 59812 54510 4 836211817980 0 22214 = true := by
  decide +kernel

private theorem partL618k17h17_28 : entry false policyL618k17h17 17 17 54510 46225 4 859531796936 0 22214 = true := by
  decide +kernel

private theorem partL618k17h17_29 : entry false policyL618k17h17 17 17 46225 33177 4 896587760098 0 22214 = true := by
  decide +kernel

private theorem partL618k17h17_30 : entry false policyL618k17h17 17 17 33177 12058 4 956575688668 0 22214 = true := by
  decide +kernel

private theorem partL618k17h17_31 : entry false policyL618k17h17 17 17 12058 0 2 442746 0 22214 = true := by
  decide +kernel

private theorem chainL618k17h17_27 : ChainAt false policyL618k17h17 17 17 59812 0 22214 :=
  ChainAt.cons partL618k17h17_27 (ChainAt.cons partL618k17h17_28 (ChainAt.cons partL618k17h17_29 (ChainAt.cons partL618k17h17_30 (ChainAt.endAt partL618k17h17_31))))

private theorem partL618k17h17_32 : entry false policyL618k17h17 17 17 65431 64226 4 981299 22214 44429 = true := by
  decide +kernel

private theorem partL618k17h17_33 : entry false policyL618k17h17 17 17 64226 62726 4 731577702488 22214 44429 = true := by
  decide +kernel

private theorem partL618k17h17_34 : entry false policyL618k17h17 17 17 62726 60433 4 737985695800 22214 44429 = true := by
  decide +kernel

private theorem partL618k17h17_35 : entry false policyL618k17h17 17 17 60433 56937 4 747823685250 22214 44429 = true := by
  decide +kernel

private theorem partL618k17h17_36 : entry false policyL618k17h17 17 17 56937 51525 4 762923668330 22214 44429 = true := by
  decide +kernel

private theorem partL618k17h17_37 : entry false policyL618k17h17 17 17 51525 43088 4 786549639882 22214 44429 = true := by
  decide +kernel

private theorem partL618k17h17_38 : entry false policyL618k17h17 17 17 43088 29830 4 824001588646 22214 44429 = true := by
  decide +kernel

private theorem partL618k17h17_39 : entry false policyL618k17h17 17 17 29830 6271 4 597068 22214 44429 = true := by
  decide +kernel

private theorem chainL618k17h17_40 : ChainAt false policyL618k17h17 17 17 6271 22214 44429 :=
  ChainAt.close (by decide +kernel : min 44429 (Maple.exteriorCost 6271) < 22214)

private theorem chainL618k17h17_34 : ChainAt false policyL618k17h17 17 17 62726 22214 44429 :=
  ChainAt.cons partL618k17h17_34 (ChainAt.cons partL618k17h17_35 (ChainAt.cons partL618k17h17_36 (ChainAt.cons partL618k17h17_37 (ChainAt.cons partL618k17h17_38 (ChainAt.cons partL618k17h17_39 (chainL618k17h17_40))))))

private theorem chainL618k17h17_24 : ChainAt false policyL618k17h17 17 17 65431 0 44429 :=
  ChainAt.split (mid:=22214) (ChainAt.cons partL618k17h17_25 (ChainAt.cons partL618k17h17_26 (chainL618k17h17_27))) (ChainAt.cons partL618k17h17_32 (ChainAt.cons partL618k17h17_33 (chainL618k17h17_34)))

private theorem partL618k17h17_41 : entry false policyL618k17h17 17 17 70634 68542 4 977021 44429 88858 = true := by
  decide +kernel

private theorem partL618k17h17_42 : entry false policyL618k17h17 17 17 68542 67354 4 957897 44429 88858 = true := by
  decide +kernel

private theorem partL618k17h17_43 : entry false policyL618k17h17 17 17 67354 66720 4 946845 44429 88858 = true := by
  decide +kernel

private theorem partL618k17h17_44 : entry false policyL618k17h17 17 17 66720 66394 4 940889 44429 88858 = true := by
  decide +kernel

private theorem partL618k17h17_46 : entry false policyL618k17h17 17 17 66394 64865 4 937809 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_47 : entry false policyL618k17h17 17 17 64865 63635 5 923215 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_48 : entry false policyL618k17h17 17 17 63635 62708 5 911287 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_49 : entry false policyL618k17h17 17 17 62708 61839 4 653465555642 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_50 : entry false policyL618k17h17 17 17 61839 60518 4 657137550684 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_51 : entry false policyL618k17h17 17 17 60518 58523 4 662735542982 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_52 : entry false policyL618k17h17 17 17 58523 55352 4 671217530938 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_53 : entry false policyL618k17h17 17 17 55352 50492 4 684783510702 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_54 : entry false policyL618k17h17 17 17 50492 42885 4 705765476614 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_55 : entry false policyL618k17h17 17 17 42885 30772 4 739097413378 44429 66643 = true := by
  decide +kernel

private theorem partL618k17h17_56 : entry false policyL618k17h17 17 17 30772 6553 4 472916 44429 66643 = true := by
  decide +kernel

private theorem chainL618k17h17_57 : ChainAt false policyL618k17h17 17 17 6553 44429 66643 :=
  ChainAt.close (by decide +kernel : min 66643 (Maple.exteriorCost 6553) < 44429)

private theorem chainL618k17h17_48 : ChainAt false policyL618k17h17 17 17 63635 44429 66643 :=
  ChainAt.cons partL618k17h17_48 (ChainAt.cons partL618k17h17_49 (ChainAt.cons partL618k17h17_50 (ChainAt.cons partL618k17h17_51 (ChainAt.cons partL618k17h17_52 (ChainAt.cons partL618k17h17_53 (ChainAt.cons partL618k17h17_54 (ChainAt.cons partL618k17h17_55 (ChainAt.cons partL618k17h17_56 (chainL618k17h17_57)))))))))

private theorem partL618k17h17_58 : entry false policyL618k17h17 17 17 66394 64032 5 876341 66643 88858 = true := by
  decide +kernel

private theorem partL618k17h17_59 : entry false policyL618k17h17 17 17 64032 62020 5 850333 66643 88858 = true := by
  decide +kernel

private theorem partL618k17h17_60 : entry false policyL618k17h17 17 17 62020 60320 5 827407 66643 88858 = true := by
  decide +kernel

private theorem partL618k17h17_61 : entry false policyL618k17h17 17 17 60320 58928 5 807425 66643 88858 = true := by
  decide +kernel

private theorem partL618k17h17_62 : entry false policyL618k17h17 17 17 58928 57059 4 585601376208 66643 88858 = true := by
  decide +kernel

private theorem partL618k17h17_63 : entry false policyL618k17h17 17 17 57059 54184 4 593473360796 66643 88858 = true := by
  decide +kernel

private theorem partL618k17h17_64 : entry false policyL618k17h17 17 17 54184 49704 4 605647335372 66643 88858 = true := by
  decide +kernel

private theorem partL618k17h17_65 : entry false policyL618k17h17 17 17 49704 42453 4 624773290610 66643 88858 = true := by
  decide +kernel

private theorem partL618k17h17_66 : entry false policyL618k17h17 17 17 42453 28614 4 541604 66643 88858 = true := by
  decide +kernel

private theorem chainL618k17h17_67 : ChainAt false policyL618k17h17 17 17 28614 66643 88858 :=
  ChainAt.close (by decide +kernel : min 88858 (Maple.exteriorCost 28614) < 66643)

private theorem chainL618k17h17_60 : ChainAt false policyL618k17h17 17 17 62020 66643 88858 :=
  ChainAt.cons partL618k17h17_60 (ChainAt.cons partL618k17h17_61 (ChainAt.cons partL618k17h17_62 (ChainAt.cons partL618k17h17_63 (ChainAt.cons partL618k17h17_64 (ChainAt.cons partL618k17h17_65 (ChainAt.cons partL618k17h17_66 (chainL618k17h17_67)))))))

private theorem chainL618k17h17_45 : ChainAt false policyL618k17h17 17 17 66394 44429 88858 :=
  ChainAt.split (mid:=66643) (ChainAt.cons partL618k17h17_46 (ChainAt.cons partL618k17h17_47 (chainL618k17h17_48))) (ChainAt.cons partL618k17h17_58 (ChainAt.cons partL618k17h17_59 (chainL618k17h17_60)))

private theorem chainL618k17h17_19 : ChainAt false policyL618k17h17 17 17 70634 0 88858 :=
  ChainAt.split (mid:=44429) (ChainAt.cons partL618k17h17_20 (ChainAt.cons partL618k17h17_21 (ChainAt.cons partL618k17h17_22 (ChainAt.cons partL618k17h17_23 (chainL618k17h17_24))))) (ChainAt.cons partL618k17h17_41 (ChainAt.cons partL618k17h17_42 (ChainAt.cons partL618k17h17_43 (ChainAt.cons partL618k17h17_44 (chainL618k17h17_45)))))

private theorem partL618k17h17_68 : entry false policyL618k17h17 17 17 80962 76785 4 966155 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_69 : entry false policyL618k17h17 17 17 76785 73577 4 922361 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_70 : entry false policyL618k17h17 17 17 73577 71230 4 886885 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_71 : entry false policyL618k17h17 17 17 71230 69536 4 859755 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_72 : entry false policyL618k17h17 17 17 69536 67835 5 839479 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_73 : entry false policyL618k17h17 17 17 67835 66171 5 818471 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_74 : entry false policyL618k17h17 17 17 66171 64166 5 797227 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_75 : entry false policyL618k17h17 17 17 64166 62074 5 770613 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_76 : entry false policyL618k17h17 17 17 62074 59763 5 741499 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_77 : entry false policyL618k17h17 17 17 59763 57238 5 707467 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_78 : entry false policyL618k17h17 17 17 57238 54217 5 667569 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_79 : entry false policyL618k17h17 17 17 54217 49999 4 615036 88858 1000000 = true := by
  decide +kernel

private theorem partL618k17h17_80 : entry false policyL618k17h17 17 17 49999 40821 4 528650 88858 1000000 = true := by
  decide +kernel

private theorem chainL618k17h17_81 : ChainAt false policyL618k17h17 17 17 40821 88858 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 40821) < 88858)

private theorem chainL618k17h17_13 : ChainAt false policyL618k17h17 17 17 80962 0 1000000 :=
  ChainAt.split (mid:=88858) (ChainAt.cons partL618k17h17_14 (ChainAt.cons partL618k17h17_15 (ChainAt.cons partL618k17h17_16 (ChainAt.cons partL618k17h17_17 (ChainAt.cons partL618k17h17_18 (chainL618k17h17_19)))))) (ChainAt.cons partL618k17h17_68 (ChainAt.cons partL618k17h17_69 (ChainAt.cons partL618k17h17_70 (ChainAt.cons partL618k17h17_71 (ChainAt.cons partL618k17h17_72 (ChainAt.cons partL618k17h17_73 (ChainAt.cons partL618k17h17_74 (ChainAt.cons partL618k17h17_75 (ChainAt.cons partL618k17h17_76 (ChainAt.cons partL618k17h17_77 (ChainAt.cons partL618k17h17_78 (ChainAt.cons partL618k17h17_79 (ChainAt.cons partL618k17h17_80 (chainL618k17h17_81))))))))))))))

private theorem coverL618k17h17 : Covers false policyL618k17h17 17 17 :=
  ChainAt.cons partL618k17h17_0 (ChainAt.cons partL618k17h17_1 (ChainAt.cons partL618k17h17_2 (ChainAt.cons partL618k17h17_3 (ChainAt.cons partL618k17h17_4 (ChainAt.cons partL618k17h17_5 (ChainAt.cons partL618k17h17_6 (ChainAt.cons partL618k17h17_7 (ChainAt.cons partL618k17h17_8 (ChainAt.cons partL618k17h17_9 (ChainAt.cons partL618k17h17_10 (ChainAt.cons partL618k17h17_11 (ChainAt.cons partL618k17h17_12 (chainL618k17h17_13)))))))))))))

theorem rangeL618k17h17 : Section 618 631 17 17 :=
  section_of (p:=9622) (u:=101157) (P:=39707) coverL618k17h17 tollL618k17h17 gainL618k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
