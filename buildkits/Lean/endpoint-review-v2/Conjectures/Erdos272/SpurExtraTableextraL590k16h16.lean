module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 590 to 603, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL590k16h16 : Mid.Policy := ⟨590, 603, 29, 16, 9591, 100588, false⟩

private theorem gainextraL590k16h16 : WorstPoint.Gram.checkGain true 15 36637 590 14 = true := by
  decide +kernel

private theorem tollextraL590k16h16 : WorstPoint.crestToll policyextraL590k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL590k16h16_0 : entry false policyextraL590k16h16 16 16 254000 159285 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_1 : entry false policyextraL590k16h16 16 16 159285 138671 4 1600423 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_2 : entry false policyextraL590k16h16 16 16 138671 127058 4 1493545 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_3 : entry false policyextraL590k16h16 16 16 127058 120285 4 1429809 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_4 : entry false policyextraL590k16h16 16 16 120285 108662 4 1391287 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_5 : entry false policyextraL590k16h16 16 16 108662 98157 4 1322559 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_6 : entry false policyextraL590k16h16 16 16 98157 90490 4 1257203 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_7 : entry false policyextraL590k16h16 16 16 90490 85035 4 1207265 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_8 : entry false policyextraL590k16h16 16 16 85035 81251 4 1170433 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_9 : entry false policyextraL590k16h16 16 16 81251 78586 4 1144185 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_10 : entry false policyextraL590k16h16 16 16 78586 76813 4 1125329 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_11 : entry false policyextraL590k16h16 16 16 76813 75517 4 1112609 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_12 : entry false policyextraL590k16h16 16 16 75517 74692 4 1103217 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_13 : entry false policyextraL590k16h16 16 16 74692 74101 4 1097195 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_14 : entry false policyextraL590k16h16 16 16 74101 73679 4 1092861 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_15 : entry false policyextraL590k16h16 16 16 73679 73355 4 1089757 0 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_17 : entry false policyextraL590k16h16 16 16 73355 68468 4 1087367 0 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_18 : entry false policyextraL590k16h16 16 16 68468 65819 4 1050657 0 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_19 : entry false policyextraL590k16h16 16 16 65819 64377 4 1030211 0 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_20 : entry false policyextraL590k16h16 16 16 64377 63551 4 1018907 0 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_21 : entry false policyextraL590k16h16 16 16 63551 63154 4 1012375 0 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_23 : entry false policyextraL590k16h16 16 16 63154 60512 4 1009221 0 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_24 : entry false policyextraL590k16h16 16 16 60512 59012 4 987969 0 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_25 : entry false policyextraL590k16h16 16 16 59012 58191 4 975697 0 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_26 : entry false policyextraL590k16h16 16 16 58191 57557 5 968915 0 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_27 : entry false policyextraL590k16h16 16 16 57557 57158 5 963643 0 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_28 : entry false policyextraL590k16h16 16 16 57158 56897 5 960311 0 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_30 : entry false policyextraL590k16h16 16 16 56897 55135 5 958125 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_31 : entry false policyextraL590k16h16 16 16 55135 53793 5 943235 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_32 : entry false policyextraL590k16h16 16 16 53793 52717 5 931735 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_33 : entry false policyextraL590k16h16 16 16 52717 51953 5 922409 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_34 : entry false policyextraL590k16h16 16 16 51953 50744 4 871439787168 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_35 : entry false policyextraL590k16h16 16 16 50744 48667 4 876835781892 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_36 : entry false policyextraL590k16h16 16 16 48667 45125 4 886143772566 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_37 : entry false policyextraL590k16h16 16 16 45125 39113 4 902129755834 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_38 : entry false policyextraL590k16h16 16 16 39113 28796 4 929599724680 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_39 : entry false policyextraL590k16h16 16 16 28796 10728 4 977783660558 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_40 : entry false policyextraL590k16h16 16 16 10728 0 2 418306 0 19927 = true := by
  decide +kernel

private theorem partextraL590k16h16_41 : entry false policyextraL590k16h16 16 16 56897 55233 5 911337 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_42 : entry false policyextraL590k16h16 16 16 55233 53910 5 895853 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_43 : entry false policyextraL590k16h16 16 16 53910 52894 5 883339 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_44 : entry false policyextraL590k16h16 16 16 52894 52094 5 873601 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_45 : entry false policyextraL590k16h16 16 16 52094 51545 5 865851 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_46 : entry false policyextraL590k16h16 16 16 51545 50935 4 795839656328 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_47 : entry false policyextraL590k16h16 16 16 50935 49828 4 798525653016 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_48 : entry false policyextraL590k16h16 16 16 49828 47960 4 803411646902 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_49 : entry false policyextraL590k16h16 16 16 47960 44831 4 811687636266 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_50 : entry false policyextraL590k16h16 16 16 44831 39529 4 825633617464 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_51 : entry false policyextraL590k16h16 16 16 39529 30366 4 849517582310 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_52 : entry false policyextraL590k16h16 16 16 30366 14216 4 891573508164 19927 39854 = true := by
  decide +kernel

private theorem partextraL590k16h16_53 : entry false policyextraL590k16h16 16 16 14216 0 2 307726 19927 39854 = true := by
  decide +kernel

private theorem chainextraL590k16h16_52 : ChainAt false policyextraL590k16h16 16 16 30366 19927 39854 :=
  ChainAt.cons partextraL590k16h16_52 (ChainAt.endAt partextraL590k16h16_53)

private theorem chainextraL590k16h16_29 : ChainAt false policyextraL590k16h16 16 16 56897 0 39854 :=
  ChainAt.split (mid:=19927) (ChainAt.cons partextraL590k16h16_30 (ChainAt.cons partextraL590k16h16_31 (ChainAt.cons partextraL590k16h16_32 (ChainAt.cons partextraL590k16h16_33 (ChainAt.cons partextraL590k16h16_34 (ChainAt.cons partextraL590k16h16_35 (ChainAt.cons partextraL590k16h16_36 (ChainAt.cons partextraL590k16h16_37 (ChainAt.cons partextraL590k16h16_38 (ChainAt.cons partextraL590k16h16_39 (ChainAt.endAt partextraL590k16h16_40))))))))))) (ChainAt.cons partextraL590k16h16_41 (ChainAt.cons partextraL590k16h16_42 (ChainAt.cons partextraL590k16h16_43 (ChainAt.cons partextraL590k16h16_44 (ChainAt.cons partextraL590k16h16_45 (ChainAt.cons partextraL590k16h16_46 (ChainAt.cons partextraL590k16h16_47 (ChainAt.cons partextraL590k16h16_48 (ChainAt.cons partextraL590k16h16_49 (ChainAt.cons partextraL590k16h16_50 (ChainAt.cons partextraL590k16h16_51 (chainextraL590k16h16_52))))))))))))

private theorem chainextraL590k16h16_27 : ChainAt false policyextraL590k16h16 16 16 57557 0 39854 :=
  ChainAt.cons partextraL590k16h16_27 (ChainAt.cons partextraL590k16h16_28 (chainextraL590k16h16_29))

private theorem partextraL590k16h16_54 : entry false policyextraL590k16h16 16 16 63154 61161 4 919165 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_55 : entry false policyextraL590k16h16 16 16 61161 59800 5 899857 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_56 : entry false policyextraL590k16h16 16 16 59800 58789 5 886407 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_57 : entry false policyextraL590k16h16 16 16 58789 57986 5 876267 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_58 : entry false policyextraL590k16h16 16 16 57986 57247 5 868119 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_59 : entry false policyextraL590k16h16 16 16 57247 56732 5 860545 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_60 : entry false policyextraL590k16h16 16 16 56732 56320 5 855223 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_61 : entry false policyextraL590k16h16 16 16 56320 56042 5 850939 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_62 : entry false policyextraL590k16h16 16 16 56042 55697 5 848035 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_63 : entry false policyextraL590k16h16 16 16 55697 55443 5 844415 39854 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_65 : entry false policyextraL590k16h16 16 16 55443 53753 5 841739 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_66 : entry false policyextraL590k16h16 16 16 53753 52384 5 823689 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_67 : entry false policyextraL590k16h16 16 16 52384 51312 5 808737 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_68 : entry false policyextraL590k16h16 16 16 51312 50400 5 796811 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_69 : entry false policyextraL590k16h16 16 16 50400 49644 5 786505 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_70 : entry false policyextraL590k16h16 16 16 49644 48372 4 727497505342 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_71 : entry false policyextraL590k16h16 16 16 48372 46218 4 733059496086 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_72 : entry false policyextraL590k16h16 16 16 46218 42561 4 742513479680 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_73 : entry false policyextraL590k16h16 16 16 42561 36188 4 758679449426 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_74 : entry false policyextraL590k16h16 16 16 36188 25042 4 787201387174 39854 59781 = true := by
  decide +kernel

private theorem partextraL590k16h16_75 : entry false policyextraL590k16h16 16 16 25042 0 4 380682 39854 59781 = true := by
  decide +kernel

private theorem chainextraL590k16h16_72 : ChainAt false policyextraL590k16h16 16 16 46218 39854 59781 :=
  ChainAt.cons partextraL590k16h16_72 (ChainAt.cons partextraL590k16h16_73 (ChainAt.cons partextraL590k16h16_74 (ChainAt.endAt partextraL590k16h16_75)))

private theorem partextraL590k16h16_76 : entry false policyextraL590k16h16 16 16 55443 52985 5 774053 59781 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_77 : entry false policyextraL590k16h16 16 16 52985 50848 5 743085 59781 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_78 : entry false policyextraL590k16h16 16 16 50848 48929 5 714847 59781 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_79 : entry false policyextraL590k16h16 16 16 48929 47198 5 688287 59781 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_80 : entry false policyextraL590k16h16 16 16 47198 44456 4 662119325324 59781 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_81 : entry false policyextraL590k16h16 16 16 44456 39719 4 674045294942 59781 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_82 : entry false policyextraL590k16h16 16 16 39719 30469 4 537750 59781 79709 = true := by
  decide +kernel

private theorem partextraL590k16h16_83 : entry false policyextraL590k16h16 16 16 30469 7071 4 736135013160 59781 79709 = true := by
  decide +kernel

private theorem chainextraL590k16h16_84 : ChainAt false policyextraL590k16h16 16 16 7071 59781 79709 :=
  ChainAt.close (by decide +kernel : min 79709 (Maple.exteriorCost 7071) < 59781)

private theorem chainextraL590k16h16_83 : ChainAt false policyextraL590k16h16 16 16 30469 59781 79709 :=
  ChainAt.cons partextraL590k16h16_83 (chainextraL590k16h16_84)

private theorem chainextraL590k16h16_64 : ChainAt false policyextraL590k16h16 16 16 55443 39854 79709 :=
  ChainAt.split (mid:=59781) (ChainAt.cons partextraL590k16h16_65 (ChainAt.cons partextraL590k16h16_66 (ChainAt.cons partextraL590k16h16_67 (ChainAt.cons partextraL590k16h16_68 (ChainAt.cons partextraL590k16h16_69 (ChainAt.cons partextraL590k16h16_70 (ChainAt.cons partextraL590k16h16_71 (chainextraL590k16h16_72)))))))) (ChainAt.cons partextraL590k16h16_76 (ChainAt.cons partextraL590k16h16_77 (ChainAt.cons partextraL590k16h16_78 (ChainAt.cons partextraL590k16h16_79 (ChainAt.cons partextraL590k16h16_80 (ChainAt.cons partextraL590k16h16_81 (ChainAt.cons partextraL590k16h16_82 (chainextraL590k16h16_83))))))))

private theorem chainextraL590k16h16_58 : ChainAt false policyextraL590k16h16 16 16 57986 39854 79709 :=
  ChainAt.cons partextraL590k16h16_58 (ChainAt.cons partextraL590k16h16_59 (ChainAt.cons partextraL590k16h16_60 (ChainAt.cons partextraL590k16h16_61 (ChainAt.cons partextraL590k16h16_62 (ChainAt.cons partextraL590k16h16_63 (chainextraL590k16h16_64))))))

private theorem chainextraL590k16h16_22 : ChainAt false policyextraL590k16h16 16 16 63154 0 79709 :=
  ChainAt.split (mid:=39854) (ChainAt.cons partextraL590k16h16_23 (ChainAt.cons partextraL590k16h16_24 (ChainAt.cons partextraL590k16h16_25 (ChainAt.cons partextraL590k16h16_26 (chainextraL590k16h16_27))))) (ChainAt.cons partextraL590k16h16_54 (ChainAt.cons partextraL590k16h16_55 (ChainAt.cons partextraL590k16h16_56 (ChainAt.cons partextraL590k16h16_57 (chainextraL590k16h16_58)))))

private theorem partextraL590k16h16_85 : entry false policyextraL590k16h16 16 16 73355 69405 4 912701 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_86 : entry false policyextraL590k16h16 16 16 69405 66424 4 869269 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_87 : entry false policyextraL590k16h16 16 16 66424 64109 4 834633 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_88 : entry false policyextraL590k16h16 16 16 64109 62027 5 806449 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_89 : entry false policyextraL590k16h16 16 16 62027 59940 5 780003 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_90 : entry false policyextraL590k16h16 16 16 59940 57703 5 752303 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_91 : entry false policyextraL590k16h16 16 16 57703 55256 5 721085 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_92 : entry false policyextraL590k16h16 16 16 55256 52596 5 684801 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_93 : entry false policyextraL590k16h16 16 16 52596 49488 5 642249 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_94 : entry false policyextraL590k16h16 16 16 49488 45625 5 587153 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_95 : entry false policyextraL590k16h16 16 16 45625 39838 4 593535100088 79709 1000000 = true := by
  decide +kernel

private theorem partextraL590k16h16_96 : entry false policyextraL590k16h16 16 16 39838 24027 4 618586940592 79709 1000000 = true := by
  decide +kernel

private theorem chainextraL590k16h16_97 : ChainAt false policyextraL590k16h16 16 16 24027 79709 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 24027) < 79709)

private theorem chainextraL590k16h16_95 : ChainAt false policyextraL590k16h16 16 16 45625 79709 1000000 :=
  ChainAt.cons partextraL590k16h16_95 (ChainAt.cons partextraL590k16h16_96 (chainextraL590k16h16_97))

private theorem chainextraL590k16h16_16 : ChainAt false policyextraL590k16h16 16 16 73355 0 1000000 :=
  ChainAt.split (mid:=79709) (ChainAt.cons partextraL590k16h16_17 (ChainAt.cons partextraL590k16h16_18 (ChainAt.cons partextraL590k16h16_19 (ChainAt.cons partextraL590k16h16_20 (ChainAt.cons partextraL590k16h16_21 (chainextraL590k16h16_22)))))) (ChainAt.cons partextraL590k16h16_85 (ChainAt.cons partextraL590k16h16_86 (ChainAt.cons partextraL590k16h16_87 (ChainAt.cons partextraL590k16h16_88 (ChainAt.cons partextraL590k16h16_89 (ChainAt.cons partextraL590k16h16_90 (ChainAt.cons partextraL590k16h16_91 (ChainAt.cons partextraL590k16h16_92 (ChainAt.cons partextraL590k16h16_93 (ChainAt.cons partextraL590k16h16_94 (chainextraL590k16h16_95)))))))))))

private theorem chainextraL590k16h16_13 : ChainAt false policyextraL590k16h16 16 16 74692 0 1000000 :=
  ChainAt.cons partextraL590k16h16_13 (ChainAt.cons partextraL590k16h16_14 (ChainAt.cons partextraL590k16h16_15 (chainextraL590k16h16_16)))

private theorem coverextraL590k16h16 : Covers false policyextraL590k16h16 16 16 :=
  ChainAt.cons partextraL590k16h16_0 (ChainAt.cons partextraL590k16h16_1 (ChainAt.cons partextraL590k16h16_2 (ChainAt.cons partextraL590k16h16_3 (ChainAt.cons partextraL590k16h16_4 (ChainAt.cons partextraL590k16h16_5 (ChainAt.cons partextraL590k16h16_6 (ChainAt.cons partextraL590k16h16_7 (ChainAt.cons partextraL590k16h16_8 (ChainAt.cons partextraL590k16h16_9 (ChainAt.cons partextraL590k16h16_10 (ChainAt.cons partextraL590k16h16_11 (ChainAt.cons partextraL590k16h16_12 (chainextraL590k16h16_13)))))))))))))

theorem rangeextraL590k16h16 : Section 590 603 16 16 :=
  section_of (k:=16) (H:=16) (N:=590) (M:=603) (p:=9591) (u:=100588) (P:=36637) coverextraL590k16h16 tollextraL590k16h16 gainextraL590k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
