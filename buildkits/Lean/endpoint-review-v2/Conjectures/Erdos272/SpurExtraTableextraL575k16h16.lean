module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 575 to 582, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL575k16h16 : Mid.Policy := ⟨575, 582, 29, 16, 9708, 100991, false⟩

private theorem gainextraL575k16h16 : WorstPoint.Gram.checkGain true 15 36350 575 8 = true := by
  decide +kernel

private theorem tollextraL575k16h16 : WorstPoint.crestToll policyextraL575k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL575k16h16_0 : entry false policyextraL575k16h16 16 16 254000 160415 4 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_1 : entry false policyextraL575k16h16 16 16 160415 141074 4 1606075 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_2 : entry false policyextraL575k16h16 16 16 141074 130060 4 1506395 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_3 : entry false policyextraL575k16h16 16 16 130060 123699 4 1446555 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_4 : entry false policyextraL575k16h16 16 16 123699 113448 4 1410837 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_5 : entry false policyextraL575k16h16 16 16 113448 103752 4 1351283 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_6 : entry false policyextraL575k16h16 16 16 103752 96540 4 1292425 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_7 : entry false policyextraL575k16h16 16 16 96540 91384 4 1246837 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_8 : entry false policyextraL575k16h16 16 16 91384 87795 4 1213193 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_9 : entry false policyextraL575k16h16 16 16 87795 85389 4 1189211 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_10 : entry false policyextraL575k16h16 16 16 85389 83574 4 1172857 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_11 : entry false policyextraL575k16h16 16 16 83574 82296 4 1160369 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_12 : entry false policyextraL575k16h16 16 16 82296 81408 4 1151493 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_13 : entry false policyextraL575k16h16 16 16 81408 80814 4 1145285 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_14 : entry false policyextraL575k16h16 16 16 80814 80465 4 1141115 0 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_16 : entry false policyextraL575k16h16 16 16 80465 75153 4 1138657 0 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_17 : entry false policyextraL575k16h16 16 16 75153 72316 4 1100563 0 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_18 : entry false policyextraL575k16h16 16 16 72316 70857 4 1079667 0 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_19 : entry false policyextraL575k16h16 16 16 70857 69940 4 1068761 0 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_20 : entry false policyextraL575k16h16 16 16 69940 69492 4 1061849 0 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_21 : entry false policyextraL575k16h16 16 16 69492 69259 4 1058455 0 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_23 : entry false policyextraL575k16h16 16 16 69259 66491 4 1056687 0 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_24 : entry false policyextraL575k16h16 16 16 66491 64950 4 1035435 0 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_25 : entry false policyextraL575k16h16 16 16 64950 64206 4 1023413 0 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_26 : entry false policyextraL575k16h16 16 16 64206 63773 4 1017559 0 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_27 : entry false policyextraL575k16h16 16 16 63773 63491 4 1014135 0 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_29 : entry false policyextraL575k16h16 16 16 63491 61855 4 1011899 0 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_30 : entry false policyextraL575k16h16 16 16 61855 60861 5 998829 0 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_31 : entry false policyextraL575k16h16 16 16 60861 60171 5 990803 0 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_32 : entry false policyextraL575k16h16 16 16 60171 59614 5 985193 0 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_33 : entry false policyextraL575k16h16 16 16 59614 59222 5 980641 0 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_34 : entry false policyextraL575k16h16 16 16 59222 58974 5 977425 0 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_36 : entry false policyextraL575k16h16 16 16 58974 57747 4 838371813754 0 11031 = true := by
  decide +kernel

private theorem partextraL575k16h16_37 : entry false policyextraL575k16h16 16 16 57747 55633 4 843747808972 0 11031 = true := by
  decide +kernel

private theorem partextraL575k16h16_38 : entry false policyextraL575k16h16 16 16 55633 52099 4 853049800514 0 11031 = true := by
  decide +kernel

private theorem partextraL575k16h16_39 : entry false policyextraL575k16h16 16 16 52099 46153 4 868705785714 0 11031 = true := by
  decide +kernel

private theorem partextraL575k16h16_40 : entry false policyextraL575k16h16 16 16 46153 36073 4 895359758688 0 11031 = true := by
  decide +kernel

private theorem partextraL575k16h16_41 : entry false policyextraL575k16h16 16 16 36073 18627 4 941485705200 0 11031 = true := by
  decide +kernel

private theorem partextraL575k16h16_42 : entry false policyextraL575k16h16 16 16 18627 0 3 1072369622292 0 11031 = true := by
  decide +kernel

private theorem chainextraL575k16h16_41 : ChainAt false policyextraL575k16h16 16 16 36073 0 11031 :=
  ChainAt.cons partextraL575k16h16_41 (ChainAt.endAt partextraL575k16h16_42)

private theorem partextraL575k16h16_43 : entry false policyextraL575k16h16 16 16 58974 57978 5 951171 11031 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_44 : entry false policyextraL575k16h16 16 16 57978 56516 4 800001742516 11031 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_45 : entry false policyextraL575k16h16 16 16 56516 54023 4 806379736042 11031 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_46 : entry false policyextraL575k16h16 16 16 54023 49902 4 817305724620 11031 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_47 : entry false policyextraL575k16h16 16 16 49902 42948 4 835509704584 11031 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_48 : entry false policyextraL575k16h16 16 16 42948 31131 4 866655666930 11031 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_49 : entry false policyextraL575k16h16 16 16 31131 10416 4 920879587514 11031 22063 = true := by
  decide +kernel

private theorem partextraL575k16h16_50 : entry false policyextraL575k16h16 16 16 10416 0 2 306946 11031 22063 = true := by
  decide +kernel

private theorem chainextraL575k16h16_48 : ChainAt false policyextraL575k16h16 16 16 42948 11031 22063 :=
  ChainAt.cons partextraL575k16h16_48 (ChainAt.cons partextraL575k16h16_49 (ChainAt.endAt partextraL575k16h16_50))

private theorem chainextraL575k16h16_35 : ChainAt false policyextraL575k16h16 16 16 58974 0 22063 :=
  ChainAt.split (mid:=11031) (ChainAt.cons partextraL575k16h16_36 (ChainAt.cons partextraL575k16h16_37 (ChainAt.cons partextraL575k16h16_38 (ChainAt.cons partextraL575k16h16_39 (ChainAt.cons partextraL575k16h16_40 (chainextraL575k16h16_41)))))) (ChainAt.cons partextraL575k16h16_43 (ChainAt.cons partextraL575k16h16_44 (ChainAt.cons partextraL575k16h16_45 (ChainAt.cons partextraL575k16h16_46 (ChainAt.cons partextraL575k16h16_47 (chainextraL575k16h16_48))))))

private theorem partextraL575k16h16_51 : entry false policyextraL575k16h16 16 16 63491 62234 5 965351 22063 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_52 : entry false policyextraL575k16h16 16 16 62234 61262 5 954321 22063 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_53 : entry false policyextraL575k16h16 16 16 61262 60612 5 945699 22063 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_54 : entry false policyextraL575k16h16 16 16 60612 60153 5 939887 22063 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_55 : entry false policyextraL575k16h16 16 16 60153 59737 5 935761 22063 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_56 : entry false policyextraL575k16h16 16 16 59737 59449 5 932003 22063 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_58 : entry false policyextraL575k16h16 16 16 59449 58297 5 929393 22063 33095 = true := by
  decide +kernel

private theorem partextraL575k16h16_59 : entry false policyextraL575k16h16 16 16 58297 57469 5 918871 22063 33095 = true := by
  decide +kernel

private theorem partextraL575k16h16_60 : entry false policyextraL575k16h16 16 16 57469 56170 4 759709670938 22063 33095 = true := by
  decide +kernel

private theorem partextraL575k16h16_61 : entry false policyextraL575k16h16 16 16 56170 54010 4 765341664444 22063 33095 = true := by
  decide +kernel

private theorem partextraL575k16h16_62 : entry false policyextraL575k16h16 16 16 54010 50421 4 774743653292 22063 33095 = true := by
  decide +kernel

private theorem partextraL575k16h16_63 : entry false policyextraL575k16h16 16 16 50421 44342 4 790475633698 22063 33095 = true := by
  decide +kernel

private theorem partextraL575k16h16_64 : entry false policyextraL575k16h16 16 16 44342 33998 4 817433596938 22063 33095 = true := by
  decide +kernel

private theorem partextraL575k16h16_65 : entry false policyextraL575k16h16 16 16 33998 15952 4 864267520184 22063 33095 = true := by
  decide +kernel

private theorem partextraL575k16h16_66 : entry false policyextraL575k16h16 16 16 15952 0 2 332160 22063 33095 = true := by
  decide +kernel

private theorem chainextraL575k16h16_63 : ChainAt false policyextraL575k16h16 16 16 50421 22063 33095 :=
  ChainAt.cons partextraL575k16h16_63 (ChainAt.cons partextraL575k16h16_64 (ChainAt.cons partextraL575k16h16_65 (ChainAt.endAt partextraL575k16h16_66)))

private theorem partextraL575k16h16_67 : entry false policyextraL575k16h16 16 16 59449 58184 5 901339 33095 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_68 : entry false policyextraL575k16h16 16 16 58184 57249 5 889073 33095 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_69 : entry false policyextraL575k16h16 16 16 57249 56277 4 718381598266 33095 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_70 : entry false policyextraL575k16h16 16 16 56277 54675 4 722567592790 33095 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_71 : entry false policyextraL575k16h16 16 16 54675 52003 4 729485583526 33095 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_72 : entry false policyextraL575k16h16 16 16 52003 47528 4 741083567362 33095 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_73 : entry false policyextraL575k16h16 16 16 47528 39937 4 760673538018 33095 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_74 : entry false policyextraL575k16h16 16 16 39937 26804 4 794393479898 33095 44127 = true := by
  decide +kernel

private theorem partextraL575k16h16_75 : entry false policyextraL575k16h16 16 16 26804 3151 4 854291334950 33095 44127 = true := by
  decide +kernel

private theorem chainextraL575k16h16_76 : ChainAt false policyextraL575k16h16 16 16 3151 33095 44127 :=
  ChainAt.close (by decide +kernel : min 44127 (Maple.exteriorCost 3151) < 33095)

private theorem chainextraL575k16h16_72 : ChainAt false policyextraL575k16h16 16 16 52003 33095 44127 :=
  ChainAt.cons partextraL575k16h16_72 (ChainAt.cons partextraL575k16h16_73 (ChainAt.cons partextraL575k16h16_74 (ChainAt.cons partextraL575k16h16_75 (chainextraL575k16h16_76))))

private theorem chainextraL575k16h16_57 : ChainAt false policyextraL575k16h16 16 16 59449 22063 44127 :=
  ChainAt.split (mid:=33095) (ChainAt.cons partextraL575k16h16_58 (ChainAt.cons partextraL575k16h16_59 (ChainAt.cons partextraL575k16h16_60 (ChainAt.cons partextraL575k16h16_61 (ChainAt.cons partextraL575k16h16_62 (chainextraL575k16h16_63)))))) (ChainAt.cons partextraL575k16h16_67 (ChainAt.cons partextraL575k16h16_68 (ChainAt.cons partextraL575k16h16_69 (ChainAt.cons partextraL575k16h16_70 (ChainAt.cons partextraL575k16h16_71 (chainextraL575k16h16_72))))))

private theorem chainextraL575k16h16_28 : ChainAt false policyextraL575k16h16 16 16 63491 0 44127 :=
  ChainAt.split (mid:=22063) (ChainAt.cons partextraL575k16h16_29 (ChainAt.cons partextraL575k16h16_30 (ChainAt.cons partextraL575k16h16_31 (ChainAt.cons partextraL575k16h16_32 (ChainAt.cons partextraL575k16h16_33 (ChainAt.cons partextraL575k16h16_34 (chainextraL575k16h16_35))))))) (ChainAt.cons partextraL575k16h16_51 (ChainAt.cons partextraL575k16h16_52 (ChainAt.cons partextraL575k16h16_53 (ChainAt.cons partextraL575k16h16_54 (ChainAt.cons partextraL575k16h16_55 (ChainAt.cons partextraL575k16h16_56 (chainextraL575k16h16_57)))))))

private theorem chainextraL575k16h16_27 : ChainAt false policyextraL575k16h16 16 16 63773 0 44127 :=
  ChainAt.cons partextraL575k16h16_27 (chainextraL575k16h16_28)

private theorem partextraL575k16h16_77 : entry false policyextraL575k16h16 16 16 69259 67243 4 965707 44127 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_78 : entry false policyextraL575k16h16 16 16 67243 66143 4 947043 44127 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_79 : entry false policyextraL575k16h16 16 16 66143 65441 4 936685 44127 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_80 : entry false policyextraL575k16h16 16 16 65441 65072 4 930009 44127 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_82 : entry false policyextraL575k16h16 16 16 65072 63390 5 926477 44127 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_83 : entry false policyextraL575k16h16 16 16 63390 61991 5 910189 44127 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_84 : entry false policyextraL575k16h16 16 16 61991 60934 5 896389 44127 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_85 : entry false policyextraL575k16h16 16 16 60934 60156 5 885803 44127 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_86 : entry false policyextraL575k16h16 16 16 60156 59503 5 877921 44127 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_87 : entry false policyextraL575k16h16 16 16 59503 59003 5 871243 44127 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_88 : entry false policyextraL575k16h16 16 16 59003 58632 5 866091 44127 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_89 : entry false policyextraL575k16h16 16 16 58632 58379 5 862247 44127 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_90 : entry false policyextraL575k16h16 16 16 58379 58148 5 859613 44127 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_92 : entry false policyextraL575k16h16 16 16 58148 56998 5 857201 44127 55158 = true := by
  decide +kernel

private theorem partextraL575k16h16_93 : entry false policyextraL575k16h16 16 16 56998 56044 5 845077 44127 55158 = true := by
  decide +kernel

private theorem partextraL575k16h16_94 : entry false policyextraL575k16h16 16 16 56044 54673 4 681489516358 44127 55158 = true := by
  decide +kernel

private theorem partextraL575k16h16_95 : entry false policyextraL575k16h16 16 16 54673 52417 4 687371507320 44127 55158 = true := by
  decide +kernel

private theorem partextraL575k16h16_96 : entry false policyextraL575k16h16 16 16 52417 48624 4 697091491802 44127 55158 = true := by
  decide +kernel

private theorem partextraL575k16h16_97 : entry false policyextraL575k16h16 16 16 48624 42214 4 713551463648 44127 55158 = true := by
  decide +kernel

private theorem partextraL575k16h16_98 : entry false policyextraL575k16h16 16 16 42214 31122 4 741705408586 44127 55158 = true := by
  decide +kernel

private theorem partextraL575k16h16_99 : entry false policyextraL575k16h16 16 16 31122 11021 4 791489274544 44127 55158 = true := by
  decide +kernel

private theorem chainextraL575k16h16_100 : ChainAt false policyextraL575k16h16 16 16 11021 44127 55158 :=
  ChainAt.close (by decide +kernel : min 55158 (Maple.exteriorCost 11021) < 44127)

private theorem chainextraL575k16h16_95 : ChainAt false policyextraL575k16h16 16 16 54673 44127 55158 :=
  ChainAt.cons partextraL575k16h16_95 (ChainAt.cons partextraL575k16h16_96 (ChainAt.cons partextraL575k16h16_97 (ChainAt.cons partextraL575k16h16_98 (ChainAt.cons partextraL575k16h16_99 (chainextraL575k16h16_100)))))

private theorem partextraL575k16h16_101 : entry false policyextraL575k16h16 16 16 58148 56617 5 822325 55158 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_102 : entry false policyextraL575k16h16 16 16 56617 55309 5 804809 55158 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_103 : entry false policyextraL575k16h16 16 16 55309 53800 4 642771432254 55158 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_104 : entry false policyextraL575k16h16 16 16 53800 51302 4 649215420574 55158 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_105 : entry false policyextraL575k16h16 16 16 51302 47060 4 659929400134 55158 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_106 : entry false policyextraL575k16h16 16 16 47060 39757 4 678269361676 55158 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_107 : entry false policyextraL575k16h16 16 16 39757 26833 4 710277279584 55158 66190 = true := by
  decide +kernel

private theorem partextraL575k16h16_108 : entry false policyextraL575k16h16 16 16 26833 0 4 768352897954 55158 66190 = true := by
  decide +kernel

private theorem chainextraL575k16h16_104 : ChainAt false policyextraL575k16h16 16 16 53800 55158 66190 :=
  ChainAt.cons partextraL575k16h16_104 (ChainAt.cons partextraL575k16h16_105 (ChainAt.cons partextraL575k16h16_106 (ChainAt.cons partextraL575k16h16_107 (ChainAt.endAt partextraL575k16h16_108))))

private theorem chainextraL575k16h16_91 : ChainAt false policyextraL575k16h16 16 16 58148 44127 66190 :=
  ChainAt.split (mid:=55158) (ChainAt.cons partextraL575k16h16_92 (ChainAt.cons partextraL575k16h16_93 (ChainAt.cons partextraL575k16h16_94 (chainextraL575k16h16_95)))) (ChainAt.cons partextraL575k16h16_101 (ChainAt.cons partextraL575k16h16_102 (ChainAt.cons partextraL575k16h16_103 (chainextraL575k16h16_104))))

private theorem partextraL575k16h16_109 : entry false policyextraL575k16h16 16 16 65072 62881 5 863813 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_110 : entry false policyextraL575k16h16 16 16 62881 61034 5 839305 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_111 : entry false policyextraL575k16h16 16 16 61034 59500 5 817959 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_112 : entry false policyextraL575k16h16 16 16 59500 58192 5 799711 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_113 : entry false policyextraL575k16h16 16 16 58192 57122 5 783743 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_114 : entry false policyextraL575k16h16 16 16 57122 56156 5 770383 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_115 : entry false policyextraL575k16h16 16 16 56156 55277 5 758073 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_116 : entry false policyextraL575k16h16 16 16 55277 54503 5 746657 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_117 : entry false policyextraL575k16h16 16 16 54503 53865 5 736425 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_118 : entry false policyextraL575k16h16 16 16 53865 53322 5 727859 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_119 : entry false policyextraL575k16h16 16 16 53322 52874 5 720469 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_120 : entry false policyextraL575k16h16 16 16 52874 52405 5 714299 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_121 : entry false policyextraL575k16h16 16 16 52405 51960 5 707771 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_122 : entry false policyextraL575k16h16 16 16 51960 51399 4 615359316862 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_123 : entry false policyextraL575k16h16 16 16 51399 50438 4 617753311258 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_124 : entry false policyextraL575k16h16 16 16 50438 48716 4 621865301396 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_125 : entry false policyextraL575k16h16 16 16 48716 45833 4 629253282798 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_126 : entry false policyextraL575k16h16 16 16 45833 40949 4 641687248526 66190 88254 = true := by
  decide +kernel

private theorem partextraL575k16h16_127 : entry false policyextraL575k16h16 16 16 40949 30431 4 514784 66190 88254 = true := by
  decide +kernel

private theorem chainextraL575k16h16_128 : ChainAt false policyextraL575k16h16 16 16 30431 66190 88254 :=
  ChainAt.close (by decide +kernel : min 88254 (Maple.exteriorCost 30431) < 66190)

private theorem chainextraL575k16h16_122 : ChainAt false policyextraL575k16h16 16 16 51960 66190 88254 :=
  ChainAt.cons partextraL575k16h16_122 (ChainAt.cons partextraL575k16h16_123 (ChainAt.cons partextraL575k16h16_124 (ChainAt.cons partextraL575k16h16_125 (ChainAt.cons partextraL575k16h16_126 (ChainAt.cons partextraL575k16h16_127 (chainextraL575k16h16_128))))))

private theorem chainextraL575k16h16_81 : ChainAt false policyextraL575k16h16 16 16 65072 44127 88254 :=
  ChainAt.split (mid:=66190) (ChainAt.cons partextraL575k16h16_82 (ChainAt.cons partextraL575k16h16_83 (ChainAt.cons partextraL575k16h16_84 (ChainAt.cons partextraL575k16h16_85 (ChainAt.cons partextraL575k16h16_86 (ChainAt.cons partextraL575k16h16_87 (ChainAt.cons partextraL575k16h16_88 (ChainAt.cons partextraL575k16h16_89 (ChainAt.cons partextraL575k16h16_90 (chainextraL575k16h16_91)))))))))) (ChainAt.cons partextraL575k16h16_109 (ChainAt.cons partextraL575k16h16_110 (ChainAt.cons partextraL575k16h16_111 (ChainAt.cons partextraL575k16h16_112 (ChainAt.cons partextraL575k16h16_113 (ChainAt.cons partextraL575k16h16_114 (ChainAt.cons partextraL575k16h16_115 (ChainAt.cons partextraL575k16h16_116 (ChainAt.cons partextraL575k16h16_117 (ChainAt.cons partextraL575k16h16_118 (ChainAt.cons partextraL575k16h16_119 (ChainAt.cons partextraL575k16h16_120 (ChainAt.cons partextraL575k16h16_121 (chainextraL575k16h16_122))))))))))))))

private theorem chainextraL575k16h16_22 : ChainAt false policyextraL575k16h16 16 16 69259 0 88254 :=
  ChainAt.split (mid:=44127) (ChainAt.cons partextraL575k16h16_23 (ChainAt.cons partextraL575k16h16_24 (ChainAt.cons partextraL575k16h16_25 (ChainAt.cons partextraL575k16h16_26 (chainextraL575k16h16_27))))) (ChainAt.cons partextraL575k16h16_77 (ChainAt.cons partextraL575k16h16_78 (ChainAt.cons partextraL575k16h16_79 (ChainAt.cons partextraL575k16h16_80 (chainextraL575k16h16_81)))))

private theorem partextraL575k16h16_129 : entry false policyextraL575k16h16 16 16 80465 76499 4 963175 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_130 : entry false policyextraL575k16h16 16 16 76499 73457 4 921527 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_131 : entry false policyextraL575k16h16 16 16 73457 71202 4 887925 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_132 : entry false policyextraL575k16h16 16 16 71202 69387 4 861947 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_133 : entry false policyextraL575k16h16 16 16 69387 68004 4 840295 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_134 : entry false policyextraL575k16h16 16 16 68004 66805 5 823307 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_135 : entry false policyextraL575k16h16 16 16 66805 65484 5 808207 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_136 : entry false policyextraL575k16h16 16 16 65484 64194 5 791139 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_137 : entry false policyextraL575k16h16 16 16 64194 62827 5 773997 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_138 : entry false policyextraL575k16h16 16 16 62827 61323 5 755275 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_139 : entry false policyextraL575k16h16 16 16 61323 59690 5 733945 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_140 : entry false policyextraL575k16h16 16 16 59690 57852 5 709815 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_141 : entry false policyextraL575k16h16 16 16 57852 55755 5 681265 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_142 : entry false policyextraL575k16h16 16 16 55755 53274 5 646561 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_143 : entry false policyextraL575k16h16 16 16 53274 50376 5 601825 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_144 : entry false policyextraL575k16h16 16 16 50376 46505 5 542641 88254 1000000 = true := by
  decide +kernel

private theorem partextraL575k16h16_145 : entry false policyextraL575k16h16 16 16 46505 37116 4 555664999238 88254 1000000 = true := by
  decide +kernel

private theorem chainextraL575k16h16_146 : ChainAt false policyextraL575k16h16 16 16 37116 88254 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 37116) < 88254)

private theorem chainextraL575k16h16_140 : ChainAt false policyextraL575k16h16 16 16 59690 88254 1000000 :=
  ChainAt.cons partextraL575k16h16_140 (ChainAt.cons partextraL575k16h16_141 (ChainAt.cons partextraL575k16h16_142 (ChainAt.cons partextraL575k16h16_143 (ChainAt.cons partextraL575k16h16_144 (ChainAt.cons partextraL575k16h16_145 (chainextraL575k16h16_146))))))

private theorem chainextraL575k16h16_15 : ChainAt false policyextraL575k16h16 16 16 80465 0 1000000 :=
  ChainAt.split (mid:=88254) (ChainAt.cons partextraL575k16h16_16 (ChainAt.cons partextraL575k16h16_17 (ChainAt.cons partextraL575k16h16_18 (ChainAt.cons partextraL575k16h16_19 (ChainAt.cons partextraL575k16h16_20 (ChainAt.cons partextraL575k16h16_21 (chainextraL575k16h16_22))))))) (ChainAt.cons partextraL575k16h16_129 (ChainAt.cons partextraL575k16h16_130 (ChainAt.cons partextraL575k16h16_131 (ChainAt.cons partextraL575k16h16_132 (ChainAt.cons partextraL575k16h16_133 (ChainAt.cons partextraL575k16h16_134 (ChainAt.cons partextraL575k16h16_135 (ChainAt.cons partextraL575k16h16_136 (ChainAt.cons partextraL575k16h16_137 (ChainAt.cons partextraL575k16h16_138 (ChainAt.cons partextraL575k16h16_139 (chainextraL575k16h16_140))))))))))))

private theorem chainextraL575k16h16_13 : ChainAt false policyextraL575k16h16 16 16 81408 0 1000000 :=
  ChainAt.cons partextraL575k16h16_13 (ChainAt.cons partextraL575k16h16_14 (chainextraL575k16h16_15))

private theorem coverextraL575k16h16 : Covers false policyextraL575k16h16 16 16 :=
  ChainAt.cons partextraL575k16h16_0 (ChainAt.cons partextraL575k16h16_1 (ChainAt.cons partextraL575k16h16_2 (ChainAt.cons partextraL575k16h16_3 (ChainAt.cons partextraL575k16h16_4 (ChainAt.cons partextraL575k16h16_5 (ChainAt.cons partextraL575k16h16_6 (ChainAt.cons partextraL575k16h16_7 (ChainAt.cons partextraL575k16h16_8 (ChainAt.cons partextraL575k16h16_9 (ChainAt.cons partextraL575k16h16_10 (ChainAt.cons partextraL575k16h16_11 (ChainAt.cons partextraL575k16h16_12 (chainextraL575k16h16_13)))))))))))))

theorem rangeextraL575k16h16 : Section 575 582 16 16 :=
  section_of (k:=16) (H:=16) (N:=575) (M:=582) (p:=9708) (u:=100991) (P:=36350) coverextraL575k16h16 tollextraL575k16h16 gainextraL575k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
