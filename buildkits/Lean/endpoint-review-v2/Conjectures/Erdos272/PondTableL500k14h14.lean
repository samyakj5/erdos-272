module

public import Conjectures.Erdos272.PondLiteChain

/-! Refined column bounds for boards 500 to 518, witness sizes 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.PondLiteCheck
open Conjectures.Erdos272.ShortBound.PondCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL500k14h14 : Mid.Policy := ⟨500, 518, 37, 14, 10365, 100024, false⟩

private theorem gainL500k14h14 : WorstPoint.Gram.checkGain true 13 30509 500 19 = true := by
  decide +kernel

private theorem tollL500k14h14 : WorstPoint.crestToll policyL500k14h14 14 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL500k14h14_1 : entry false policyL500k14h14 14 14 254000 233440 2 1999 0 500000 = true := by
  decide +kernel

private theorem partL500k14h14_2 : entry false policyL500k14h14 14 14 233440 226497 3 1937627 0 500000 = true := by
  decide +kernel

private theorem partL500k14h14_3 : entry false policyL500k14h14 14 14 226497 222908 3 1908671 0 500000 = true := by
  decide +kernel

private theorem partL500k14h14_4 : entry false policyL500k14h14 14 14 222908 220659 3 1893527 0 500000 = true := by
  decide +kernel

private theorem partL500k14h14_6 : entry false policyL500k14h14 14 14 220659 204588 3 1883977 0 250000 = true := by
  decide +kernel

private theorem partL500k14h14_7 : entry false policyL500k14h14 14 14 204588 196537 3 1814259 0 250000 = true := by
  decide +kernel

private theorem partL500k14h14_8 : entry false policyL500k14h14 14 14 196537 192322 3 1778301 0 250000 = true := by
  decide +kernel

private theorem partL500k14h14_9 : entry false policyL500k14h14 14 14 192322 189478 3 1759183 0 250000 = true := by
  decide +kernel

private theorem partL500k14h14_11 : entry false policyL500k14h14 14 14 189478 176679 3 1746165 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_12 : entry false policyL500k14h14 14 14 176679 164953 3 1686331 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_13 : entry false policyL500k14h14 14 14 164953 155783 3 1629579 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_14 : entry false policyL500k14h14 14 14 155783 149158 3 1583777 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_15 : entry false policyL500k14h14 14 14 149158 144366 3 1549841 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_16 : entry false policyL500k14h14 14 14 144366 140901 3 1524823 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_17 : entry false policyL500k14h14 14 14 140901 137876 3 1506473 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_18 : entry false policyL500k14h14 14 14 137876 135113 3 1490269 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_19 : entry false policyL500k14h14 14 14 135113 133340 3 1475311 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_20 : entry false policyL500k14h14 14 14 133340 131399 3 1465633 0 125000 = true := by
  decide +kernel

private theorem partL500k14h14_22 : entry false policyL500k14h14 14 14 131399 120706 4 1454961 0 62500 = true := by
  decide +kernel

private theorem partL500k14h14_23 : entry false policyL500k14h14 14 14 120706 108329 4 1394713 0 62500 = true := by
  decide +kernel

private theorem partL500k14h14_24 : entry false policyL500k14h14 14 14 108329 93987 4 1321537 0 62500 = true := by
  decide +kernel

private theorem partL500k14h14_25 : entry false policyL500k14h14 14 14 93987 81823 4 1231293 0 62500 = true := by
  decide +kernel

private theorem partL500k14h14_26 : entry false policyL500k14h14 14 14 81823 73153 4 1149191 0 62500 = true := by
  decide +kernel

private theorem partL500k14h14_27 : entry false policyL500k14h14 14 14 73153 66931 4 1086875 0 62500 = true := by
  decide +kernel

private theorem partL500k14h14_28 : entry false policyL500k14h14 14 14 66931 62436 4 1039843 0 62500 = true := by
  decide +kernel

private theorem partL500k14h14_29 : entry false policyL500k14h14 14 14 62436 59332 4 1004489 0 62500 = true := by
  decide +kernel

private theorem partL500k14h14_30 : entry false policyL500k14h14 14 14 59332 57534 4 979329 0 62500 = true := by
  decide +kernel

private theorem partL500k14h14_32 : entry false policyL500k14h14 14 14 57534 53669 4 964451 0 31250 = true := by
  decide +kernel

private theorem partL500k14h14_33 : entry false policyL500k14h14 14 14 53669 51101 4 931665 0 31250 = true := by
  decide +kernel

private theorem partL500k14h14_34 : entry false policyL500k14h14 14 14 51101 49412 4 909223 0 31250 = true := by
  decide +kernel

private theorem partL500k14h14_36 : entry false policyL500k14h14 14 14 49412 47063 4 894155 0 15625 = true := by
  decide +kernel

private theorem partL500k14h14_37 : entry false policyL500k14h14 14 14 47063 45554 4 872763 0 15625 = true := by
  decide +kernel

private theorem partL500k14h14_39 : entry false policyL500k14h14 14 14 45554 43984 4 858737 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_40 : entry false policyL500k14h14 14 14 43984 43081 4 843897 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_41 : entry false policyL500k14h14 14 14 43081 42614 4 835241 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_42 : entry false policyL500k14h14 14 14 42614 42279 4 830729 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_43 : entry false policyL500k14h14 14 14 42279 42110 4 827477 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_44 : entry false policyL500k14h14 14 14 42110 42034 4 825831 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_45 : entry false policyL500k14h14 14 14 42034 42002 4 825089 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_46 : entry false policyL500k14h14 14 14 42002 41983 4 824777 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_47 : entry false policyL500k14h14 14 14 41983 41969 4 824593 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_48 : entry false policyL500k14h14 14 14 41969 41963 4 824455 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_49 : entry false policyL500k14h14 14 14 41963 41961 4 824397 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_50 : entry false policyL500k14h14 14 14 41961 41960 4 824377 0 7812 = true := by
  decide +kernel

private theorem partL500k14h14_52 : entry false policyL500k14h14 14 14 41960 41503 4 902441726806 0 3906 = true := by
  decide +kernel

private theorem partL500k14h14_53 : entry false policyL500k14h14 14 14 41503 40596 4 904515724406 0 3906 = true := by
  decide +kernel

private theorem partL500k14h14_54 : entry false policyL500k14h14 14 14 40596 38778 4 908637719574 0 3906 = true := by
  decide +kernel

private theorem partL500k14h14_55 : entry false policyL500k14h14 14 14 38778 35282 4 916929709614 0 3906 = true := by
  decide +kernel

private theorem partL500k14h14_56 : entry false policyL500k14h14 14 14 35282 28404 4 932987689328 0 3906 = true := by
  decide +kernel

private theorem partL500k14h14_57 : entry false policyL500k14h14 14 14 28404 14596 4 965021644160 0 3906 = true := by
  decide +kernel

private theorem partL500k14h14_58 : entry false policyL500k14h14 14 14 14596 0 2 1135985624240 0 3906 = true := by
  decide +kernel

private theorem chainL500k14h14_55 : ChainAt false policyL500k14h14 14 14 38778 0 3906 :=
  ChainAt.cons partL500k14h14_55 (ChainAt.cons partL500k14h14_56 (ChainAt.cons partL500k14h14_57 (ChainAt.endAt partL500k14h14_58)))

private theorem partL500k14h14_59 : entry false policyL500k14h14 14 14 41960 41375 4 887123700044 3906 7812 = true := by
  decide +kernel

private theorem partL500k14h14_60 : entry false policyL500k14h14 14 14 41375 40215 4 889771696820 3906 7812 = true := by
  decide +kernel

private theorem partL500k14h14_61 : entry false policyL500k14h14 14 14 40215 37944 4 895031690308 3906 7812 = true := by
  decide +kernel

private theorem partL500k14h14_62 : entry false policyL500k14h14 14 14 37944 33497 4 905377677080 3906 7812 = true := by
  decide +kernel

private theorem partL500k14h14_63 : entry false policyL500k14h14 14 14 33497 24699 4 925815649096 3906 7812 = true := by
  decide +kernel

private theorem partL500k14h14_64 : entry false policyL500k14h14 14 14 24699 6768 4 966979583112 3906 7812 = true := by
  decide +kernel

private theorem partL500k14h14_65 : entry false policyL500k14h14 14 14 6768 0 2 290484 3906 7812 = true := by
  decide +kernel

private theorem chainL500k14h14_62 : ChainAt false policyL500k14h14 14 14 37944 3906 7812 :=
  ChainAt.cons partL500k14h14_62 (ChainAt.cons partL500k14h14_63 (ChainAt.cons partL500k14h14_64 (ChainAt.endAt partL500k14h14_65)))

private theorem chainL500k14h14_51 : ChainAt false policyL500k14h14 14 14 41960 0 7812 :=
  ChainAt.split (mid:=3906) (ChainAt.cons partL500k14h14_52 (ChainAt.cons partL500k14h14_53 (ChainAt.cons partL500k14h14_54 (chainL500k14h14_55)))) (ChainAt.cons partL500k14h14_59 (ChainAt.cons partL500k14h14_60 (ChainAt.cons partL500k14h14_61 (chainL500k14h14_62))))

private theorem chainL500k14h14_41 : ChainAt false policyL500k14h14 14 14 43081 0 7812 :=
  ChainAt.cons partL500k14h14_41 (ChainAt.cons partL500k14h14_42 (ChainAt.cons partL500k14h14_43 (ChainAt.cons partL500k14h14_44 (ChainAt.cons partL500k14h14_45 (ChainAt.cons partL500k14h14_46 (ChainAt.cons partL500k14h14_47 (ChainAt.cons partL500k14h14_48 (ChainAt.cons partL500k14h14_49 (ChainAt.cons partL500k14h14_50 (chainL500k14h14_51))))))))))

private theorem partL500k14h14_66 : entry false policyL500k14h14 14 14 45554 43902 4 837089 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_67 : entry false policyL500k14h14 14 14 43902 43016 4 820739 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_68 : entry false policyL500k14h14 14 14 43016 42475 4 811831 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_69 : entry false policyL500k14h14 14 14 42475 42110 4 806341 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_70 : entry false policyL500k14h14 14 14 42110 41946 4 802615 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_71 : entry false policyL500k14h14 14 14 41946 41864 4 800937 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_72 : entry false policyL500k14h14 14 14 41864 41781 4 800095 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_73 : entry false policyL500k14h14 14 14 41781 41746 4 799243 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_74 : entry false policyL500k14h14 14 14 41746 41732 4 798883 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_75 : entry false policyL500k14h14 14 14 41732 41714 4 798739 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_76 : entry false policyL500k14h14 14 14 41714 41706 4 798555 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_77 : entry false policyL500k14h14 14 14 41706 41703 4 798471 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_78 : entry false policyL500k14h14 14 14 41703 41701 4 798441 7812 15625 = true := by
  decide +kernel

private theorem partL500k14h14_80 : entry false policyL500k14h14 14 14 41701 40759 4 873005671424 7812 11718 = true := by
  decide +kernel

private theorem partL500k14h14_81 : entry false policyL500k14h14 14 14 40759 38883 4 877261665930 7812 11718 = true := by
  decide +kernel

private theorem partL500k14h14_82 : entry false policyL500k14h14 14 14 38883 35284 4 885767654640 7812 11718 = true := by
  decide +kernel

private theorem partL500k14h14_83 : entry false policyL500k14h14 14 14 35284 28160 4 902201631550 7812 11718 = true := by
  decide +kernel

private theorem partL500k14h14_84 : entry false policyL500k14h14 14 14 28160 13771 4 935199578966 7812 11718 = true := by
  decide +kernel

private theorem partL500k14h14_85 : entry false policyL500k14h14 14 14 13771 0 2 1108185526406 7812 11718 = true := by
  decide +kernel

private theorem chainL500k14h14_82 : ChainAt false policyL500k14h14 14 14 38883 7812 11718 :=
  ChainAt.cons partL500k14h14_82 (ChainAt.cons partL500k14h14_83 (ChainAt.cons partL500k14h14_84 (ChainAt.endAt partL500k14h14_85)))

private theorem partL500k14h14_86 : entry false policyL500k14h14 14 14 41701 40645 4 857747643824 11718 15625 = true := by
  decide +kernel

private theorem partL500k14h14_87 : entry false policyL500k14h14 14 14 40645 38534 4 862505637350 11718 15625 = true := by
  decide +kernel

private theorem partL500k14h14_88 : entry false policyL500k14h14 14 14 38534 34405 4 872057623922 11718 15625 = true := by
  decide +kernel

private theorem partL500k14h14_89 : entry false policyL500k14h14 14 14 34405 26225 4 890889595554 11718 15625 = true := by
  decide +kernel

private theorem partL500k14h14_90 : entry false policyL500k14h14 14 14 26225 9608 4 928813528568 11718 15625 = true := by
  decide +kernel

private theorem partL500k14h14_91 : entry false policyL500k14h14 14 14 9608 0 2 274472 11718 15625 = true := by
  decide +kernel

private theorem chainL500k14h14_88 : ChainAt false policyL500k14h14 14 14 38534 11718 15625 :=
  ChainAt.cons partL500k14h14_88 (ChainAt.cons partL500k14h14_89 (ChainAt.cons partL500k14h14_90 (ChainAt.endAt partL500k14h14_91)))

private theorem chainL500k14h14_79 : ChainAt false policyL500k14h14 14 14 41701 7812 15625 :=
  ChainAt.split (mid:=11718) (ChainAt.cons partL500k14h14_80 (ChainAt.cons partL500k14h14_81 (chainL500k14h14_82))) (ChainAt.cons partL500k14h14_86 (ChainAt.cons partL500k14h14_87 (chainL500k14h14_88)))

private theorem chainL500k14h14_68 : ChainAt false policyL500k14h14 14 14 43016 7812 15625 :=
  ChainAt.cons partL500k14h14_68 (ChainAt.cons partL500k14h14_69 (ChainAt.cons partL500k14h14_70 (ChainAt.cons partL500k14h14_71 (ChainAt.cons partL500k14h14_72 (ChainAt.cons partL500k14h14_73 (ChainAt.cons partL500k14h14_74 (ChainAt.cons partL500k14h14_75 (ChainAt.cons partL500k14h14_76 (ChainAt.cons partL500k14h14_77 (ChainAt.cons partL500k14h14_78 (chainL500k14h14_79)))))))))))

private theorem chainL500k14h14_38 : ChainAt false policyL500k14h14 14 14 45554 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons partL500k14h14_39 (ChainAt.cons partL500k14h14_40 (chainL500k14h14_41))) (ChainAt.cons partL500k14h14_66 (ChainAt.cons partL500k14h14_67 (chainL500k14h14_68)))

private theorem partL500k14h14_92 : entry false policyL500k14h14 14 14 49412 46975 4 852689 15625 31250 = true := by
  decide +kernel

private theorem partL500k14h14_93 : entry false policyL500k14h14 14 14 46975 45423 4 828449 15625 31250 = true := by
  decide +kernel

private theorem partL500k14h14_95 : entry false policyL500k14h14 14 14 45423 43722 4 812619 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_96 : entry false policyL500k14h14 14 14 43722 42798 4 794887 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_97 : entry false policyL500k14h14 14 14 42798 42283 4 785081 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_98 : entry false policyL500k14h14 14 14 42283 41898 4 779559 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_99 : entry false policyL500k14h14 14 14 41898 41670 4 775403 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_100 : entry false policyL500k14h14 14 14 41670 41527 4 772931 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_101 : entry false policyL500k14h14 14 14 41527 41321 4 843299614674 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_102 : entry false policyL500k14h14 14 14 41321 40922 4 844225613354 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_103 : entry false policyL500k14h14 14 14 40922 40104 4 846017610778 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_104 : entry false policyL500k14h14 14 14 40104 38551 4 849701605424 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_105 : entry false policyL500k14h14 14 14 38551 35520 4 856713594954 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_106 : entry false policyL500k14h14 14 14 35520 29601 4 870479573284 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_107 : entry false policyL500k14h14 14 14 29601 17796 4 897677525190 15625 23437 = true := by
  decide +kernel

private theorem partL500k14h14_108 : entry false policyL500k14h14 14 14 17796 0 3 1003605440744 15625 23437 = true := by
  decide +kernel

private theorem chainL500k14h14_97 : ChainAt false policyL500k14h14 14 14 42798 15625 23437 :=
  ChainAt.cons partL500k14h14_97 (ChainAt.cons partL500k14h14_98 (ChainAt.cons partL500k14h14_99 (ChainAt.cons partL500k14h14_100 (ChainAt.cons partL500k14h14_101 (ChainAt.cons partL500k14h14_102 (ChainAt.cons partL500k14h14_103 (ChainAt.cons partL500k14h14_104 (ChainAt.cons partL500k14h14_105 (ChainAt.cons partL500k14h14_106 (ChainAt.cons partL500k14h14_107 (ChainAt.endAt partL500k14h14_108)))))))))))

private theorem partL500k14h14_109 : entry false policyL500k14h14 14 14 45423 42179 4 787721 23437 31250 = true := by
  decide +kernel

private theorem partL500k14h14_110 : entry false policyL500k14h14 14 14 42179 40215 4 751565 23437 31250 = true := by
  decide +kernel

private theorem partL500k14h14_111 : entry false policyL500k14h14 14 14 40215 37292 4 818807547542 23437 31250 = true := by
  decide +kernel

private theorem partL500k14h14_112 : entry false policyL500k14h14 14 14 37292 31600 4 831953525210 23437 31250 = true := by
  decide +kernel

private theorem partL500k14h14_113 : entry false policyL500k14h14 14 14 31600 20245 4 857837475662 23437 31250 = true := by
  decide +kernel

private theorem partL500k14h14_114 : entry false policyL500k14h14 14 14 20245 0 3 960345384538 23437 31250 = true := by
  decide +kernel

private theorem chainL500k14h14_111 : ChainAt false policyL500k14h14 14 14 40215 23437 31250 :=
  ChainAt.cons partL500k14h14_111 (ChainAt.cons partL500k14h14_112 (ChainAt.cons partL500k14h14_113 (ChainAt.endAt partL500k14h14_114)))

private theorem chainL500k14h14_94 : ChainAt false policyL500k14h14 14 14 45423 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons partL500k14h14_95 (ChainAt.cons partL500k14h14_96 (chainL500k14h14_97))) (ChainAt.cons partL500k14h14_109 (ChainAt.cons partL500k14h14_110 (chainL500k14h14_111)))

private theorem chainL500k14h14_35 : ChainAt false policyL500k14h14 14 14 49412 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons partL500k14h14_36 (ChainAt.cons partL500k14h14_37 (chainL500k14h14_38))) (ChainAt.cons partL500k14h14_92 (ChainAt.cons partL500k14h14_93 (chainL500k14h14_94)))

private theorem partL500k14h14_115 : entry false policyL500k14h14 14 14 57534 52086 4 888751 31250 62500 = true := by
  decide +kernel

private theorem partL500k14h14_116 : entry false policyL500k14h14 14 14 52086 48441 4 833845 31250 62500 = true := by
  decide +kernel

private theorem partL500k14h14_117 : entry false policyL500k14h14 14 14 48441 46040 4 794799 31250 62500 = true := by
  decide +kernel

private theorem partL500k14h14_118 : entry false policyL500k14h14 14 14 46040 44572 4 767893 31250 62500 = true := by
  decide +kernel

private theorem partL500k14h14_120 : entry false policyL500k14h14 14 14 44572 42241 4 750919 31250 46875 = true := by
  decide +kernel

private theorem partL500k14h14_122 : entry false policyL500k14h14 14 14 42241 40185 4 723065 31250 39062 = true := by
  decide +kernel

private theorem partL500k14h14_123 : entry false policyL500k14h14 14 14 40185 37047 4 788673486146 31250 39062 = true := by
  decide +kernel

private theorem partL500k14h14_124 : entry false policyL500k14h14 14 14 37047 30877 4 802717458994 31250 39062 = true := by
  decide +kernel

private theorem partL500k14h14_125 : entry false policyL500k14h14 14 14 30877 18471 4 830657396090 31250 39062 = true := by
  decide +kernel

private theorem partL500k14h14_126 : entry false policyL500k14h14 14 14 18471 0 3 289858 31250 39062 = true := by
  decide +kernel

private theorem chainL500k14h14_124 : ChainAt false policyL500k14h14 14 14 37047 31250 39062 :=
  ChainAt.cons partL500k14h14_124 (ChainAt.cons partL500k14h14_125 (ChainAt.endAt partL500k14h14_126))

private theorem partL500k14h14_127 : entry false policyL500k14h14 14 14 42241 39552 4 690961 39062 46875 = true := by
  decide +kernel

private theorem partL500k14h14_128 : entry false policyL500k14h14 14 14 39552 35282 4 761341415814 39062 46875 = true := by
  decide +kernel

private theorem partL500k14h14_129 : entry false policyL500k14h14 14 14 35282 26753 4 780407371586 39062 46875 = true := by
  decide +kernel

private theorem partL500k14h14_130 : entry false policyL500k14h14 14 14 26753 9127 4 819115251030 39062 46875 = true := by
  decide +kernel

private theorem chainL500k14h14_131 : ChainAt false policyL500k14h14 14 14 9127 39062 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 9127) < 39062)

private theorem chainL500k14h14_129 : ChainAt false policyL500k14h14 14 14 35282 39062 46875 :=
  ChainAt.cons partL500k14h14_129 (ChainAt.cons partL500k14h14_130 (chainL500k14h14_131))

private theorem chainL500k14h14_121 : ChainAt false policyL500k14h14 14 14 42241 31250 46875 :=
  ChainAt.split (mid:=39062) (ChainAt.cons partL500k14h14_122 (ChainAt.cons partL500k14h14_123 (chainL500k14h14_124))) (ChainAt.cons partL500k14h14_127 (ChainAt.cons partL500k14h14_128 (chainL500k14h14_129)))

private theorem partL500k14h14_132 : entry false policyL500k14h14 14 14 44572 40575 4 687769 46875 62500 = true := by
  decide +kernel

private theorem partL500k14h14_133 : entry false policyL500k14h14 14 14 40575 38010 4 630719 46875 62500 = true := by
  decide +kernel

private theorem partL500k14h14_134 : entry false policyL500k14h14 14 14 38010 33704 4 738131328764 46875 62500 = true := by
  decide +kernel

private theorem partL500k14h14_135 : entry false policyL500k14h14 14 14 33704 25134 4 757335272082 46875 62500 = true := by
  decide +kernel

private theorem partL500k14h14_136 : entry false policyL500k14h14 14 14 25134 2434 4 796181084492 46875 62500 = true := by
  decide +kernel

private theorem chainL500k14h14_137 : ChainAt false policyL500k14h14 14 14 2434 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 2434) < 46875)

private theorem chainL500k14h14_136 : ChainAt false policyL500k14h14 14 14 25134 46875 62500 :=
  ChainAt.cons partL500k14h14_136 (chainL500k14h14_137)

private theorem chainL500k14h14_119 : ChainAt false policyL500k14h14 14 14 44572 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons partL500k14h14_120 (chainL500k14h14_121)) (ChainAt.cons partL500k14h14_132 (ChainAt.cons partL500k14h14_133 (ChainAt.cons partL500k14h14_134 (ChainAt.cons partL500k14h14_135 (chainL500k14h14_136)))))

private theorem chainL500k14h14_31 : ChainAt false policyL500k14h14 14 14 57534 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL500k14h14_32 (ChainAt.cons partL500k14h14_33 (ChainAt.cons partL500k14h14_34 (chainL500k14h14_35)))) (ChainAt.cons partL500k14h14_115 (ChainAt.cons partL500k14h14_116 (ChainAt.cons partL500k14h14_117 (ChainAt.cons partL500k14h14_118 (chainL500k14h14_119)))))

private theorem chainL500k14h14_27 : ChainAt false policyL500k14h14 14 14 73153 0 62500 :=
  ChainAt.cons partL500k14h14_27 (ChainAt.cons partL500k14h14_28 (ChainAt.cons partL500k14h14_29 (ChainAt.cons partL500k14h14_30 (chainL500k14h14_31))))

private theorem partL500k14h14_138 : entry false policyL500k14h14 14 14 131399 113249 4 1402011 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_139 : entry false policyL500k14h14 14 14 113249 96035 4 1282221 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_140 : entry false policyL500k14h14 14 14 96035 80933 4 1155763 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_141 : entry false policyL500k14h14 14 14 80933 69086 4 1030309 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_142 : entry false policyL500k14h14 14 14 69086 60649 4 918039 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_143 : entry false policyL500k14h14 14 14 60649 55046 4 827145 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_144 : entry false policyL500k14h14 14 14 55046 50801 4 759575 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_145 : entry false policyL500k14h14 14 14 50801 46954 4 703099 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_146 : entry false policyL500k14h14 14 14 46954 43401 4 646615 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_147 : entry false policyL500k14h14 14 14 43401 39965 4 588305 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_148 : entry false policyL500k14h14 14 14 39965 36972 4 523785 62500 125000 = true := by
  decide +kernel

private theorem partL500k14h14_149 : entry false policyL500k14h14 14 14 36972 29706 4 682921140300 62500 125000 = true := by
  decide +kernel

private theorem chainL500k14h14_150 : ChainAt false policyL500k14h14 14 14 29706 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 29706) < 62500)

private theorem chainL500k14h14_143 : ChainAt false policyL500k14h14 14 14 60649 62500 125000 :=
  ChainAt.cons partL500k14h14_143 (ChainAt.cons partL500k14h14_144 (ChainAt.cons partL500k14h14_145 (ChainAt.cons partL500k14h14_146 (ChainAt.cons partL500k14h14_147 (ChainAt.cons partL500k14h14_148 (ChainAt.cons partL500k14h14_149 (chainL500k14h14_150)))))))

private theorem chainL500k14h14_21 : ChainAt false policyL500k14h14 14 14 131399 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL500k14h14_22 (ChainAt.cons partL500k14h14_23 (ChainAt.cons partL500k14h14_24 (ChainAt.cons partL500k14h14_25 (ChainAt.cons partL500k14h14_26 (chainL500k14h14_27)))))) (ChainAt.cons partL500k14h14_138 (ChainAt.cons partL500k14h14_139 (ChainAt.cons partL500k14h14_140 (ChainAt.cons partL500k14h14_141 (ChainAt.cons partL500k14h14_142 (chainL500k14h14_143))))))

private theorem chainL500k14h14_13 : ChainAt false policyL500k14h14 14 14 164953 0 125000 :=
  ChainAt.cons partL500k14h14_13 (ChainAt.cons partL500k14h14_14 (ChainAt.cons partL500k14h14_15 (ChainAt.cons partL500k14h14_16 (ChainAt.cons partL500k14h14_17 (ChainAt.cons partL500k14h14_18 (ChainAt.cons partL500k14h14_19 (ChainAt.cons partL500k14h14_20 (chainL500k14h14_21))))))))

private theorem partL500k14h14_151 : entry false policyL500k14h14 14 14 189478 171384 3 1702119 125000 250000 = true := by
  decide +kernel

private theorem partL500k14h14_152 : entry false policyL500k14h14 14 14 171384 155911 3 1598373 125000 250000 = true := by
  decide +kernel

private theorem partL500k14h14_153 : entry false policyL500k14h14 14 14 155911 143688 3 1502831 125000 250000 = true := by
  decide +kernel

private theorem partL500k14h14_154 : entry false policyL500k14h14 14 14 143688 127392 3 1421839 125000 250000 = true := by
  decide +kernel

private theorem partL500k14h14_155 : entry false policyL500k14h14 14 14 127392 114261 4 1304179 125000 250000 = true := by
  decide +kernel

private theorem partL500k14h14_156 : entry false policyL500k14h14 14 14 114261 101336 4 1198759 125000 250000 = true := by
  decide +kernel

private theorem partL500k14h14_157 : entry false policyL500k14h14 14 14 101336 87834 4 1081969 125000 250000 = true := by
  decide +kernel

private theorem partL500k14h14_158 : entry false policyL500k14h14 14 14 87834 73023 4 938993 125000 250000 = true := by
  decide +kernel

private theorem partL500k14h14_159 : entry false policyL500k14h14 14 14 73023 57423 4 735489 125000 250000 = true := by
  decide +kernel

private theorem chainL500k14h14_160 : ChainAt false policyL500k14h14 14 14 57423 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 57423) < 125000)

private theorem chainL500k14h14_153 : ChainAt false policyL500k14h14 14 14 155911 125000 250000 :=
  ChainAt.cons partL500k14h14_153 (ChainAt.cons partL500k14h14_154 (ChainAt.cons partL500k14h14_155 (ChainAt.cons partL500k14h14_156 (ChainAt.cons partL500k14h14_157 (ChainAt.cons partL500k14h14_158 (ChainAt.cons partL500k14h14_159 (chainL500k14h14_160)))))))

private theorem chainL500k14h14_10 : ChainAt false policyL500k14h14 14 14 189478 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL500k14h14_11 (ChainAt.cons partL500k14h14_12 (chainL500k14h14_13))) (ChainAt.cons partL500k14h14_151 (ChainAt.cons partL500k14h14_152 (chainL500k14h14_153)))

private theorem partL500k14h14_161 : entry false policyL500k14h14 14 14 220659 191934 3 1839373 250000 500000 = true := by
  decide +kernel

private theorem partL500k14h14_162 : entry false policyL500k14h14 14 14 191934 179946 3 1654325 250000 500000 = true := by
  decide +kernel

private theorem partL500k14h14_163 : entry false policyL500k14h14 14 14 179946 165343 3 1567611 250000 500000 = true := by
  decide +kernel

private theorem partL500k14h14_164 : entry false policyL500k14h14 14 14 165343 142564 3 1451305 250000 500000 = true := by
  decide +kernel

private theorem partL500k14h14_165 : entry false policyL500k14h14 14 14 142564 118558 4 1233715 250000 500000 = true := by
  decide +kernel

private theorem partL500k14h14_166 : entry false policyL500k14h14 14 14 118558 84828 4 888313 250000 500000 = true := by
  decide +kernel

private theorem chainL500k14h14_167 : ChainAt false policyL500k14h14 14 14 84828 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 84828) < 250000)

private theorem chainL500k14h14_5 : ChainAt false policyL500k14h14 14 14 220659 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL500k14h14_6 (ChainAt.cons partL500k14h14_7 (ChainAt.cons partL500k14h14_8 (ChainAt.cons partL500k14h14_9 (chainL500k14h14_10))))) (ChainAt.cons partL500k14h14_161 (ChainAt.cons partL500k14h14_162 (ChainAt.cons partL500k14h14_163 (ChainAt.cons partL500k14h14_164 (ChainAt.cons partL500k14h14_165 (ChainAt.cons partL500k14h14_166 (chainL500k14h14_167)))))))

private theorem partL500k14h14_168 : entry false policyL500k14h14 14 14 254000 210393 3 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL500k14h14_169 : entry false policyL500k14h14 14 14 210393 162988 3 1610219 500000 1000000 = true := by
  decide +kernel

private theorem chainL500k14h14_170 : ChainAt false policyL500k14h14 14 14 162988 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 162988) < 500000)

private theorem chainL500k14h14_0 : ChainAt false policyL500k14h14 14 14 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL500k14h14_1 (ChainAt.cons partL500k14h14_2 (ChainAt.cons partL500k14h14_3 (ChainAt.cons partL500k14h14_4 (chainL500k14h14_5))))) (ChainAt.cons partL500k14h14_168 (ChainAt.cons partL500k14h14_169 (chainL500k14h14_170)))

private theorem coverL500k14h14 : Covers false policyL500k14h14 14 14 :=
  chainL500k14h14_0

theorem rangeL500k14h14 : Section 500 518 14 14 :=
  section_of (N:=500) (M:=518) (k:=14) (H:=14) (p:=10365) (u:=100024) (P:=30509) coverL500k14h14 tollL500k14h14 gainL500k14h14
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.PondLiteCheck
