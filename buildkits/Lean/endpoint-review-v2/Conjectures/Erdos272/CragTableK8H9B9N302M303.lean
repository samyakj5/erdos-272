module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 302 through 303, with avoiders of sizes 8 to 8 and 9 to 9. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
namespace Crag
open WorstPoint ShortBound Holes
variable {n : ℕ} {c x : ℤ} {F : Family} {B Y : Block}

set_option maxRecDepth 64000
set_option maxHeartbeats 150000000


private theorem part_1 : entry 302 303 9 8 8 9 1065704 996592 25814 254000 241477 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 302 303 9 8 8 9 1065704 996592 25814 241477 237653 0 2 986141 0 500000 = true := by
  decide +kernel

private theorem part_4 : entry 302 303 9 8 8 9 1065704 996592 25814 237653 219166 0 2 978328 0 250000 = true := by
  decide +kernel

private theorem part_5 : entry 302 303 9 8 8 9 1065704 996592 25814 219166 208492 0 2 939638 0 250000 = true := by
  decide +kernel

private theorem part_6 : entry 302 303 9 8 8 9 1065704 996592 25814 208492 202945 0 2 916553 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 302 303 9 8 8 9 1065704 996592 25814 202945 200135 0 2 904323 0 250000 = true := by
  decide +kernel

private theorem part_9 : entry 302 303 9 8 8 9 1065704 996592 25814 200135 188938 0 2 898064 0 125000 = true := by
  decide +kernel

private theorem part_10 : entry 302 303 9 8 8 9 1065704 996592 25814 188938 182446 0 2 872674 0 125000 = true := by
  decide +kernel

private theorem part_11 : entry 302 303 9 8 8 9 1065704 996592 25814 182446 176503 0 2 857608 0 125000 = true := by
  decide +kernel

private theorem part_12 : entry 302 303 9 8 8 9 1065704 996592 25814 176503 172186 0 2 843580 0 125000 = true := by
  decide +kernel

private theorem part_13 : entry 302 303 9 8 8 9 1065704 996592 25814 172186 168554 0 2 833241 0 125000 = true := by
  decide +kernel

private theorem part_14 : entry 302 303 9 8 8 9 1065704 996592 25814 168554 164727 0 2 824441 0 125000 = true := by
  decide +kernel

private theorem part_15 : entry 302 303 9 8 8 9 1065704 996592 25814 164727 163134 0 2 815066 0 125000 = true := by
  decide +kernel

private theorem part_16 : entry 302 303 9 8 8 9 1065704 996592 25814 163134 160891 0 2 811132 0 125000 = true := by
  decide +kernel

private theorem part_18 : entry 302 303 9 8 8 9 1065704 996592 25814 160891 146765 0 2 805559 0 62500 = true := by
  decide +kernel

private theorem part_19 : entry 302 303 9 8 8 9 1065704 996592 25814 146765 133881 0 2 769533 0 62500 = true := by
  decide +kernel

private theorem part_20 : entry 302 303 9 8 8 9 1065704 996592 25814 133881 123201 0 2 735130 0 62500 = true := by
  decide +kernel

private theorem part_21 : entry 302 303 9 8 8 9 1065704 996592 25814 123201 109585 0 2 705335 0 62500 = true := by
  decide +kernel

private theorem part_22 : entry 302 303 9 8 8 9 1065704 996592 25814 109585 94752 0 2 665407 0 62500 = true := by
  decide +kernel

private theorem part_23 : entry 302 303 9 8 8 9 1065704 996592 25814 94752 82584 0 2 618971 0 62500 = true := by
  decide +kernel

private theorem part_24 : entry 302 303 9 8 8 9 1065704 996592 25814 82584 73109 0 2 578083 0 62500 = true := by
  decide +kernel

private theorem part_25 : entry 302 303 9 8 8 9 1065704 996592 25814 73109 66951 0 2 544108 0 62500 = true := by
  decide +kernel

private theorem part_26 : entry 302 303 9 8 8 9 1065704 996592 25814 66951 63299 0 2 520832 0 62500 = true := by
  decide +kernel

private theorem part_27 : entry 302 303 9 8 8 9 1065704 996592 25814 63299 61195 0 2 506520 0 62500 = true := by
  decide +kernel

private theorem part_29 : entry 302 303 9 8 8 9 1065704 996592 25814 61195 54670 0 2 498087 0 31250 = true := by
  decide +kernel

private theorem part_30 : entry 302 303 9 8 8 9 1065704 996592 25814 54670 51302 0 2 470967 0 31250 = true := by
  decide +kernel

private theorem part_31 : entry 302 303 9 8 8 9 1065704 996592 25814 51302 49568 0 2 456333 0 31250 = true := by
  decide +kernel

private theorem part_33 : entry 302 303 9 8 8 9 1065704 996592 25814 49568 44353 0 2 448612 0 15625 = true := by
  decide +kernel

private theorem part_34 : entry 302 303 9 8 8 9 1065704 996592 25814 44353 41953 0 2 424538 0 15625 = true := by
  decide +kernel

private theorem part_36 : entry 302 303 9 8 8 9 1065704 996592 25814 41953 37138 0 3 412983 0 7812 = true := by
  decide +kernel

private theorem part_37 : entry 302 303 9 8 8 9 1065704 996592 25814 37138 32775 0 3 388759 0 7812 = true := by
  decide +kernel

private theorem part_38 : entry 302 303 9 8 8 9 1065704 996592 25814 32775 28818 0 3 365412 0 7812 = true := by
  decide +kernel

private theorem part_39 : entry 302 303 9 8 8 9 1065704 996592 25814 28818 24986 2 3 342852 0 7812 = true := by
  decide +kernel

private theorem part_40 : entry 302 303 9 8 8 9 1065704 996592 25814 24986 20374 2 3 319474 0 7812 = true := by
  decide +kernel

private theorem part_41 : entry 302 303 9 8 8 9 1065704 996592 25814 20374 15505 2 3 288810 0 7812 = true := by
  decide +kernel

private theorem part_42 : entry 302 303 9 8 8 9 1065704 996592 25814 15505 10385 2 3 252373 0 7812 = true := by
  decide +kernel

private theorem part_43 : entry 302 303 9 8 8 9 1065704 996592 25814 10385 5213 2 3 207148 0 7812 = true := by
  decide +kernel

private theorem part_44 : entry 302 303 9 8 8 9 1065704 996592 25814 5213 2 2 3 147737 0 7812 = true := by
  decide +kernel

private theorem part_45 : entry 302 303 9 8 8 9 1065704 996592 25814 2 0 3 3 6163 0 7812 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 28818 0 7812 :=
  ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.cons part_44 (ChainAt.endAt part_45))))))

private theorem part_46 : entry 302 303 9 8 8 9 1065704 996592 25814 41953 39863 0 3 401338 7812 15625 = true := by
  decide +kernel

private theorem part_47 : entry 302 303 9 8 8 9 1065704 996592 25814 39863 38076 0 3 390474 7812 15625 = true := by
  decide +kernel

private theorem part_48 : entry 302 303 9 8 8 9 1065704 996592 25814 38076 36136 0 3 380932 7812 15625 = true := by
  decide +kernel

private theorem part_49 : entry 302 303 9 8 8 9 1065704 996592 25814 36136 34482 0 3 370286 7812 15625 = true := by
  decide +kernel

private theorem part_50 : entry 302 303 9 8 8 9 1065704 996592 25814 34482 32752 0 3 360954 7812 15625 = true := by
  decide +kernel

private theorem part_51 : entry 302 303 9 8 8 9 1065704 996592 25814 32752 31264 0 3 350919 7812 15625 = true := by
  decide +kernel

private theorem part_52 : entry 302 303 9 8 8 9 1065704 996592 25814 31264 29773 0 3 342044 7812 15625 = true := by
  decide +kernel

private theorem part_54 : entry 302 303 9 8 8 9 1065704 996592 25814 29773 27954 0 3 332906 7812 11718 = true := by
  decide +kernel

private theorem part_55 : entry 302 303 9 8 8 9 1065704 996592 25814 27954 26108 2 3 321393 7812 11718 = true := by
  decide +kernel

private theorem part_56 : entry 302 303 9 8 8 9 1065704 996592 25814 26108 23965 2 3 309256 7812 11718 = true := by
  decide +kernel

private theorem part_57 : entry 302 303 9 8 8 9 1065704 996592 25814 23965 21280 2 3 294514 7812 11718 = true := by
  decide +kernel

private theorem part_58 : entry 302 303 9 8 8 9 1065704 996592 25814 21280 18100 2 3 274883 7812 11718 = true := by
  decide +kernel

private theorem part_59 : entry 302 303 9 8 8 9 1065704 996592 25814 18100 14576 2 3 249552 7812 11718 = true := by
  decide +kernel

private theorem part_60 : entry 302 303 9 8 8 9 1065704 996592 25814 14576 10564 2 3 217886 7812 11718 = true := by
  decide +kernel

private theorem part_61 : entry 302 303 9 8 8 9 1065704 996592 25814 10564 6046 2 3 174527 7812 11718 = true := by
  decide +kernel

private theorem part_62 : entry 302 303 9 8 8 9 1065704 996592 25814 6046 636 2 3 103996 7812 11718 = true := by
  decide +kernel

private theorem chain_63 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 636 7812 11718 :=
  ChainAt.close (by decide +kernel : min 11718 (Maple.exteriorCost 636) < 7812)

private theorem chain_59 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 18100 7812 11718 :=
  ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.cons part_62 (chain_63))))

private theorem part_64 : entry 302 303 9 8 8 9 1065704 996592 25814 29773 27969 0 3 324557 11718 15625 = true := by
  decide +kernel

private theorem part_65 : entry 302 303 9 8 8 9 1065704 996592 25814 27969 26279 0 3 312672 11718 15625 = true := by
  decide +kernel

private theorem part_66 : entry 302 303 9 8 8 9 1065704 996592 25814 26279 24587 2 3 301090 11718 15625 = true := by
  decide +kernel

private theorem part_67 : entry 302 303 9 8 8 9 1065704 996592 25814 24587 22669 2 3 289004 11718 15625 = true := by
  decide +kernel

private theorem part_68 : entry 302 303 9 8 8 9 1065704 996592 25814 22669 20300 2 3 274624 11718 15625 = true := by
  decide +kernel

private theorem part_69 : entry 302 303 9 8 8 9 1065704 996592 25814 20300 17556 2 3 255679 11718 15625 = true := by
  decide +kernel

private theorem part_70 : entry 302 303 9 8 8 9 1065704 996592 25814 17556 14349 2 3 231675 11718 15625 = true := by
  decide +kernel

private theorem part_71 : entry 302 303 9 8 8 9 1065704 996592 25814 14349 10655 2 3 199707 11718 15625 = true := by
  decide +kernel

private theorem part_72 : entry 302 303 9 8 8 9 1065704 996592 25814 10655 6284 2 3 154054 11718 15625 = true := by
  decide +kernel

private theorem part_73 : entry 302 303 9 8 8 9 1065704 996592 25814 6284 0 2 3 57916 11718 15625 = true := by
  decide +kernel

private theorem chain_69 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 20300 11718 15625 :=
  ChainAt.cons part_69 (ChainAt.cons part_70 (ChainAt.cons part_71 (ChainAt.cons part_72 (ChainAt.endAt part_73))))

private theorem chain_53 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 29773 7812 15625 :=
  ChainAt.split (mid:=11718) (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.cons part_57 (ChainAt.cons part_58 (chain_59)))))) (ChainAt.cons part_64 (ChainAt.cons part_65 (ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (chain_69))))))

private theorem chain_49 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 36136 7812 15625 :=
  ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.cons part_52 (chain_53))))

private theorem chain_35 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 41953 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons part_36 (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39)))) (ChainAt.cons part_46 (ChainAt.cons part_47 (ChainAt.cons part_48 (chain_49))))

private theorem part_74 : entry 302 303 9 8 8 9 1065704 996592 25814 49568 47869 0 2 427941 15625 31250 = true := by
  decide +kernel

private theorem part_76 : entry 302 303 9 8 8 9 1065704 996592 25814 47869 46097 0 2 419547 15625 23437 = true := by
  decide +kernel

private theorem part_77 : entry 302 303 9 8 8 9 1065704 996592 25814 46097 44583 0 3 410600 15625 23437 = true := by
  decide +kernel

private theorem part_78 : entry 302 303 9 8 8 9 1065704 996592 25814 44583 42785 0 3 402790 15625 23437 = true := by
  decide +kernel

private theorem part_79 : entry 302 303 9 8 8 9 1065704 996592 25814 42785 41221 0 3 393304 15625 23437 = true := by
  decide +kernel

private theorem part_80 : entry 302 303 9 8 8 9 1065704 996592 25814 41221 39827 0 3 384853 15625 23437 = true := by
  decide +kernel

private theorem part_81 : entry 302 303 9 8 8 9 1065704 996592 25814 39827 38189 0 3 377152 15625 23437 = true := by
  decide +kernel

private theorem part_82 : entry 302 303 9 8 8 9 1065704 996592 25814 38189 36733 0 3 367887 15625 23437 = true := by
  decide +kernel

private theorem part_83 : entry 302 303 9 8 8 9 1065704 996592 25814 36733 35152 0 3 359439 15625 23437 = true := by
  decide +kernel

private theorem part_84 : entry 302 303 9 8 8 9 1065704 996592 25814 35152 33743 0 3 350022 15625 23437 = true := by
  decide +kernel

private theorem part_85 : entry 302 303 9 8 8 9 1065704 996592 25814 33743 32343 0 3 341397 15625 23437 = true := by
  decide +kernel

private theorem part_86 : entry 302 303 9 8 8 9 1065704 996592 25814 32343 31094 0 3 332593 15625 23437 = true := by
  decide +kernel

private theorem part_88 : entry 302 303 9 8 8 9 1065704 996592 25814 31094 29180 0 3 324525 15625 19531 = true := by
  decide +kernel

private theorem part_89 : entry 302 303 9 8 8 9 1065704 996592 25814 29180 27331 0 3 311729 15625 19531 = true := by
  decide +kernel

private theorem part_90 : entry 302 303 9 8 8 9 1065704 996592 25814 27331 25495 0 3 298813 15625 19531 = true := by
  decide +kernel

private theorem part_91 : entry 302 303 9 8 8 9 1065704 996592 25814 25495 24016 0 3 285369 15625 19531 = true := by
  decide +kernel

private theorem part_92 : entry 302 303 9 8 8 9 1065704 996592 25814 24016 22375 2 3 274024 15625 19531 = true := by
  decide +kernel

private theorem part_93 : entry 302 303 9 8 8 9 1065704 996592 25814 22375 20358 2 3 260815 15625 19531 = true := by
  decide +kernel

private theorem part_94 : entry 302 303 9 8 8 9 1065704 996592 25814 20358 17959 2 3 243517 15625 19531 = true := by
  decide +kernel

private theorem part_95 : entry 302 303 9 8 8 9 1065704 996592 25814 17959 15114 2 3 221024 15625 19531 = true := by
  decide +kernel

private theorem part_96 : entry 302 303 9 8 8 9 1065704 996592 25814 15114 11788 2 3 190570 15625 19531 = true := by
  decide +kernel

private theorem part_97 : entry 302 303 9 8 8 9 1065704 996592 25814 11788 7661 2 3 146027 15625 19531 = true := by
  decide +kernel

private theorem chain_98 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 7661 15625 19531 :=
  ChainAt.close (by decide +kernel : min 19531 (Maple.exteriorCost 7661) < 15625)

private theorem chain_90 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 27331 15625 19531 :=
  ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (ChainAt.cons part_93 (ChainAt.cons part_94 (ChainAt.cons part_95 (ChainAt.cons part_96 (ChainAt.cons part_97 (chain_98))))))))

private theorem part_99 : entry 302 303 9 8 8 9 1065704 996592 25814 31094 28081 0 3 315603 19531 23437 = true := by
  decide +kernel

private theorem part_100 : entry 302 303 9 8 8 9 1065704 996592 25814 28081 25269 0 3 294239 19531 23437 = true := by
  decide +kernel

private theorem part_101 : entry 302 303 9 8 8 9 1065704 996592 25814 25269 22734 0 3 272656 19531 23437 = true := by
  decide +kernel

private theorem part_102 : entry 302 303 9 8 8 9 1065704 996592 25814 22734 20347 2 3 251460 19531 23437 = true := by
  decide +kernel

private theorem part_103 : entry 302 303 9 8 8 9 1065704 996592 25814 20347 17418 2 3 229523 19531 23437 = true := by
  decide +kernel

private theorem part_104 : entry 302 303 9 8 8 9 1065704 996592 25814 17418 13673 2 3 198909 19531 23437 = true := by
  decide +kernel

private theorem part_105 : entry 302 303 9 8 8 9 1065704 996592 25814 13673 8864 2 3 149402 19531 23437 = true := by
  decide +kernel

private theorem chain_106 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 8864 19531 23437 :=
  ChainAt.close (by decide +kernel : min 23437 (Maple.exteriorCost 8864) < 19531)

private theorem chain_101 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 25269 19531 23437 :=
  ChainAt.cons part_101 (ChainAt.cons part_102 (ChainAt.cons part_103 (ChainAt.cons part_104 (ChainAt.cons part_105 (chain_106)))))

private theorem chain_87 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 31094 15625 23437 :=
  ChainAt.split (mid:=19531) (ChainAt.cons part_88 (ChainAt.cons part_89 (chain_90))) (ChainAt.cons part_99 (ChainAt.cons part_100 (chain_101)))

private theorem chain_80 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 41221 15625 23437 :=
  ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.cons part_82 (ChainAt.cons part_83 (ChainAt.cons part_84 (ChainAt.cons part_85 (ChainAt.cons part_86 (chain_87)))))))

private theorem part_107 : entry 302 303 9 8 8 9 1065704 996592 25814 47869 45739 0 2 407759 23437 31250 = true := by
  decide +kernel

private theorem part_108 : entry 302 303 9 8 8 9 1065704 996592 25814 45739 43515 0 3 396408 23437 31250 = true := by
  decide +kernel

private theorem part_109 : entry 302 303 9 8 8 9 1065704 996592 25814 43515 41497 0 3 384172 23437 31250 = true := by
  decide +kernel

private theorem part_110 : entry 302 303 9 8 8 9 1065704 996592 25814 41497 39222 0 3 372695 23437 31250 = true := by
  decide +kernel

private theorem part_111 : entry 302 303 9 8 8 9 1065704 996592 25814 39222 36744 0 3 359282 23437 31250 = true := by
  decide +kernel

private theorem part_112 : entry 302 303 9 8 8 9 1065704 996592 25814 36744 34072 0 3 344027 23437 31250 = true := by
  decide +kernel

private theorem part_113 : entry 302 303 9 8 8 9 1065704 996592 25814 34072 31624 0 3 326710 23437 31250 = true := by
  decide +kernel

private theorem part_114 : entry 302 303 9 8 8 9 1065704 996592 25814 31624 29167 0 3 309917 23437 31250 = true := by
  decide +kernel

private theorem part_115 : entry 302 303 9 8 8 9 1065704 996592 25814 29167 26690 0 3 291995 23437 31250 = true := by
  decide +kernel

private theorem part_116 : entry 302 303 9 8 8 9 1065704 996592 25814 26690 24226 0 3 272607 23437 31250 = true := by
  decide +kernel

private theorem part_117 : entry 302 303 9 8 8 9 1065704 996592 25814 24226 21815 0 3 251670 23437 31250 = true := by
  decide +kernel

private theorem part_118 : entry 302 303 9 8 8 9 1065704 996592 25814 21815 19410 0 3 229096 23437 31250 = true := by
  decide +kernel

private theorem part_119 : entry 302 303 9 8 8 9 1065704 996592 25814 19410 16827 2 3 203733 23437 31250 = true := by
  decide +kernel

private theorem part_120 : entry 302 303 9 8 8 9 1065704 996592 25814 16827 13198 2 3 171628 23437 31250 = true := by
  decide +kernel

private theorem part_121 : entry 302 303 9 8 8 9 1065704 996592 25814 13198 6644 2 3 107191 23437 31250 = true := by
  decide +kernel

private theorem chain_122 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 6644 23437 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 6644) < 23437)

private theorem chain_121 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 13198 23437 31250 :=
  ChainAt.cons part_121 (chain_122)

private theorem chain_111 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 39222 23437 31250 :=
  ChainAt.cons part_111 (ChainAt.cons part_112 (ChainAt.cons part_113 (ChainAt.cons part_114 (ChainAt.cons part_115 (ChainAt.cons part_116 (ChainAt.cons part_117 (ChainAt.cons part_118 (ChainAt.cons part_119 (ChainAt.cons part_120 (chain_121))))))))))

private theorem chain_75 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 47869 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons part_76 (ChainAt.cons part_77 (ChainAt.cons part_78 (ChainAt.cons part_79 (chain_80))))) (ChainAt.cons part_107 (ChainAt.cons part_108 (ChainAt.cons part_109 (ChainAt.cons part_110 (chain_111)))))

private theorem chain_32 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 49568 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons part_33 (ChainAt.cons part_34 (chain_35))) (ChainAt.cons part_74 (chain_75))

private theorem chain_29 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 61195 0 31250 :=
  ChainAt.cons part_29 (ChainAt.cons part_30 (ChainAt.cons part_31 (chain_32)))

private theorem part_123 : entry 302 303 9 8 8 9 1065704 996592 25814 61195 56519 0 2 462669 31250 62500 = true := by
  decide +kernel

private theorem part_124 : entry 302 303 9 8 8 9 1065704 996592 25814 56519 53928 0 2 440235 31250 62500 = true := by
  decide +kernel

private theorem part_125 : entry 302 303 9 8 8 9 1065704 996592 25814 53928 52497 0 2 427253 31250 62500 = true := by
  decide +kernel

private theorem part_127 : entry 302 303 9 8 8 9 1065704 996592 25814 52497 49509 0 2 419895 31250 46875 = true := by
  decide +kernel

private theorem part_128 : entry 302 303 9 8 8 9 1065704 996592 25814 49509 48093 0 2 404061 31250 46875 = true := by
  decide +kernel

private theorem part_130 : entry 302 303 9 8 8 9 1065704 996592 25814 48093 45773 0 3 396314 31250 39062 = true := by
  decide +kernel

private theorem part_131 : entry 302 303 9 8 8 9 1065704 996592 25814 45773 43208 0 3 383251 31250 39062 = true := by
  decide +kernel

private theorem part_132 : entry 302 303 9 8 8 9 1065704 996592 25814 43208 40768 0 3 368214 31250 39062 = true := by
  decide +kernel

private theorem part_133 : entry 302 303 9 8 8 9 1065704 996592 25814 40768 38071 0 3 353251 31250 39062 = true := by
  decide +kernel

private theorem part_134 : entry 302 303 9 8 8 9 1065704 996592 25814 38071 35136 0 3 335849 31250 39062 = true := by
  decide +kernel

private theorem part_135 : entry 302 303 9 8 8 9 1065704 996592 25814 35136 32036 0 3 315690 31250 39062 = true := by
  decide +kernel

private theorem part_136 : entry 302 303 9 8 8 9 1065704 996592 25814 32036 28931 0 3 292694 31250 39062 = true := by
  decide +kernel

private theorem part_137 : entry 302 303 9 8 8 9 1065704 996592 25814 28931 25763 0 3 267395 31250 39062 = true := by
  decide +kernel

private theorem part_138 : entry 302 303 9 8 8 9 1065704 996592 25814 25763 22389 0 3 238370 31250 39062 = true := by
  decide +kernel

private theorem part_139 : entry 302 303 9 8 8 9 1065704 996592 25814 22389 18656 0 3 202014 31250 39062 = true := by
  decide +kernel

private theorem part_140 : entry 302 303 9 8 8 9 1065704 996592 25814 18656 14045 0 3 149042 31250 39062 = true := by
  decide +kernel

private theorem chain_141 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 14045 31250 39062 :=
  ChainAt.close (by decide +kernel : min 39062 (Maple.exteriorCost 14045) < 31250)

private theorem chain_133 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 40768 31250 39062 :=
  ChainAt.cons part_133 (ChainAt.cons part_134 (ChainAt.cons part_135 (ChainAt.cons part_136 (ChainAt.cons part_137 (ChainAt.cons part_138 (ChainAt.cons part_139 (ChainAt.cons part_140 (chain_141))))))))

private theorem part_142 : entry 302 303 9 8 8 9 1065704 996592 25814 48093 45347 0 3 382652 39062 46875 = true := by
  decide +kernel

private theorem part_143 : entry 302 303 9 8 8 9 1065704 996592 25814 45347 42553 0 3 366109 39062 46875 = true := by
  decide +kernel

private theorem part_144 : entry 302 303 9 8 8 9 1065704 996592 25814 42553 39417 0 3 348360 39062 46875 = true := by
  decide +kernel

private theorem part_145 : entry 302 303 9 8 8 9 1065704 996592 25814 39417 35854 0 3 327124 39062 46875 = true := by
  decide +kernel

private theorem part_146 : entry 302 303 9 8 8 9 1065704 996592 25814 35854 31844 0 3 300888 39062 46875 = true := by
  decide +kernel

private theorem part_147 : entry 302 303 9 8 8 9 1065704 996592 25814 31844 27557 0 3 267736 39062 46875 = true := by
  decide +kernel

private theorem part_148 : entry 302 303 9 8 8 9 1065704 996592 25814 27557 22670 0 3 225781 39062 46875 = true := by
  decide +kernel

private theorem part_149 : entry 302 303 9 8 8 9 1065704 996592 25814 22670 16957 0 3 161063 39062 46875 = true := by
  decide +kernel

private theorem chain_150 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 16957 39062 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 16957) < 39062)

private theorem chain_145 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 39417 39062 46875 :=
  ChainAt.cons part_145 (ChainAt.cons part_146 (ChainAt.cons part_147 (ChainAt.cons part_148 (ChainAt.cons part_149 (chain_150)))))

private theorem chain_129 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 48093 31250 46875 :=
  ChainAt.split (mid:=39062) (ChainAt.cons part_130 (ChainAt.cons part_131 (ChainAt.cons part_132 (chain_133)))) (ChainAt.cons part_142 (ChainAt.cons part_143 (ChainAt.cons part_144 (chain_145))))

private theorem part_151 : entry 302 303 9 8 8 9 1065704 996592 25814 52497 49255 0 2 394354 46875 62500 = true := by
  decide +kernel

private theorem part_152 : entry 302 303 9 8 8 9 1065704 996592 25814 49255 46921 0 3 374967 46875 62500 = true := by
  decide +kernel

private theorem part_153 : entry 302 303 9 8 8 9 1065704 996592 25814 46921 43867 0 3 360260 46875 62500 = true := by
  decide +kernel

private theorem part_154 : entry 302 303 9 8 8 9 1065704 996592 25814 43867 40501 0 3 339891 46875 62500 = true := by
  decide +kernel

private theorem part_155 : entry 302 303 9 8 8 9 1065704 996592 25814 40501 36793 0 3 315636 46875 62500 = true := by
  decide +kernel

private theorem part_156 : entry 302 303 9 8 8 9 1065704 996592 25814 36793 32724 0 3 286047 46875 62500 = true := by
  decide +kernel

private theorem part_157 : entry 302 303 9 8 8 9 1065704 996592 25814 32724 28387 0 3 248561 46875 62500 = true := by
  decide +kernel

private theorem part_158 : entry 302 303 9 8 8 9 1065704 996592 25814 28387 23067 0 3 198518 46875 62500 = true := by
  decide +kernel

private theorem part_159 : entry 302 303 9 8 8 9 1065704 996592 25814 23067 14029 0 3 76954 46875 62500 = true := by
  decide +kernel

private theorem chain_160 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 14029 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 14029) < 46875)

private theorem chain_157 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 32724 46875 62500 :=
  ChainAt.cons part_157 (ChainAt.cons part_158 (ChainAt.cons part_159 (chain_160)))

private theorem chain_126 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 52497 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons part_127 (ChainAt.cons part_128 (chain_129))) (ChainAt.cons part_151 (ChainAt.cons part_152 (ChainAt.cons part_153 (ChainAt.cons part_154 (ChainAt.cons part_155 (ChainAt.cons part_156 (chain_157)))))))

private theorem chain_123 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 61195 31250 62500 :=
  ChainAt.cons part_123 (ChainAt.cons part_124 (ChainAt.cons part_125 (chain_126)))

private theorem chain_28 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 61195 0 62500 :=
  ChainAt.split (mid:=31250) (chain_29) (chain_123)

private theorem chain_19 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 146765 0 62500 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (chain_28)))))))))

private theorem part_161 : entry 302 303 9 8 8 9 1065704 996592 25814 160891 146479 0 2 788656 62500 125000 = true := by
  decide +kernel

private theorem part_162 : entry 302 303 9 8 8 9 1065704 996592 25814 146479 131508 0 2 747613 62500 125000 = true := by
  decide +kernel

private theorem part_163 : entry 302 303 9 8 8 9 1065704 996592 25814 131508 112905 0 2 702182 62500 125000 = true := by
  decide +kernel

private theorem part_164 : entry 302 303 9 8 8 9 1065704 996592 25814 112905 95175 0 2 640749 62500 125000 = true := by
  decide +kernel

private theorem part_165 : entry 302 303 9 8 8 9 1065704 996592 25814 95175 79751 0 2 575350 62500 125000 = true := by
  decide +kernel

private theorem part_166 : entry 302 303 9 8 8 9 1065704 996592 25814 79751 69698 0 2 510706 62500 125000 = true := by
  decide +kernel

private theorem part_167 : entry 302 303 9 8 8 9 1065704 996592 25814 69698 62815 0 2 462947 62500 125000 = true := by
  decide +kernel

private theorem part_168 : entry 302 303 9 8 8 9 1065704 996592 25814 62815 58754 0 2 426620 62500 125000 = true := by
  decide +kernel

private theorem part_169 : entry 302 303 9 8 8 9 1065704 996592 25814 58754 56604 0 2 403358 62500 125000 = true := by
  decide +kernel

private theorem part_170 : entry 302 303 9 8 8 9 1065704 996592 25814 56604 55124 0 2 390368 62500 125000 = true := by
  decide +kernel

private theorem part_172 : entry 302 303 9 8 8 9 1065704 996592 25814 55124 51675 0 2 381116 62500 89803 = true := by
  decide +kernel

private theorem part_173 : entry 302 303 9 8 8 9 1065704 996592 25814 51675 49169 0 3 358420 62500 89803 = true := by
  decide +kernel

private theorem part_174 : entry 302 303 9 8 8 9 1065704 996592 25814 49169 46190 0 3 340757 62500 89803 = true := by
  decide +kernel

private theorem part_175 : entry 302 303 9 8 8 9 1065704 996592 25814 46190 42531 0 3 318156 62500 89803 = true := by
  decide +kernel

private theorem part_176 : entry 302 303 9 8 8 9 1065704 996592 25814 42531 37516 0 3 287262 62500 89803 = true := by
  decide +kernel

private theorem part_177 : entry 302 303 9 8 8 9 1065704 996592 25814 37516 29791 0 3 236041 62500 89803 = true := by
  decide +kernel

private theorem chain_178 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 29791 62500 89803 :=
  ChainAt.close (by decide +kernel : min 89803 (Maple.exteriorCost 29791) < 62500)

private theorem chain_172 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 55124 62500 89803 :=
  ChainAt.cons part_172 (ChainAt.cons part_173 (ChainAt.cons part_174 (ChainAt.cons part_175 (ChainAt.cons part_176 (ChainAt.cons part_177 (chain_178))))))

private theorem part_179 : entry 302 303 9 8 8 9 1065704 996592 25814 55124 49574 0 3 314394 89803 125000 = true := by
  decide +kernel

private theorem part_180 : entry 302 303 9 8 8 9 1065704 996592 25814 49574 40053 0 3 256706 89803 125000 = true := by
  decide +kernel

private theorem chain_181 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 40053 89803 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 40053) < 89803)

private theorem chain_179 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 55124 89803 125000 :=
  ChainAt.cons part_179 (ChainAt.cons part_180 (chain_181))

private theorem chain_171 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 55124 62500 125000 :=
  ChainAt.split (mid:=89803) (chain_172) (chain_179)

private theorem chain_162 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 146479 62500 125000 :=
  ChainAt.cons part_162 (ChainAt.cons part_163 (ChainAt.cons part_164 (ChainAt.cons part_165 (ChainAt.cons part_166 (ChainAt.cons part_167 (ChainAt.cons part_168 (ChainAt.cons part_169 (ChainAt.cons part_170 (chain_171)))))))))

private theorem chain_17 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 160891 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons part_18 (chain_19)) (ChainAt.cons part_161 (chain_162))

private theorem chain_9 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 200135 0 125000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (chain_17))))))))

private theorem part_182 : entry 302 303 9 8 8 9 1065704 996592 25814 200135 181657 0 2 880774 125000 250000 = true := by
  decide +kernel

private theorem part_183 : entry 302 303 9 8 8 9 1065704 996592 25814 181657 169455 0 2 829942 125000 250000 = true := by
  decide +kernel

private theorem part_184 : entry 302 303 9 8 8 9 1065704 996592 25814 169455 159954 0 2 794251 125000 250000 = true := by
  decide +kernel

private theorem part_185 : entry 302 303 9 8 8 9 1065704 996592 25814 159954 152285 0 2 765077 125000 250000 = true := by
  decide +kernel

private theorem part_186 : entry 302 303 9 8 8 9 1065704 996592 25814 152285 142186 0 2 740515 125000 250000 = true := by
  decide +kernel

private theorem part_187 : entry 302 303 9 8 8 9 1065704 996592 25814 142186 127460 0 2 706581 125000 250000 = true := by
  decide +kernel

private theorem part_188 : entry 302 303 9 8 8 9 1065704 996592 25814 127460 111705 0 2 653182 125000 250000 = true := by
  decide +kernel

private theorem part_189 : entry 302 303 9 8 8 9 1065704 996592 25814 111705 96528 0 2 589252 125000 250000 = true := by
  decide +kernel

private theorem part_190 : entry 302 303 9 8 8 9 1065704 996592 25814 96528 81448 0 2 517869 125000 250000 = true := by
  decide +kernel

private theorem part_191 : entry 302 303 9 8 8 9 1065704 996592 25814 81448 67536 0 2 430687 125000 250000 = true := by
  decide +kernel

private theorem part_192 : entry 302 303 9 8 8 9 1065704 996592 25814 67536 54965 0 2 317461 125000 250000 = true := by
  decide +kernel

private theorem chain_193 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 54965 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 54965) < 125000)

private theorem chain_192 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 67536 125000 250000 :=
  ChainAt.cons part_192 (chain_193)

private theorem chain_182 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 200135 125000 250000 :=
  ChainAt.cons part_182 (ChainAt.cons part_183 (ChainAt.cons part_184 (ChainAt.cons part_185 (ChainAt.cons part_186 (ChainAt.cons part_187 (ChainAt.cons part_188 (ChainAt.cons part_189 (ChainAt.cons part_190 (ChainAt.cons part_191 (chain_192))))))))))

private theorem chain_8 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 200135 0 250000 :=
  ChainAt.split (mid:=125000) (chain_9) (chain_182)

private theorem part_194 : entry 302 303 9 8 8 9 1065704 996592 25814 237653 198271 0 2 969653 250000 500000 = true := by
  decide +kernel

private theorem part_195 : entry 302 303 9 8 8 9 1065704 996592 25814 198271 186131 0 2 849643 250000 500000 = true := by
  decide +kernel

private theorem part_196 : entry 302 303 9 8 8 9 1065704 996592 25814 186131 180254 0 2 807432 250000 500000 = true := by
  decide +kernel

private theorem part_197 : entry 302 303 9 8 8 9 1065704 996592 25814 180254 170501 0 2 785797 250000 500000 = true := by
  decide +kernel

private theorem part_198 : entry 302 303 9 8 8 9 1065704 996592 25814 170501 154484 0 2 747808 250000 500000 = true := by
  decide +kernel

private theorem part_199 : entry 302 303 9 8 8 9 1065704 996592 25814 154484 133293 0 2 678112 250000 500000 = true := by
  decide +kernel

private theorem part_200 : entry 302 303 9 8 8 9 1065704 996592 25814 133293 103040 0 2 562643 250000 500000 = true := by
  decide +kernel

private theorem chain_201 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 103040 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 103040) < 250000)

private theorem chain_199 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 154484 250000 500000 :=
  ChainAt.cons part_199 (ChainAt.cons part_200 (chain_201))

private theorem chain_3 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 237653 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (chain_8))))) (ChainAt.cons part_194 (ChainAt.cons part_195 (ChainAt.cons part_196 (ChainAt.cons part_197 (ChainAt.cons part_198 (chain_199))))))

private theorem part_202 : entry 302 303 9 8 8 9 1065704 996592 25814 254000 210365 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_203 : entry 302 303 9 8 8 9 1065704 996592 25814 210365 160341 0 2 805758 500000 1000000 = true := by
  decide +kernel

private theorem chain_204 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 160341 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 160341) < 500000)

private theorem chain_0 : ChainAt 302 303 9 8 8 9 1065704 996592 25814 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (chain_3))) (ChainAt.cons part_202 (ChainAt.cons part_203 (chain_204)))

private theorem covered : Covers 302 303 9 8 8 9 1065704 996592 25814 :=
  chain_0

private theorem checked : verify 302 8 9 9 1065704 996592 25814 2 = true := by
  decide +kernel

theorem closeK8H9B9N302M303 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 302 ≤ n) (hm : n ≤ 303) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 9) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 302) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 9) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
