module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 308 through 319, with avoiders of sizes 8 to 8 and 9 to 9. -/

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


private theorem part_1 : entry 308 319 9 8 8 9 1065778 1004338 24547 254000 244698 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 308 319 9 8 8 9 1065778 1004338 24547 244698 243148 0 2 992674 0 500000 = true := by
  decide +kernel

private theorem part_4 : entry 308 319 9 8 8 9 1065778 1004338 24547 243148 224627 0 2 989535 0 250000 = true := by
  decide +kernel

private theorem part_5 : entry 308 319 9 8 8 9 1065778 1004338 24547 224627 214373 0 2 951231 0 250000 = true := by
  decide +kernel

private theorem part_6 : entry 308 319 9 8 8 9 1065778 1004338 24547 214373 208658 0 2 929343 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 308 319 9 8 8 9 1065778 1004338 24547 208658 205840 0 2 916916 0 250000 = true := by
  decide +kernel

private theorem part_9 : entry 308 319 9 8 8 9 1065778 1004338 24547 205840 194585 0 2 910726 0 125000 = true := by
  decide +kernel

private theorem part_10 : entry 308 319 9 8 8 9 1065778 1004338 24547 194585 188312 0 2 885570 0 125000 = true := by
  decide +kernel

private theorem part_11 : entry 308 319 9 8 8 9 1065778 1004338 24547 188312 184853 0 2 871233 0 125000 = true := by
  decide +kernel

private theorem part_12 : entry 308 319 9 8 8 9 1065778 1004338 24547 184853 180180 0 2 863225 0 125000 = true := by
  decide +kernel

private theorem part_13 : entry 308 319 9 8 8 9 1065778 1004338 24547 180180 176600 0 2 852287 0 125000 = true := by
  decide +kernel

private theorem part_14 : entry 308 319 9 8 8 9 1065778 1004338 24547 176600 173312 0 2 843811 0 125000 = true := by
  decide +kernel

private theorem part_15 : entry 308 319 9 8 8 9 1065778 1004338 24547 173312 171738 0 2 835950 0 125000 = true := by
  decide +kernel

private theorem part_17 : entry 308 319 9 8 8 9 1065778 1004338 24547 171738 157917 0 2 832160 0 62500 = true := by
  decide +kernel

private theorem part_18 : entry 308 319 9 8 8 9 1065778 1004338 24547 157917 145657 0 2 798110 0 62500 = true := by
  decide +kernel

private theorem part_19 : entry 308 319 9 8 8 9 1065778 1004338 24547 145657 135544 0 2 766635 0 62500 = true := by
  decide +kernel

private theorem part_20 : entry 308 319 9 8 8 9 1065778 1004338 24547 135544 124373 0 2 739661 0 62500 = true := by
  decide +kernel

private theorem part_21 : entry 308 319 9 8 8 9 1065778 1004338 24547 124373 112845 0 2 708666 0 62500 = true := by
  decide +kernel

private theorem part_22 : entry 308 319 9 8 8 9 1065778 1004338 24547 112845 98245 0 2 675183 0 62500 = true := by
  decide +kernel

private theorem part_23 : entry 308 319 9 8 8 9 1065778 1004338 24547 98245 85234 0 2 630216 0 62500 = true := by
  decide +kernel

private theorem part_24 : entry 308 319 9 8 8 9 1065778 1004338 24547 85234 75352 0 2 587232 0 62500 = true := by
  decide +kernel

private theorem part_25 : entry 308 319 9 8 8 9 1065778 1004338 24547 75352 67995 0 2 552341 0 62500 = true := by
  decide +kernel

private theorem part_26 : entry 308 319 9 8 8 9 1065778 1004338 24547 67995 63470 0 2 524852 0 62500 = true := by
  decide +kernel

private theorem part_27 : entry 308 319 9 8 8 9 1065778 1004338 24547 63470 61039 0 2 507200 0 62500 = true := by
  decide +kernel

private theorem part_28 : entry 308 319 9 8 8 9 1065778 1004338 24547 61039 59493 0 2 497456 0 62500 = true := by
  decide +kernel

private theorem part_30 : entry 308 319 9 8 8 9 1065778 1004338 24547 59493 52905 0 2 491158 0 31250 = true := by
  decide +kernel

private theorem part_31 : entry 308 319 9 8 8 9 1065778 1004338 24547 52905 49471 0 2 463356 0 31250 = true := by
  decide +kernel

private theorem part_32 : entry 308 319 9 8 8 9 1065778 1004338 24547 49471 47837 0 2 448176 0 31250 = true := by
  decide +kernel

private theorem part_34 : entry 308 319 9 8 8 9 1065778 1004338 24547 47837 42506 0 2 440768 0 15625 = true := by
  decide +kernel

private theorem part_35 : entry 308 319 9 8 8 9 1065778 1004338 24547 42506 40245 0 2 415674 0 15625 = true := by
  decide +kernel

private theorem part_37 : entry 308 319 9 8 8 9 1065778 1004338 24547 40245 35725 0 3 404558 0 7812 = true := by
  decide +kernel

private theorem part_38 : entry 308 319 9 8 8 9 1065778 1004338 24547 35725 31545 0 3 381356 0 7812 = true := by
  decide +kernel

private theorem part_39 : entry 308 319 9 8 8 9 1065778 1004338 24547 31545 27718 0 3 358553 0 7812 = true := by
  decide +kernel

private theorem part_40 : entry 308 319 9 8 8 9 1065778 1004338 24547 27718 23928 0 3 336309 0 7812 = true := by
  decide +kernel

private theorem part_41 : entry 308 319 9 8 8 9 1065778 1004338 24547 23928 19835 2 3 312708 0 7812 = true := by
  decide +kernel

private theorem part_42 : entry 308 319 9 8 8 9 1065778 1004338 24547 19835 15228 2 3 285008 0 7812 = true := by
  decide +kernel

private theorem part_43 : entry 308 319 9 8 8 9 1065778 1004338 24547 15228 10336 2 3 250138 0 7812 = true := by
  decide +kernel

private theorem part_44 : entry 308 319 9 8 8 9 1065778 1004338 24547 10336 5250 2 3 206667 0 7812 = true := by
  decide +kernel

private theorem part_45 : entry 308 319 9 8 8 9 1065778 1004338 24547 5250 129 2 3 148248 0 7812 = true := by
  decide +kernel

private theorem part_46 : entry 308 319 9 8 8 9 1065778 1004338 24547 129 0 3 3 26050 0 7812 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 31545 0 7812 :=
  ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.cons part_44 (ChainAt.cons part_45 (ChainAt.endAt part_46)))))))

private theorem part_47 : entry 308 319 9 8 8 9 1065778 1004338 24547 40245 38408 0 3 392482 7812 15625 = true := by
  decide +kernel

private theorem part_48 : entry 308 319 9 8 8 9 1065778 1004338 24547 38408 36748 0 3 382723 7812 15625 = true := by
  decide +kernel

private theorem part_49 : entry 308 319 9 8 8 9 1065778 1004338 24547 36748 34891 0 3 373678 7812 15625 = true := by
  decide +kernel

private theorem part_50 : entry 308 319 9 8 8 9 1065778 1004338 24547 34891 33243 0 3 363284 7812 15625 = true := by
  decide +kernel

private theorem part_51 : entry 308 319 9 8 8 9 1065778 1004338 24547 33243 31400 0 3 353797 7812 15625 = true := by
  decide +kernel

private theorem part_52 : entry 308 319 9 8 8 9 1065778 1004338 24547 31400 29886 0 3 342865 7812 15625 = true := by
  decide +kernel

private theorem part_53 : entry 308 319 9 8 8 9 1065778 1004338 24547 29886 28233 0 3 333607 7812 15625 = true := by
  decide +kernel

private theorem part_54 : entry 308 319 9 8 8 9 1065778 1004338 24547 28233 26794 0 3 323187 7812 15625 = true := by
  decide +kernel

private theorem part_55 : entry 308 319 9 8 8 9 1065778 1004338 24547 26794 25428 0 3 313823 7812 15625 = true := by
  decide +kernel

private theorem part_56 : entry 308 319 9 8 8 9 1065778 1004338 24547 25428 24148 0 3 304658 7812 15625 = true := by
  decide +kernel

private theorem part_57 : entry 308 319 9 8 8 9 1065778 1004338 24547 24148 22917 0 3 295802 7812 15625 = true := by
  decide +kernel

private theorem part_59 : entry 308 319 9 8 8 9 1065778 1004338 24547 22917 20515 2 3 287018 7812 11718 = true := by
  decide +kernel

private theorem part_60 : entry 308 319 9 8 8 9 1065778 1004338 24547 20515 17684 2 3 269017 7812 11718 = true := by
  decide +kernel

private theorem part_61 : entry 308 319 9 8 8 9 1065778 1004338 24547 17684 14399 2 3 246036 7812 11718 = true := by
  decide +kernel

private theorem part_62 : entry 308 319 9 8 8 9 1065778 1004338 24547 14399 10538 2 3 216166 7812 11718 = true := by
  decide +kernel

private theorem part_63 : entry 308 319 9 8 8 9 1065778 1004338 24547 10538 6156 2 3 174208 7812 11718 = true := by
  decide +kernel

private theorem part_64 : entry 308 319 9 8 8 9 1065778 1004338 24547 6156 1016 2 3 106336 7812 11718 = true := by
  decide +kernel

private theorem chain_65 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 1016 7812 11718 :=
  ChainAt.close (by decide +kernel : min 11718 (Maple.exteriorCost 1016) < 7812)

private theorem chain_59 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 22917 7812 11718 :=
  ChainAt.cons part_59 (ChainAt.cons part_60 (ChainAt.cons part_61 (ChainAt.cons part_62 (ChainAt.cons part_63 (ChainAt.cons part_64 (chain_65))))))

private theorem part_66 : entry 308 319 9 8 8 9 1065778 1004338 24547 22917 21015 2 3 276528 11718 15625 = true := by
  decide +kernel

private theorem part_67 : entry 308 319 9 8 8 9 1065778 1004338 24547 21015 18825 2 3 261551 11718 15625 = true := by
  decide +kernel

private theorem part_68 : entry 308 319 9 8 8 9 1065778 1004338 24547 18825 16228 2 3 243090 11718 15625 = true := by
  decide +kernel

private theorem part_69 : entry 308 319 9 8 8 9 1065778 1004338 24547 16228 13103 2 3 219046 11718 15625 = true := by
  decide +kernel

private theorem part_70 : entry 308 319 9 8 8 9 1065778 1004338 24547 13103 9450 2 3 185679 11718 15625 = true := by
  decide +kernel

private theorem part_71 : entry 308 319 9 8 8 9 1065778 1004338 24547 9450 5059 2 3 135474 11718 15625 = true := by
  decide +kernel

private theorem chain_72 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 5059 11718 15625 :=
  ChainAt.close (by decide +kernel : min 15625 (Maple.exteriorCost 5059) < 11718)

private theorem chain_66 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 22917 11718 15625 :=
  ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.cons part_69 (ChainAt.cons part_70 (ChainAt.cons part_71 (chain_72))))))

private theorem chain_58 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 22917 7812 15625 :=
  ChainAt.split (mid:=11718) (chain_59) (chain_66)

private theorem chain_49 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 36748 7812 15625 :=
  ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (ChainAt.cons part_57 (chain_58)))))))))

private theorem chain_36 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 40245 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39))) (ChainAt.cons part_47 (ChainAt.cons part_48 (chain_49)))

private theorem part_73 : entry 308 319 9 8 8 9 1065778 1004338 24547 47837 46241 0 2 419387 15625 31250 = true := by
  decide +kernel

private theorem part_75 : entry 308 319 9 8 8 9 1065778 1004338 24547 46241 44307 0 2 411335 15625 23437 = true := by
  decide +kernel

private theorem part_76 : entry 308 319 9 8 8 9 1065778 1004338 24547 44307 43004 0 3 401350 15625 23437 = true := by
  decide +kernel

private theorem part_77 : entry 308 319 9 8 8 9 1065778 1004338 24547 43004 41384 0 3 394473 15625 23437 = true := by
  decide +kernel

private theorem part_78 : entry 308 319 9 8 8 9 1065778 1004338 24547 41384 39911 0 3 385743 15625 23437 = true := by
  decide +kernel

private theorem part_79 : entry 308 319 9 8 8 9 1065778 1004338 24547 39911 38606 0 3 377621 15625 23437 = true := by
  decide +kernel

private theorem part_80 : entry 308 319 9 8 8 9 1065778 1004338 24547 38606 37075 0 3 370269 15625 23437 = true := by
  decide +kernel

private theorem part_81 : entry 308 319 9 8 8 9 1065778 1004338 24547 37075 35643 0 3 361442 15625 23437 = true := by
  decide +kernel

private theorem part_82 : entry 308 319 9 8 8 9 1065778 1004338 24547 35643 34072 0 3 352975 15625 23437 = true := by
  decide +kernel

private theorem part_83 : entry 308 319 9 8 8 9 1065778 1004338 24547 34072 32683 0 3 343432 15625 23437 = true := by
  decide +kernel

private theorem part_84 : entry 308 319 9 8 8 9 1065778 1004338 24547 32683 31093 0 3 334754 15625 23437 = true := by
  decide +kernel

private theorem part_85 : entry 308 319 9 8 8 9 1065778 1004338 24547 31093 29733 0 3 324518 15625 23437 = true := by
  decide +kernel

private theorem part_86 : entry 308 319 9 8 8 9 1065778 1004338 24547 29733 28274 0 3 315483 15625 23437 = true := by
  decide +kernel

private theorem part_87 : entry 308 319 9 8 8 9 1065778 1004338 24547 28274 26945 0 3 305473 15625 23437 = true := by
  decide +kernel

private theorem part_88 : entry 308 319 9 8 8 9 1065778 1004338 24547 26945 25645 0 3 296041 15625 23437 = true := by
  decide +kernel

private theorem part_90 : entry 308 319 9 8 8 9 1065778 1004338 24547 25645 23847 0 3 286493 15625 19531 = true := by
  decide +kernel

private theorem part_91 : entry 308 319 9 8 8 9 1065778 1004338 24547 23847 22108 0 3 272696 15625 19531 = true := by
  decide +kernel

private theorem part_92 : entry 308 319 9 8 8 9 1065778 1004338 24547 22108 20481 0 3 258597 15625 19531 = true := by
  decide +kernel

private theorem part_93 : entry 308 319 9 8 8 9 1065778 1004338 24547 20481 18813 2 3 244610 15625 19531 = true := by
  decide +kernel

private theorem part_94 : entry 308 319 9 8 8 9 1065778 1004338 24547 18813 16704 2 3 229307 15625 19531 = true := by
  decide +kernel

private theorem part_95 : entry 308 319 9 8 8 9 1065778 1004338 24547 16704 14123 2 3 208195 15625 19531 = true := by
  decide +kernel

private theorem part_96 : entry 308 319 9 8 8 9 1065778 1004338 24547 14123 10961 2 3 178603 15625 19531 = true := by
  decide +kernel

private theorem part_97 : entry 308 319 9 8 8 9 1065778 1004338 24547 10961 6966 2 3 132265 15625 19531 = true := by
  decide +kernel

private theorem chain_98 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 6966 15625 19531 :=
  ChainAt.close (by decide +kernel : min 19531 (Maple.exteriorCost 6966) < 15625)

private theorem part_99 : entry 308 319 9 8 8 9 1065778 1004338 24547 25645 21528 0 3 275649 19531 23437 = true := by
  decide +kernel

private theorem part_100 : entry 308 319 9 8 8 9 1065778 1004338 24547 21528 17790 0 3 240653 19531 23437 = true := by
  decide +kernel

private theorem part_101 : entry 308 319 9 8 8 9 1065778 1004338 24547 17790 13592 2 3 203086 19531 23437 = true := by
  decide +kernel

private theorem part_102 : entry 308 319 9 8 8 9 1065778 1004338 24547 13592 8149 2 3 148115 19531 23437 = true := by
  decide +kernel

private theorem chain_103 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 8149 19531 23437 :=
  ChainAt.close (by decide +kernel : min 23437 (Maple.exteriorCost 8149) < 19531)

private theorem chain_89 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 25645 15625 23437 :=
  ChainAt.split (mid:=19531) (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (ChainAt.cons part_93 (ChainAt.cons part_94 (ChainAt.cons part_95 (ChainAt.cons part_96 (ChainAt.cons part_97 (chain_98))))))))) (ChainAt.cons part_99 (ChainAt.cons part_100 (ChainAt.cons part_101 (ChainAt.cons part_102 (chain_103)))))

private theorem chain_88 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 26945 15625 23437 :=
  ChainAt.cons part_88 (chain_89)

private theorem chain_78 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 41384 15625 23437 :=
  ChainAt.cons part_78 (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.cons part_82 (ChainAt.cons part_83 (ChainAt.cons part_84 (ChainAt.cons part_85 (ChainAt.cons part_86 (ChainAt.cons part_87 (chain_88))))))))))

private theorem part_104 : entry 308 319 9 8 8 9 1065778 1004338 24547 46241 43931 0 2 399114 23437 31250 = true := by
  decide +kernel

private theorem part_105 : entry 308 319 9 8 8 9 1065778 1004338 24547 43931 41909 0 3 386493 23437 31250 = true := by
  decide +kernel

private theorem part_106 : entry 308 319 9 8 8 9 1065778 1004338 24547 41909 39654 0 3 375069 23437 31250 = true := by
  decide +kernel

private theorem part_107 : entry 308 319 9 8 8 9 1065778 1004338 24547 39654 37517 0 3 361870 23437 31250 = true := by
  decide +kernel

private theorem part_108 : entry 308 319 9 8 8 9 1065778 1004338 24547 37517 35010 0 3 348864 23437 31250 = true := by
  decide +kernel

private theorem part_109 : entry 308 319 9 8 8 9 1065778 1004338 24547 35010 32383 0 3 332901 23437 31250 = true := by
  decide +kernel

private theorem part_110 : entry 308 319 9 8 8 9 1065778 1004338 24547 32383 29598 0 3 315228 23437 31250 = true := by
  decide +kernel

private theorem part_111 : entry 308 319 9 8 8 9 1065778 1004338 24547 29598 26778 0 3 295225 23437 31250 = true := by
  decide +kernel

private theorem part_112 : entry 308 319 9 8 8 9 1065778 1004338 24547 26778 23987 0 3 273322 23437 31250 = true := by
  decide +kernel

private theorem part_113 : entry 308 319 9 8 8 9 1065778 1004338 24547 23987 21164 0 3 249534 23437 31250 = true := by
  decide +kernel

private theorem part_114 : entry 308 319 9 8 8 9 1065778 1004338 24547 21164 18212 0 3 222555 23437 31250 = true := by
  decide +kernel

private theorem part_115 : entry 308 319 9 8 8 9 1065778 1004338 24547 18212 15042 0 3 189631 23437 31250 = true := by
  decide +kernel

private theorem part_116 : entry 308 319 9 8 8 9 1065778 1004338 24547 15042 10870 2 3 144429 23437 31250 = true := by
  decide +kernel

private theorem chain_117 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 10870 23437 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 10870) < 23437)

private theorem chain_107 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 39654 23437 31250 :=
  ChainAt.cons part_107 (ChainAt.cons part_108 (ChainAt.cons part_109 (ChainAt.cons part_110 (ChainAt.cons part_111 (ChainAt.cons part_112 (ChainAt.cons part_113 (ChainAt.cons part_114 (ChainAt.cons part_115 (ChainAt.cons part_116 (chain_117))))))))))

private theorem chain_74 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 46241 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons part_75 (ChainAt.cons part_76 (ChainAt.cons part_77 (chain_78)))) (ChainAt.cons part_104 (ChainAt.cons part_105 (ChainAt.cons part_106 (chain_107))))

private theorem chain_33 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 47837 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons part_34 (ChainAt.cons part_35 (chain_36))) (ChainAt.cons part_73 (chain_74))

private theorem part_118 : entry 308 319 9 8 8 9 1065778 1004338 24547 59493 55145 0 2 454642 31250 62500 = true := by
  decide +kernel

private theorem part_119 : entry 308 319 9 8 8 9 1065778 1004338 24547 55145 52545 0 2 433403 31250 62500 = true := by
  decide +kernel

private theorem part_120 : entry 308 319 9 8 8 9 1065778 1004338 24547 52545 51045 0 2 420145 31250 62500 = true := by
  decide +kernel

private theorem part_122 : entry 308 319 9 8 8 9 1065778 1004338 24547 51045 47780 0 2 412284 31250 46875 = true := by
  decide +kernel

private theorem part_123 : entry 308 319 9 8 8 9 1065778 1004338 24547 47780 46291 0 2 394580 31250 46875 = true := by
  decide +kernel

private theorem part_125 : entry 308 319 9 8 8 9 1065778 1004338 24547 46291 44614 0 2 386210 31250 39062 = true := by
  decide +kernel

private theorem part_126 : entry 308 319 9 8 8 9 1065778 1004338 24547 44614 43381 0 3 376539 31250 39062 = true := by
  decide +kernel

private theorem part_128 : entry 308 319 9 8 8 9 1065778 1004338 24547 43381 40399 0 3 369249 31250 35156 = true := by
  decide +kernel

private theorem part_129 : entry 308 319 9 8 8 9 1065778 1004338 24547 40399 37186 0 3 350927 31250 35156 = true := by
  decide +kernel

private theorem part_130 : entry 308 319 9 8 8 9 1065778 1004338 24547 37186 33689 0 3 329916 31250 35156 = true := by
  decide +kernel

private theorem part_131 : entry 308 319 9 8 8 9 1065778 1004338 24547 33689 29983 0 3 305200 31250 35156 = true := by
  decide +kernel

private theorem part_132 : entry 308 319 9 8 8 9 1065778 1004338 24547 29983 26031 0 3 276263 31250 35156 = true := by
  decide +kernel

private theorem part_133 : entry 308 319 9 8 8 9 1065778 1004338 24547 26031 21862 0 3 240984 31250 35156 = true := by
  decide +kernel

private theorem part_134 : entry 308 319 9 8 8 9 1065778 1004338 24547 21862 17053 0 3 195596 31250 35156 = true := by
  decide +kernel

private theorem part_135 : entry 308 319 9 8 8 9 1065778 1004338 24547 17053 10763 0 3 116368 31250 35156 = true := by
  decide +kernel

private theorem chain_136 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 10763 31250 35156 :=
  ChainAt.close (by decide +kernel : min 35156 (Maple.exteriorCost 10763) < 31250)

private theorem part_137 : entry 308 319 9 8 8 9 1065778 1004338 24547 43381 40271 0 3 361675 35156 39062 = true := by
  decide +kernel

private theorem part_138 : entry 308 319 9 8 8 9 1065778 1004338 24547 40271 36746 0 3 341819 35156 39062 = true := by
  decide +kernel

private theorem part_139 : entry 308 319 9 8 8 9 1065778 1004338 24547 36746 32619 0 3 317610 35156 39062 = true := by
  decide +kernel

private theorem part_140 : entry 308 319 9 8 8 9 1065778 1004338 24547 32619 28207 0 3 286281 35156 39062 = true := by
  decide +kernel

private theorem part_141 : entry 308 319 9 8 8 9 1065778 1004338 24547 28207 23193 0 3 247660 35156 39062 = true := by
  decide +kernel

private theorem part_142 : entry 308 319 9 8 8 9 1065778 1004338 24547 23193 17316 0 3 192425 35156 39062 = true := by
  decide +kernel

private theorem part_143 : entry 308 319 9 8 8 9 1065778 1004338 24547 17316 9189 0 3 52200 35156 39062 = true := by
  decide +kernel

private theorem chain_144 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 9189 35156 39062 :=
  ChainAt.close (by decide +kernel : min 39062 (Maple.exteriorCost 9189) < 35156)

private theorem chain_127 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 43381 31250 39062 :=
  ChainAt.split (mid:=35156) (ChainAt.cons part_128 (ChainAt.cons part_129 (ChainAt.cons part_130 (ChainAt.cons part_131 (ChainAt.cons part_132 (ChainAt.cons part_133 (ChainAt.cons part_134 (ChainAt.cons part_135 (chain_136))))))))) (ChainAt.cons part_137 (ChainAt.cons part_138 (ChainAt.cons part_139 (ChainAt.cons part_140 (ChainAt.cons part_141 (ChainAt.cons part_142 (ChainAt.cons part_143 (chain_144))))))))

private theorem part_145 : entry 308 319 9 8 8 9 1065778 1004338 24547 46291 42536 0 3 371890 39062 46875 = true := by
  decide +kernel

private theorem part_146 : entry 308 319 9 8 8 9 1065778 1004338 24547 42536 38329 0 3 348249 39062 46875 = true := by
  decide +kernel

private theorem part_147 : entry 308 319 9 8 8 9 1065778 1004338 24547 38329 33635 0 3 319376 39062 46875 = true := by
  decide +kernel

private theorem part_148 : entry 308 319 9 8 8 9 1065778 1004338 24547 33635 28224 0 3 283108 39062 46875 = true := by
  decide +kernel

private theorem part_149 : entry 308 319 9 8 8 9 1065778 1004338 24547 28224 22412 0 3 232916 39062 46875 = true := by
  decide +kernel

private theorem part_150 : entry 308 319 9 8 8 9 1065778 1004338 24547 22412 15926 0 3 156632 39062 46875 = true := by
  decide +kernel

private theorem chain_151 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 15926 39062 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 15926) < 39062)

private theorem chain_147 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 38329 39062 46875 :=
  ChainAt.cons part_147 (ChainAt.cons part_148 (ChainAt.cons part_149 (ChainAt.cons part_150 (chain_151))))

private theorem chain_124 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 46291 31250 46875 :=
  ChainAt.split (mid:=39062) (ChainAt.cons part_125 (ChainAt.cons part_126 (chain_127))) (ChainAt.cons part_145 (ChainAt.cons part_146 (chain_147)))

private theorem part_152 : entry 308 319 9 8 8 9 1065778 1004338 24547 51045 47649 0 2 385809 46875 62500 = true := by
  decide +kernel

private theorem part_153 : entry 308 319 9 8 8 9 1065778 1004338 24547 47649 45419 0 3 364921 46875 62500 = true := by
  decide +kernel

private theorem part_154 : entry 308 319 9 8 8 9 1065778 1004338 24547 45419 42768 0 3 350415 46875 62500 = true := by
  decide +kernel

private theorem part_155 : entry 308 319 9 8 8 9 1065778 1004338 24547 42768 39315 0 3 332201 46875 62500 = true := by
  decide +kernel

private theorem part_156 : entry 308 319 9 8 8 9 1065778 1004338 24547 39315 35459 0 3 306544 46875 62500 = true := by
  decide +kernel

private theorem part_157 : entry 308 319 9 8 8 9 1065778 1004338 24547 35459 30943 0 3 274449 46875 62500 = true := by
  decide +kernel

private theorem part_158 : entry 308 319 9 8 8 9 1065778 1004338 24547 30943 26129 0 3 229707 46875 62500 = true := by
  decide +kernel

private theorem part_159 : entry 308 319 9 8 8 9 1065778 1004338 24547 26129 19237 0 3 164066 46875 62500 = true := by
  decide +kernel

private theorem chain_160 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 19237 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 19237) < 46875)

private theorem chain_157 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 35459 46875 62500 :=
  ChainAt.cons part_157 (ChainAt.cons part_158 (ChainAt.cons part_159 (chain_160)))

private theorem chain_121 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 51045 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons part_122 (ChainAt.cons part_123 (chain_124))) (ChainAt.cons part_152 (ChainAt.cons part_153 (ChainAt.cons part_154 (ChainAt.cons part_155 (ChainAt.cons part_156 (chain_157))))))

private theorem chain_29 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 59493 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (chain_33)))) (ChainAt.cons part_118 (ChainAt.cons part_119 (ChainAt.cons part_120 (chain_121))))

private theorem chain_19 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 145657 0 62500 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29))))))))))

private theorem part_161 : entry 308 319 9 8 8 9 1065778 1004338 24547 171738 156370 0 2 818070 62500 125000 = true := by
  decide +kernel

private theorem part_162 : entry 308 319 9 8 8 9 1065778 1004338 24547 156370 143041 0 2 776036 62500 125000 = true := by
  decide +kernel

private theorem part_163 : entry 308 319 9 8 8 9 1065778 1004338 24547 143041 130203 0 2 737452 62500 125000 = true := by
  decide +kernel

private theorem part_164 : entry 308 319 9 8 8 9 1065778 1004338 24547 130203 112783 0 2 698067 62500 125000 = true := by
  decide +kernel

private theorem part_165 : entry 308 319 9 8 8 9 1065778 1004338 24547 112783 96193 0 2 640324 62500 125000 = true := by
  decide +kernel

private theorem part_166 : entry 308 319 9 8 8 9 1065778 1004338 24547 96193 80785 0 2 579331 62500 125000 = true := by
  decide +kernel

private theorem part_167 : entry 308 319 9 8 8 9 1065778 1004338 24547 80785 69705 0 2 515330 62500 125000 = true := by
  decide +kernel

private theorem part_168 : entry 308 319 9 8 8 9 1065778 1004338 24547 69705 62309 0 2 462982 62500 125000 = true := by
  decide +kernel

private theorem part_169 : entry 308 319 9 8 8 9 1065778 1004338 24547 62309 57751 0 2 423804 62500 125000 = true := by
  decide +kernel

private theorem part_170 : entry 308 319 9 8 8 9 1065778 1004338 24547 57751 55024 0 2 397362 62500 125000 = true := by
  decide +kernel

private theorem part_171 : entry 308 319 9 8 8 9 1065778 1004338 24547 55024 53098 0 2 380481 62500 125000 = true := by
  decide +kernel

private theorem part_172 : entry 308 319 9 8 8 9 1065778 1004338 24547 53098 51692 0 2 367991 62500 125000 = true := by
  decide +kernel

private theorem part_173 : entry 308 319 9 8 8 9 1065778 1004338 24547 51692 50299 0 2 358536 62500 125000 = true := by
  decide +kernel

private theorem part_175 : entry 308 319 9 8 8 9 1065778 1004338 24547 50299 46378 0 3 348858 62500 84371 = true := by
  decide +kernel

private theorem part_176 : entry 308 319 9 8 8 9 1065778 1004338 24547 46378 41778 0 3 319642 62500 84371 = true := by
  decide +kernel

private theorem part_177 : entry 308 319 9 8 8 9 1065778 1004338 24547 41778 35974 0 3 280353 62500 84371 = true := by
  decide +kernel

private theorem part_178 : entry 308 319 9 8 8 9 1065778 1004338 24547 35974 27072 0 3 216839 62500 84371 = true := by
  decide +kernel

private theorem chain_179 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 27072 62500 84371 :=
  ChainAt.close (by decide +kernel : min 84371 (Maple.exteriorCost 27072) < 62500)

private theorem part_180 : entry 308 319 9 8 8 9 1065778 1004338 24547 50299 43742 0 3 286634 84371 125000 = true := by
  decide +kernel

private theorem part_181 : entry 308 319 9 8 8 9 1065778 1004338 24547 43742 31924 0 3 203224 84371 125000 = true := by
  decide +kernel

private theorem chain_182 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 31924 84371 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 31924) < 84371)

private theorem chain_174 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 50299 62500 125000 :=
  ChainAt.split (mid:=84371) (ChainAt.cons part_175 (ChainAt.cons part_176 (ChainAt.cons part_177 (ChainAt.cons part_178 (chain_179))))) (ChainAt.cons part_180 (ChainAt.cons part_181 (chain_182)))

private theorem chain_173 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 51692 62500 125000 :=
  ChainAt.cons part_173 (chain_174)

private theorem chain_163 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 143041 62500 125000 :=
  ChainAt.cons part_163 (ChainAt.cons part_164 (ChainAt.cons part_165 (ChainAt.cons part_166 (ChainAt.cons part_167 (ChainAt.cons part_168 (ChainAt.cons part_169 (ChainAt.cons part_170 (ChainAt.cons part_171 (ChainAt.cons part_172 (chain_173))))))))))

private theorem chain_16 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 171738 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons part_17 (ChainAt.cons part_18 (chain_19))) (ChainAt.cons part_161 (ChainAt.cons part_162 (chain_163)))

private theorem chain_9 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 205840 0 125000 :=
  ChainAt.cons part_9 (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (chain_16)))))))

private theorem part_183 : entry 308 319 9 8 8 9 1065778 1004338 24547 205840 187176 0 2 895788 125000 250000 = true := by
  decide +kernel

private theorem part_184 : entry 308 319 9 8 8 9 1065778 1004338 24547 187176 177597 0 2 845502 125000 250000 = true := by
  decide +kernel

private theorem part_185 : entry 308 319 9 8 8 9 1065778 1004338 24547 177597 168755 0 2 818271 125000 250000 = true := by
  decide +kernel

private theorem part_186 : entry 308 319 9 8 8 9 1065778 1004338 24547 168755 160762 0 2 792145 125000 250000 = true := by
  decide +kernel

private theorem part_187 : entry 308 319 9 8 8 9 1065778 1004338 24547 160762 155323 0 2 767610 125000 250000 = true := by
  decide +kernel

private theorem part_188 : entry 308 319 9 8 8 9 1065778 1004338 24547 155323 149207 0 2 750361 125000 250000 = true := by
  decide +kernel

private theorem part_189 : entry 308 319 9 8 8 9 1065778 1004338 24547 149207 139076 0 2 730375 125000 250000 = true := by
  decide +kernel

private theorem part_190 : entry 308 319 9 8 8 9 1065778 1004338 24547 139076 125861 0 2 695722 125000 250000 = true := by
  decide +kernel

private theorem part_191 : entry 308 319 9 8 8 9 1065778 1004338 24547 125861 111305 0 2 647053 125000 250000 = true := by
  decide +kernel

private theorem part_192 : entry 308 319 9 8 8 9 1065778 1004338 24547 111305 97773 0 2 587513 125000 250000 = true := by
  decide +kernel

private theorem part_193 : entry 308 319 9 8 8 9 1065778 1004338 24547 97773 83450 0 2 524209 125000 250000 = true := by
  decide +kernel

private theorem part_194 : entry 308 319 9 8 8 9 1065778 1004338 24547 83450 68986 0 2 443652 125000 250000 = true := by
  decide +kernel

private theorem part_195 : entry 308 319 9 8 8 9 1065778 1004338 24547 68986 55614 0 2 332219 125000 250000 = true := by
  decide +kernel

private theorem chain_196 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 55614 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 55614) < 125000)

private theorem chain_193 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 97773 125000 250000 :=
  ChainAt.cons part_193 (ChainAt.cons part_194 (ChainAt.cons part_195 (chain_196)))

private theorem chain_183 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 205840 125000 250000 :=
  ChainAt.cons part_183 (ChainAt.cons part_184 (ChainAt.cons part_185 (ChainAt.cons part_186 (ChainAt.cons part_187 (ChainAt.cons part_188 (ChainAt.cons part_189 (ChainAt.cons part_190 (ChainAt.cons part_191 (ChainAt.cons part_192 (chain_193))))))))))

private theorem chain_8 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 205840 0 250000 :=
  ChainAt.split (mid:=125000) (chain_9) (chain_183)

private theorem part_197 : entry 308 319 9 8 8 9 1065778 1004338 24547 243148 207314 0 2 984834 250000 500000 = true := by
  decide +kernel

private theorem part_198 : entry 308 319 9 8 8 9 1065778 1004338 24547 207314 191516 0 2 879239 250000 500000 = true := by
  decide +kernel

private theorem part_199 : entry 308 319 9 8 8 9 1065778 1004338 24547 191516 186238 0 2 826540 250000 500000 = true := by
  decide +kernel

private theorem part_200 : entry 308 319 9 8 8 9 1065778 1004338 24547 186238 183361 0 2 807818 250000 500000 = true := by
  decide +kernel

private theorem part_201 : entry 308 319 9 8 8 9 1065778 1004338 24547 183361 176794 0 2 797342 250000 500000 = true := by
  decide +kernel

private theorem part_202 : entry 308 319 9 8 8 9 1065778 1004338 24547 176794 166747 0 2 772638 250000 500000 = true := by
  decide +kernel

private theorem part_203 : entry 308 319 9 8 8 9 1065778 1004338 24547 166747 152376 0 2 732384 250000 500000 = true := by
  decide +kernel

private theorem part_204 : entry 308 319 9 8 8 9 1065778 1004338 24547 152376 132548 0 2 668068 250000 500000 = true := by
  decide +kernel

private theorem part_205 : entry 308 319 9 8 8 9 1065778 1004338 24547 132548 103340 0 2 557788 250000 500000 = true := by
  decide +kernel

private theorem chain_206 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 103340 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 103340) < 250000)

private theorem chain_202 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 176794 250000 500000 :=
  ChainAt.cons part_202 (ChainAt.cons part_203 (ChainAt.cons part_204 (ChainAt.cons part_205 (chain_206))))

private theorem chain_3 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 243148 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (chain_8))))) (ChainAt.cons part_197 (ChainAt.cons part_198 (ChainAt.cons part_199 (ChainAt.cons part_200 (ChainAt.cons part_201 (chain_202))))))

private theorem part_207 : entry 308 319 9 8 8 9 1065778 1004338 24547 254000 213990 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_208 : entry 308 319 9 8 8 9 1065778 1004338 24547 213990 166373 0 2 828849 500000 1000000 = true := by
  decide +kernel

private theorem chain_209 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 166373 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 166373) < 500000)

private theorem chain_0 : ChainAt 308 319 9 8 8 9 1065778 1004338 24547 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (chain_3))) (ChainAt.cons part_207 (ChainAt.cons part_208 (chain_209)))

private theorem covered : Covers 308 319 9 8 8 9 1065778 1004338 24547 :=
  chain_0

private theorem checked : verify 308 8 9 9 1065778 1004338 24547 12 = true := by
  decide +kernel

theorem closeK8H9B9N308M319 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 308 ≤ n) (hm : n ≤ 319) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 9) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 308) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 9) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
