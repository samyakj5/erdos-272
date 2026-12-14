module

public import Conjectures.Erdos272.CragFinish

/-! A common descent on 300 through 300, with avoiders of sizes 8 to 8 and 9 to 9. -/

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


private theorem part_1 : entry 300 300 9 8 8 9 1066811 1001569 26066 254000 239668 0 2 0 0 500000 = true := by
  decide +kernel

private theorem part_2 : entry 300 300 9 8 8 9 1066811 1001569 26066 239668 235507 0 2 982452 0 500000 = true := by
  decide +kernel

private theorem part_4 : entry 300 300 9 8 8 9 1066811 1001569 26066 235507 217257 0 2 973916 0 250000 = true := by
  decide +kernel

private theorem part_5 : entry 300 300 9 8 8 9 1066811 1001569 26066 217257 206465 0 2 935551 0 250000 = true := by
  decide +kernel

private theorem part_6 : entry 300 300 9 8 8 9 1066811 1001569 26066 206465 200864 0 2 912103 0 250000 = true := by
  decide +kernel

private theorem part_7 : entry 300 300 9 8 8 9 1066811 1001569 26066 200864 198023 0 2 899692 0 250000 = true := by
  decide +kernel

private theorem part_8 : entry 300 300 9 8 8 9 1066811 1001569 26066 198023 195801 0 2 893330 0 250000 = true := by
  decide +kernel

private theorem part_10 : entry 300 300 9 8 8 9 1066811 1001569 26066 195801 184427 0 2 888323 0 125000 = true := by
  decide +kernel

private theorem part_11 : entry 300 300 9 8 8 9 1066811 1001569 26066 184427 175636 0 2 862234 0 125000 = true := by
  decide +kernel

private theorem part_12 : entry 300 300 9 8 8 9 1066811 1001569 26066 175636 170434 0 2 841513 0 125000 = true := by
  decide +kernel

private theorem part_13 : entry 300 300 9 8 8 9 1066811 1001569 26066 170434 165850 0 2 829008 0 125000 = true := by
  decide +kernel

private theorem part_14 : entry 300 300 9 8 8 9 1066811 1001569 26066 165850 162041 0 2 817828 0 125000 = true := by
  decide +kernel

private theorem part_15 : entry 300 300 9 8 8 9 1066811 1001569 26066 162041 158663 0 2 808421 0 125000 = true := by
  decide +kernel

private theorem part_16 : entry 300 300 9 8 8 9 1066811 1001569 26066 158663 155112 0 2 799985 0 125000 = true := by
  decide +kernel

private theorem part_17 : entry 300 300 9 8 8 9 1066811 1001569 26066 155112 153483 0 2 791020 0 125000 = true := by
  decide +kernel

private theorem part_19 : entry 300 300 9 8 8 9 1066811 1001569 26066 153483 139576 0 2 786873 0 62500 = true := by
  decide +kernel

private theorem part_20 : entry 300 300 9 8 8 9 1066811 1001569 26066 139576 126566 0 2 750532 0 62500 = true := by
  decide +kernel

private theorem part_21 : entry 300 300 9 8 8 9 1066811 1001569 26066 126566 114300 0 2 714857 0 62500 = true := by
  decide +kernel

private theorem part_22 : entry 300 300 9 8 8 9 1066811 1001569 26066 114300 97972 0 2 679500 0 62500 = true := by
  decide +kernel

private theorem part_23 : entry 300 300 9 8 8 9 1066811 1001569 26066 97972 84265 0 2 629344 0 62500 = true := by
  decide +kernel

private theorem part_24 : entry 300 300 9 8 8 9 1066811 1001569 26066 84265 73074 0 2 583903 0 62500 = true := by
  decide +kernel

private theorem part_25 : entry 300 300 9 8 8 9 1066811 1001569 26066 73074 66053 0 2 543979 0 62500 = true := by
  decide +kernel

private theorem part_26 : entry 300 300 9 8 8 9 1066811 1001569 26066 66053 62084 0 2 517350 0 62500 = true := by
  decide +kernel

private theorem part_27 : entry 300 300 9 8 8 9 1066811 1001569 26066 62084 59749 0 2 501668 0 62500 = true := by
  decide +kernel

private theorem part_28 : entry 300 300 9 8 8 9 1066811 1001569 26066 59749 58506 0 2 492207 0 62500 = true := by
  decide +kernel

private theorem part_30 : entry 300 300 9 8 8 9 1066811 1001569 26066 58506 52460 0 2 487095 0 31250 = true := by
  decide +kernel

private theorem part_31 : entry 300 300 9 8 8 9 1066811 1001569 26066 52460 49465 0 2 461417 0 31250 = true := by
  decide +kernel

private theorem part_32 : entry 300 300 9 8 8 9 1066811 1001569 26066 49465 47845 0 2 448149 0 31250 = true := by
  decide +kernel

private theorem part_34 : entry 300 300 9 8 8 9 1066811 1001569 26066 47845 42867 0 2 440804 0 15625 = true := by
  decide +kernel

private theorem part_35 : entry 300 300 9 8 8 9 1066811 1001569 26066 42867 40732 0 2 417421 0 15625 = true := by
  decide +kernel

private theorem part_37 : entry 300 300 9 8 8 9 1066811 1001569 26066 40732 35485 0 3 406978 0 7812 = true := by
  decide +kernel

private theorem part_38 : entry 300 300 9 8 8 9 1066811 1001569 26066 35485 30739 0 3 380084 0 7812 = true := by
  decide +kernel

private theorem part_39 : entry 300 300 9 8 8 9 1066811 1001569 26066 30739 26343 0 3 353985 0 7812 = true := by
  decide +kernel

private theorem part_40 : entry 300 300 9 8 8 9 1066811 1001569 26066 26343 21306 2 3 327945 0 7812 = true := by
  decide +kernel

private theorem part_41 : entry 300 300 9 8 8 9 1066811 1001569 26066 21306 15653 2 3 295266 0 7812 = true := by
  decide +kernel

private theorem part_42 : entry 300 300 9 8 8 9 1066811 1001569 26066 15653 9808 2 3 253558 0 7812 = true := by
  decide +kernel

private theorem part_43 : entry 300 300 9 8 8 9 1066811 1001569 26066 9808 3963 2 3 201405 0 7812 = true := by
  decide +kernel

private theorem part_44 : entry 300 300 9 8 8 9 1066811 1001569 26066 3963 0 2 3 129239 0 7812 = true := by
  decide +kernel

private theorem chain_39 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 30739 0 7812 :=
  ChainAt.cons part_39 (ChainAt.cons part_40 (ChainAt.cons part_41 (ChainAt.cons part_42 (ChainAt.cons part_43 (ChainAt.endAt part_44)))))

private theorem part_45 : entry 300 300 9 8 8 9 1066811 1001569 26066 40732 38172 0 3 395028 7812 15625 = true := by
  decide +kernel

private theorem part_46 : entry 300 300 9 8 8 9 1066811 1001569 26066 38172 35977 0 3 381450 7812 15625 = true := by
  decide +kernel

private theorem part_47 : entry 300 300 9 8 8 9 1066811 1001569 26066 35977 33731 0 3 369399 7812 15625 = true := by
  decide +kernel

private theorem part_48 : entry 300 300 9 8 8 9 1066811 1001569 26066 33731 31476 0 3 356633 7812 15625 = true := by
  decide +kernel

private theorem part_49 : entry 300 300 9 8 8 9 1066811 1001569 26066 31476 29612 0 3 343323 7812 15625 = true := by
  decide +kernel

private theorem part_50 : entry 300 300 9 8 8 9 1066811 1001569 26066 29612 27786 0 3 331903 7812 15625 = true := by
  decide +kernel

private theorem part_51 : entry 300 300 9 8 8 9 1066811 1001569 26066 27786 26295 0 3 320308 7812 15625 = true := by
  decide +kernel

private theorem part_52 : entry 300 300 9 8 8 9 1066811 1001569 26066 26295 24628 2 3 310508 7812 15625 = true := by
  decide +kernel

private theorem part_53 : entry 300 300 9 8 8 9 1066811 1001569 26066 24628 22467 2 3 299155 7812 15625 = true := by
  decide +kernel

private theorem part_54 : entry 300 300 9 8 8 9 1066811 1001569 26066 22467 20011 2 3 283736 7812 15625 = true := by
  decide +kernel

private theorem part_55 : entry 300 300 9 8 8 9 1066811 1001569 26066 20011 17198 2 3 265078 7812 15625 = true := by
  decide +kernel

private theorem part_56 : entry 300 300 9 8 8 9 1066811 1001569 26066 17198 13982 2 3 241861 7812 15625 = true := by
  decide +kernel

private theorem part_57 : entry 300 300 9 8 8 9 1066811 1001569 26066 13982 10354 2 3 212057 7812 15625 = true := by
  decide +kernel

private theorem part_58 : entry 300 300 9 8 8 9 1066811 1001569 26066 10354 6164 2 3 171935 7812 15625 = true := by
  decide +kernel

private theorem part_59 : entry 300 300 9 8 8 9 1066811 1001569 26066 6164 260 2 3 106504 7812 15625 = true := by
  decide +kernel

private theorem chain_60 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 260 7812 15625 :=
  ChainAt.close (by decide +kernel : min 15625 (Maple.exteriorCost 260) < 7812)

private theorem chain_57 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 13982 7812 15625 :=
  ChainAt.cons part_57 (ChainAt.cons part_58 (ChainAt.cons part_59 (chain_60)))

private theorem chain_47 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 35977 7812 15625 :=
  ChainAt.cons part_47 (ChainAt.cons part_48 (ChainAt.cons part_49 (ChainAt.cons part_50 (ChainAt.cons part_51 (ChainAt.cons part_52 (ChainAt.cons part_53 (ChainAt.cons part_54 (ChainAt.cons part_55 (ChainAt.cons part_56 (chain_57))))))))))

private theorem chain_36 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 40732 0 15625 :=
  ChainAt.split (mid:=7812) (ChainAt.cons part_37 (ChainAt.cons part_38 (chain_39))) (ChainAt.cons part_45 (ChainAt.cons part_46 (chain_47)))

private theorem part_61 : entry 300 300 9 8 8 9 1066811 1001569 26066 47845 46554 0 2 419427 15625 31250 = true := by
  decide +kernel

private theorem part_63 : entry 300 300 9 8 8 9 1066811 1001569 26066 46554 44346 0 3 412927 15625 23437 = true := by
  decide +kernel

private theorem part_64 : entry 300 300 9 8 8 9 1066811 1001569 26066 44346 42510 0 3 401553 15625 23437 = true := by
  decide +kernel

private theorem part_65 : entry 300 300 9 8 8 9 1066811 1001569 26066 42510 40325 0 3 391832 15625 23437 = true := by
  decide +kernel

private theorem part_66 : entry 300 300 9 8 8 9 1066811 1001569 26066 40325 38034 0 3 379922 15625 23437 = true := by
  decide +kernel

private theorem part_67 : entry 300 300 9 8 8 9 1066811 1001569 26066 38034 36030 0 3 366997 15625 23437 = true := by
  decide +kernel

private theorem part_68 : entry 300 300 9 8 8 9 1066811 1001569 26066 36030 34006 0 3 355284 15625 23437 = true := by
  decide +kernel

private theorem part_69 : entry 300 300 9 8 8 9 1066811 1001569 26066 34006 32201 0 3 343025 15625 23437 = true := by
  decide +kernel

private theorem part_70 : entry 300 300 9 8 8 9 1066811 1001569 26066 32201 30397 0 3 331686 15625 23437 = true := by
  decide +kernel

private theorem part_71 : entry 300 300 9 8 8 9 1066811 1001569 26066 30397 28521 0 3 319928 15625 23437 = true := by
  decide +kernel

private theorem part_72 : entry 300 300 9 8 8 9 1066811 1001569 26066 28521 26953 0 3 307192 15625 23437 = true := by
  decide +kernel

private theorem part_73 : entry 300 300 9 8 8 9 1066811 1001569 26066 26953 25417 0 3 296099 15625 23437 = true := by
  decide +kernel

private theorem part_74 : entry 300 300 9 8 8 9 1066811 1001569 26066 25417 24134 0 3 284783 15625 23437 = true := by
  decide +kernel

private theorem part_75 : entry 300 300 9 8 8 9 1066811 1001569 26066 24134 22836 0 3 274948 15625 23437 = true := by
  decide +kernel

private theorem part_76 : entry 300 300 9 8 8 9 1066811 1001569 26066 22836 21633 2 3 264598 15625 23437 = true := by
  decide +kernel

private theorem part_77 : entry 300 300 9 8 8 9 1066811 1001569 26066 21633 20049 2 3 254599 15625 23437 = true := by
  decide +kernel

private theorem part_78 : entry 300 300 9 8 8 9 1066811 1001569 26066 20049 18223 2 3 240748 15625 23437 = true := by
  decide +kernel

private theorem part_79 : entry 300 300 9 8 8 9 1066811 1001569 26066 18223 16019 2 3 223621 15625 23437 = true := by
  decide +kernel

private theorem part_80 : entry 300 300 9 8 8 9 1066811 1001569 26066 16019 13360 2 3 200811 15625 23437 = true := by
  decide +kernel

private theorem part_81 : entry 300 300 9 8 8 9 1066811 1001569 26066 13360 10047 2 3 168740 15625 23437 = true := by
  decide +kernel

private theorem part_82 : entry 300 300 9 8 8 9 1066811 1001569 26066 10047 4909 2 3 114783 15625 23437 = true := by
  decide +kernel

private theorem chain_83 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 4909 15625 23437 :=
  ChainAt.close (by decide +kernel : min 23437 (Maple.exteriorCost 4909) < 15625)

private theorem chain_76 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 22836 15625 23437 :=
  ChainAt.cons part_76 (ChainAt.cons part_77 (ChainAt.cons part_78 (ChainAt.cons part_79 (ChainAt.cons part_80 (ChainAt.cons part_81 (ChainAt.cons part_82 (chain_83)))))))

private theorem chain_66 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 40325 15625 23437 :=
  ChainAt.cons part_66 (ChainAt.cons part_67 (ChainAt.cons part_68 (ChainAt.cons part_69 (ChainAt.cons part_70 (ChainAt.cons part_71 (ChainAt.cons part_72 (ChainAt.cons part_73 (ChainAt.cons part_74 (ChainAt.cons part_75 (chain_76))))))))))

private theorem part_84 : entry 300 300 9 8 8 9 1066811 1001569 26066 46554 44118 0 3 400792 23437 31250 = true := by
  decide +kernel

private theorem part_85 : entry 300 300 9 8 8 9 1066811 1001569 26066 44118 41567 0 3 387531 23437 31250 = true := by
  decide +kernel

private theorem part_86 : entry 300 300 9 8 8 9 1066811 1001569 26066 41567 38701 0 3 373100 23437 31250 = true := by
  decide +kernel

private theorem part_87 : entry 300 300 9 8 8 9 1066811 1001569 26066 38701 35643 0 3 356133 23437 31250 = true := by
  decide +kernel

private theorem part_88 : entry 300 300 9 8 8 9 1066811 1001569 26066 35643 32416 0 3 337009 23437 31250 = true := by
  decide +kernel

private theorem part_89 : entry 300 300 9 8 8 9 1066811 1001569 26066 32416 29238 0 3 315457 23437 31250 = true := by
  decide +kernel

private theorem part_90 : entry 300 300 9 8 8 9 1066811 1001569 26066 29238 26208 0 3 292529 23437 31250 = true := by
  decide +kernel

private theorem part_91 : entry 300 300 9 8 8 9 1066811 1001569 26066 26208 23156 0 3 268654 23437 31250 = true := by
  decide +kernel

private theorem part_92 : entry 300 300 9 8 8 9 1066811 1001569 26066 23156 20116 0 3 241944 23437 31250 = true := by
  decide +kernel

private theorem part_93 : entry 300 300 9 8 8 9 1066811 1001569 26066 20116 17055 0 3 211540 23437 31250 = true := by
  decide +kernel

private theorem part_94 : entry 300 300 9 8 8 9 1066811 1001569 26066 17055 12790 2 3 174742 23437 31250 = true := by
  decide +kernel

private theorem part_95 : entry 300 300 9 8 8 9 1066811 1001569 26066 12790 5122 2 3 96308 23437 31250 = true := by
  decide +kernel

private theorem chain_96 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 5122 23437 31250 :=
  ChainAt.close (by decide +kernel : min 31250 (Maple.exteriorCost 5122) < 23437)

private theorem chain_87 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 38701 23437 31250 :=
  ChainAt.cons part_87 (ChainAt.cons part_88 (ChainAt.cons part_89 (ChainAt.cons part_90 (ChainAt.cons part_91 (ChainAt.cons part_92 (ChainAt.cons part_93 (ChainAt.cons part_94 (ChainAt.cons part_95 (chain_96)))))))))

private theorem chain_62 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 46554 15625 31250 :=
  ChainAt.split (mid:=23437) (ChainAt.cons part_63 (ChainAt.cons part_64 (ChainAt.cons part_65 (chain_66)))) (ChainAt.cons part_84 (ChainAt.cons part_85 (ChainAt.cons part_86 (chain_87))))

private theorem chain_33 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 47845 0 31250 :=
  ChainAt.split (mid:=15625) (ChainAt.cons part_34 (ChainAt.cons part_35 (chain_36))) (ChainAt.cons part_61 (chain_62))

private theorem part_97 : entry 300 300 9 8 8 9 1066811 1001569 26066 58506 54253 0 2 449916 31250 62500 = true := by
  decide +kernel

private theorem part_98 : entry 300 300 9 8 8 9 1066811 1001569 26066 54253 52069 0 2 428905 31250 62500 = true := by
  decide +kernel

private theorem part_100 : entry 300 300 9 8 8 9 1066811 1001569 26066 52069 48748 0 2 417667 31250 46875 = true := by
  decide +kernel

private theorem part_101 : entry 300 300 9 8 8 9 1066811 1001569 26066 48748 47179 0 2 399918 31250 46875 = true := by
  decide +kernel

private theorem part_103 : entry 300 300 9 8 8 9 1066811 1001569 26066 47179 44366 0 3 391225 31250 39062 = true := by
  decide +kernel

private theorem part_104 : entry 300 300 9 8 8 9 1066811 1001569 26066 44366 41298 0 3 375085 31250 39062 = true := by
  decide +kernel

private theorem part_105 : entry 300 300 9 8 8 9 1066811 1001569 26066 41298 37935 0 3 356561 31250 39062 = true := by
  decide +kernel

private theorem part_106 : entry 300 300 9 8 8 9 1066811 1001569 26066 37935 34339 0 3 334945 31250 39062 = true := by
  decide +kernel

private theorem part_107 : entry 300 300 9 8 8 9 1066811 1001569 26066 34339 30719 0 3 309962 31250 39062 = true := by
  decide +kernel

private theorem part_108 : entry 300 300 9 8 8 9 1066811 1001569 26066 30719 27071 0 3 282279 31250 39062 = true := by
  decide +kernel

private theorem part_109 : entry 300 300 9 8 8 9 1066811 1001569 26066 27071 23214 0 3 250826 31250 39062 = true := by
  decide +kernel

private theorem part_110 : entry 300 300 9 8 8 9 1066811 1001569 26066 23214 18993 0 3 211595 31250 39062 = true := by
  decide +kernel

private theorem part_111 : entry 300 300 9 8 8 9 1066811 1001569 26066 18993 13948 0 3 154787 31250 39062 = true := by
  decide +kernel

private theorem chain_112 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 13948 31250 39062 :=
  ChainAt.close (by decide +kernel : min 39062 (Maple.exteriorCost 13948) < 31250)

private theorem chain_106 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 37935 31250 39062 :=
  ChainAt.cons part_106 (ChainAt.cons part_107 (ChainAt.cons part_108 (ChainAt.cons part_109 (ChainAt.cons part_110 (ChainAt.cons part_111 (chain_112))))))

private theorem part_113 : entry 300 300 9 8 8 9 1066811 1001569 26066 47179 43892 0 3 377237 39062 46875 = true := by
  decide +kernel

private theorem part_114 : entry 300 300 9 8 8 9 1066811 1001569 26066 43892 40129 0 3 356991 39062 46875 = true := by
  decide +kernel

private theorem part_115 : entry 300 300 9 8 8 9 1066811 1001569 26066 40129 36051 0 3 332082 39062 46875 = true := by
  decide +kernel

private theorem part_116 : entry 300 300 9 8 8 9 1066811 1001569 26066 36051 31661 0 3 302408 39062 46875 = true := by
  decide +kernel

private theorem part_117 : entry 300 300 9 8 8 9 1066811 1001569 26066 31661 26719 0 3 266106 39062 46875 = true := by
  decide +kernel

private theorem part_118 : entry 300 300 9 8 8 9 1066811 1001569 26066 26719 21021 0 3 216402 39062 46875 = true := by
  decide +kernel

private theorem part_119 : entry 300 300 9 8 8 9 1066811 1001569 26066 21021 14136 0 3 128917 39062 46875 = true := by
  decide +kernel

private theorem chain_120 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 14136 39062 46875 :=
  ChainAt.close (by decide +kernel : min 46875 (Maple.exteriorCost 14136) < 39062)

private theorem chain_116 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 36051 39062 46875 :=
  ChainAt.cons part_116 (ChainAt.cons part_117 (ChainAt.cons part_118 (ChainAt.cons part_119 (chain_120))))

private theorem chain_102 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 47179 31250 46875 :=
  ChainAt.split (mid:=39062) (ChainAt.cons part_103 (ChainAt.cons part_104 (ChainAt.cons part_105 (chain_106)))) (ChainAt.cons part_113 (ChainAt.cons part_114 (ChainAt.cons part_115 (chain_116))))

private theorem part_121 : entry 300 300 9 8 8 9 1066811 1001569 26066 52069 48388 0 2 391857 46875 62500 = true := by
  decide +kernel

private theorem part_122 : entry 300 300 9 8 8 9 1066811 1001569 26066 48388 45446 0 3 369583 46875 62500 = true := by
  decide +kernel

private theorem part_123 : entry 300 300 9 8 8 9 1066811 1001569 26066 45446 41746 0 3 350595 46875 62500 = true := by
  decide +kernel

private theorem part_124 : entry 300 300 9 8 8 9 1066811 1001569 26066 41746 37770 0 3 324857 46875 62500 = true := by
  decide +kernel

private theorem part_125 : entry 300 300 9 8 8 9 1066811 1001569 26066 37770 33196 0 3 294192 46875 62500 = true := by
  decide +kernel

private theorem part_126 : entry 300 300 9 8 8 9 1066811 1001569 26066 33196 28271 0 3 253264 46875 62500 = true := by
  decide +kernel

private theorem part_127 : entry 300 300 9 8 8 9 1066811 1001569 26066 28271 22302 0 3 196945 46875 62500 = true := by
  decide +kernel

private theorem chain_128 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 22302 46875 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 22302) < 46875)

private theorem chain_127 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 28271 46875 62500 :=
  ChainAt.cons part_127 (chain_128)

private theorem chain_99 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 52069 31250 62500 :=
  ChainAt.split (mid:=46875) (ChainAt.cons part_100 (ChainAt.cons part_101 (chain_102))) (ChainAt.cons part_121 (ChainAt.cons part_122 (ChainAt.cons part_123 (ChainAt.cons part_124 (ChainAt.cons part_125 (ChainAt.cons part_126 (chain_127)))))))

private theorem chain_29 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 58506 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons part_30 (ChainAt.cons part_31 (ChainAt.cons part_32 (chain_33)))) (ChainAt.cons part_97 (ChainAt.cons part_98 (chain_99)))

private theorem chain_19 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 153483 0 62500 :=
  ChainAt.cons part_19 (ChainAt.cons part_20 (ChainAt.cons part_21 (ChainAt.cons part_22 (ChainAt.cons part_23 (ChainAt.cons part_24 (ChainAt.cons part_25 (ChainAt.cons part_26 (ChainAt.cons part_27 (ChainAt.cons part_28 (chain_29))))))))))

private theorem part_129 : entry 300 300 9 8 8 9 1066811 1001569 26066 153483 137275 0 2 767859 62500 125000 = true := by
  decide +kernel

private theorem part_130 : entry 300 300 9 8 8 9 1066811 1001569 26066 137275 119695 0 2 720056 62500 125000 = true := by
  decide +kernel

private theorem part_131 : entry 300 300 9 8 8 9 1066811 1001569 26066 119695 100731 0 2 663903 62500 125000 = true := by
  decide +kernel

private theorem part_132 : entry 300 300 9 8 8 9 1066811 1001569 26066 100731 83213 0 2 596711 62500 125000 = true := by
  decide +kernel

private theorem part_133 : entry 300 300 9 8 8 9 1066811 1001569 26066 83213 71005 0 2 526006 62500 125000 = true := by
  decide +kernel

private theorem part_134 : entry 300 300 9 8 8 9 1066811 1001569 26066 71005 62817 0 2 469476 62500 125000 = true := by
  decide +kernel

private theorem part_135 : entry 300 300 9 8 8 9 1066811 1001569 26066 62817 58058 0 2 426631 62500 125000 = true := by
  decide +kernel

private theorem part_136 : entry 300 300 9 8 8 9 1066811 1001569 26066 58058 55422 0 2 399209 62500 125000 = true := by
  decide +kernel

private theorem part_137 : entry 300 300 9 8 8 9 1066811 1001569 26066 55422 53572 0 2 383000 62500 125000 = true := by
  decide +kernel

private theorem part_138 : entry 300 300 9 8 8 9 1066811 1001569 26066 53572 51976 0 2 371112 62500 125000 = true := by
  decide +kernel

private theorem part_140 : entry 300 300 9 8 8 9 1066811 1001569 26066 51976 48194 0 3 360470 62500 86251 = true := by
  decide +kernel

private theorem part_141 : entry 300 300 9 8 8 9 1066811 1001569 26066 48194 43506 0 3 333570 62500 86251 = true := by
  decide +kernel

private theorem part_142 : entry 300 300 9 8 8 9 1066811 1001569 26066 43506 37688 0 3 295900 62500 86251 = true := by
  decide +kernel

private theorem part_143 : entry 300 300 9 8 8 9 1066811 1001569 26066 37688 29446 0 3 238050 62500 86251 = true := by
  decide +kernel

private theorem chain_144 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 29446 62500 86251 :=
  ChainAt.close (by decide +kernel : min 86251 (Maple.exteriorCost 29446) < 62500)

private theorem part_145 : entry 300 300 9 8 8 9 1066811 1001569 26066 51976 45147 0 3 296567 86251 125000 = true := by
  decide +kernel

private theorem part_146 : entry 300 300 9 8 8 9 1066811 1001569 26066 45147 33314 0 3 214186 86251 125000 = true := by
  decide +kernel

private theorem chain_147 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 33314 86251 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 33314) < 86251)

private theorem chain_139 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 51976 62500 125000 :=
  ChainAt.split (mid:=86251) (ChainAt.cons part_140 (ChainAt.cons part_141 (ChainAt.cons part_142 (ChainAt.cons part_143 (chain_144))))) (ChainAt.cons part_145 (ChainAt.cons part_146 (chain_147)))

private theorem chain_129 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 153483 62500 125000 :=
  ChainAt.cons part_129 (ChainAt.cons part_130 (ChainAt.cons part_131 (ChainAt.cons part_132 (ChainAt.cons part_133 (ChainAt.cons part_134 (ChainAt.cons part_135 (ChainAt.cons part_136 (ChainAt.cons part_137 (ChainAt.cons part_138 (chain_139))))))))))

private theorem chain_18 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 153483 0 125000 :=
  ChainAt.split (mid:=62500) (chain_19) (chain_129)

private theorem part_148 : entry 300 300 9 8 8 9 1066811 1001569 26066 195801 178723 0 2 869164 125000 250000 = true := by
  decide +kernel

private theorem part_149 : entry 300 300 9 8 8 9 1066811 1001569 26066 178723 164848 0 2 821528 125000 250000 = true := by
  decide +kernel

private theorem part_150 : entry 300 300 9 8 8 9 1066811 1001569 26066 164848 154546 0 2 780268 125000 250000 = true := by
  decide +kernel

private theorem part_151 : entry 300 300 9 8 8 9 1066811 1001569 26066 154546 145808 0 2 747858 125000 250000 = true := by
  decide +kernel

private theorem part_152 : entry 300 300 9 8 8 9 1066811 1001569 26066 145808 130290 0 2 718976 125000 250000 = true := by
  decide +kernel

private theorem part_153 : entry 300 300 9 8 8 9 1066811 1001569 26066 130290 113410 0 2 663858 125000 250000 = true := by
  decide +kernel

private theorem part_154 : entry 300 300 9 8 8 9 1066811 1001569 26066 113410 97058 0 2 596592 125000 250000 = true := by
  decide +kernel

private theorem part_155 : entry 300 300 9 8 8 9 1066811 1001569 26066 97058 81161 0 2 520581 125000 250000 = true := by
  decide +kernel

private theorem part_156 : entry 300 300 9 8 8 9 1066811 1001569 26066 81161 66391 0 2 428782 125000 250000 = true := by
  decide +kernel

private theorem part_157 : entry 300 300 9 8 8 9 1066811 1001569 26066 66391 53038 0 2 304939 125000 250000 = true := by
  decide +kernel

private theorem chain_158 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 53038 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 53038) < 125000)

private theorem chain_157 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 66391 125000 250000 :=
  ChainAt.cons part_157 (chain_158)

private theorem chain_9 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 195801 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons part_10 (ChainAt.cons part_11 (ChainAt.cons part_12 (ChainAt.cons part_13 (ChainAt.cons part_14 (ChainAt.cons part_15 (ChainAt.cons part_16 (ChainAt.cons part_17 (chain_18))))))))) (ChainAt.cons part_148 (ChainAt.cons part_149 (ChainAt.cons part_150 (ChainAt.cons part_151 (ChainAt.cons part_152 (ChainAt.cons part_153 (ChainAt.cons part_154 (ChainAt.cons part_155 (ChainAt.cons part_156 (chain_157))))))))))

private theorem part_159 : entry 300 300 9 8 8 9 1066811 1001569 26066 235507 196196 0 2 963636 250000 500000 = true := by
  decide +kernel

private theorem part_160 : entry 300 300 9 8 8 9 1066811 1001569 26066 196196 183845 0 2 842643 250000 500000 = true := by
  decide +kernel

private theorem part_161 : entry 300 300 9 8 8 9 1066811 1001569 26066 183845 172490 0 2 799118 250000 500000 = true := by
  decide +kernel

private theorem part_162 : entry 300 300 9 8 8 9 1066811 1001569 26066 172490 156020 0 2 755788 250000 500000 = true := by
  decide +kernel

private theorem part_163 : entry 300 300 9 8 8 9 1066811 1001569 26066 156020 134877 0 2 685284 250000 500000 = true := by
  decide +kernel

private theorem part_164 : entry 300 300 9 8 8 9 1066811 1001569 26066 134877 103898 0 2 572721 250000 500000 = true := by
  decide +kernel

private theorem chain_165 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 103898 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 103898) < 250000)

private theorem chain_164 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 134877 250000 500000 :=
  ChainAt.cons part_164 (chain_165)

private theorem chain_3 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 235507 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons part_4 (ChainAt.cons part_5 (ChainAt.cons part_6 (ChainAt.cons part_7 (ChainAt.cons part_8 (chain_9)))))) (ChainAt.cons part_159 (ChainAt.cons part_160 (ChainAt.cons part_161 (ChainAt.cons part_162 (ChainAt.cons part_163 (chain_164))))))

private theorem part_166 : entry 300 300 9 8 8 9 1066811 1001569 26066 254000 208418 0 2 0 500000 1000000 = true := by
  decide +kernel

private theorem part_167 : entry 300 300 9 8 8 9 1066811 1001569 26066 208418 157013 0 2 792596 500000 1000000 = true := by
  decide +kernel

private theorem chain_168 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 157013 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 157013) < 500000)

private theorem chain_0 : ChainAt 300 300 9 8 8 9 1066811 1001569 26066 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons part_1 (ChainAt.cons part_2 (chain_3))) (ChainAt.cons part_166 (ChainAt.cons part_167 (chain_168)))

private theorem covered : Covers 300 300 9 8 8 9 1066811 1001569 26066 :=
  chain_0

private theorem checked : verify 300 8 9 9 1066811 1001569 26066 1 = true := by
  decide +kernel

theorem closeK8H9B9N300M300 (hp : Cliff.Rates) (w : Witness F n c B) (r : Second F c x Y) (hn : 300 ≤ n) (hm : n ≤ 300) (hk : 8 ≤ Y.card)
    (hy : Y.card ≤ 8) (hb : 9 ≤ B.card) (hu : B.card ≤ 9) : F.card ≤ szabo n :=
  finish hp w r (by decide : 300 ≤ 300) hn hm (by decide) (by decide : 2 ≤ 8) hk hy
    (by decide : 8 < 9) (by decide) (by decide) hb hu (by decide) checked covered

end Crag
end
end Conjectures.Erdos272
