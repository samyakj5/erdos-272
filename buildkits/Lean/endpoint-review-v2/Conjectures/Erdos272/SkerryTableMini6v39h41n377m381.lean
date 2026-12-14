module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 6 and an avoider of size between 39 and 41. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini6v39h41n377m381_0 : entry 377 381 41 6220 86134 6 6 39 254000 103297 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_1 : entry 377 381 41 6220 86134 6 6 39 103297 59088 1 4 646132 0 1000000 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_2 : entry 377 381 41 6220 86134 6 6 39 59088 49827 1 5 489495 0 1000000 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_3 : entry 377 381 41 6220 86134 6 6 39 49827 47788 1 5 449774 0 1000000 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_5 : entry 377 381 41 6220 86134 6 6 39 47788 44707 1 5 440544 0 50320 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_7 : entry 377 381 41 6220 86134 6 6 39 44707 42612 1 5 426215 0 25160 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_10 : entry 377 381 41 6220 86134 6 6 39 42612 39134 2 7 416188 0 6290 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_11 : entry 377 381 41 6220 86134 6 6 39 39134 34720 2 7 398981 0 6290 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_12 : entry 377 381 41 6220 86134 6 6 39 34720 28685 2 7 376001 0 6290 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_13 : entry 377 381 41 6220 86134 6 6 39 28685 19621 2 7 342067 0 6290 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_14 : entry 377 381 41 6220 86134 6 6 39 19621 6434 2 7 283484 0 6290 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_15 : entry 377 381 41 6220 86134 6 6 39 6434 0 2 7 163759 0 6290 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_13 : ChainAt 377 381 41 6220 86134 6 6 39 28685 0 6290 :=
  ChainAt.cons partMini6v39h41n377m381_13 (ChainAt.cons partMini6v39h41n377m381_14 (ChainAt.endAt partMini6v39h41n377m381_15))

private theorem partMini6v39h41n377m381_16 : entry 377 381 41 6220 86134 6 6 39 42612 40408 2 7 407000 6290 12580 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_17 : entry 377 381 41 6220 86134 6 6 39 40408 37274 2 7 395748 6290 12580 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_18 : entry 377 381 41 6220 86134 6 6 39 37274 32710 2 7 379159 6290 12580 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_19 : entry 377 381 41 6220 86134 6 6 39 32710 26381 2 7 353572 6290 12580 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_20 : entry 377 381 41 6220 86134 6 6 39 26381 16971 2 7 314557 6290 12580 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_21 : entry 377 381 41 6220 86134 6 6 39 16971 3872 2 7 244877 6290 12580 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_22 : entry 377 381 41 6220 86134 6 6 39 3872 0 2 7 63916 6290 12580 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_19 : ChainAt 377 381 41 6220 86134 6 6 39 32710 6290 12580 :=
  ChainAt.cons partMini6v39h41n377m381_19 (ChainAt.cons partMini6v39h41n377m381_20 (ChainAt.cons partMini6v39h41n377m381_21 (ChainAt.endAt partMini6v39h41n377m381_22)))

private theorem chainMini6v39h41n377m381_9 : ChainAt 377 381 41 6220 86134 6 6 39 42612 0 12580 :=
  ChainAt.split (mid:=6290) (ChainAt.cons partMini6v39h41n377m381_10 (ChainAt.cons partMini6v39h41n377m381_11 (ChainAt.cons partMini6v39h41n377m381_12 (chainMini6v39h41n377m381_13)))) (ChainAt.cons partMini6v39h41n377m381_16 (ChainAt.cons partMini6v39h41n377m381_17 (ChainAt.cons partMini6v39h41n377m381_18 (chainMini6v39h41n377m381_19))))

private theorem partMini6v39h41n377m381_25 : entry 377 381 41 6220 86134 6 6 39 42612 39641 2 7 397289 12580 15725 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_26 : entry 377 381 41 6220 86134 6 6 39 39641 35186 2 7 381376 12580 15725 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_27 : entry 377 381 41 6220 86134 6 6 39 35186 29101 2 7 356124 12580 15725 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_28 : entry 377 381 41 6220 86134 6 6 39 29101 20268 2 7 318243 12580 15725 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_29 : entry 377 381 41 6220 86134 6 6 39 20268 8119 2 7 252706 12580 15725 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_30 : entry 377 381 41 6220 86134 6 6 39 8119 0 2 7 102368 12580 15725 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_27 : ChainAt 377 381 41 6220 86134 6 6 39 35186 12580 15725 :=
  ChainAt.cons partMini6v39h41n377m381_27 (ChainAt.cons partMini6v39h41n377m381_28 (ChainAt.cons partMini6v39h41n377m381_29 (ChainAt.endAt partMini6v39h41n377m381_30)))

private theorem partMini6v39h41n377m381_31 : entry 377 381 41 6220 86134 6 6 39 42612 39780 2 7 392215 15725 18870 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_32 : entry 377 381 41 6220 86134 6 6 39 39780 35999 2 7 376715 15725 18870 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_33 : entry 377 381 41 6220 86134 6 6 39 35999 30692 2 7 354907 15725 18870 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_34 : entry 377 381 41 6220 86134 6 6 39 30692 23101 2 7 321657 15725 18870 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_35 : entry 377 381 41 6220 86134 6 6 39 23101 12210 2 7 266448 15725 18870 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_36 : entry 377 381 41 6220 86134 6 6 39 12210 0 2 7 151865 15725 18870 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_33 : ChainAt 377 381 41 6220 86134 6 6 39 35999 15725 18870 :=
  ChainAt.cons partMini6v39h41n377m381_33 (ChainAt.cons partMini6v39h41n377m381_34 (ChainAt.cons partMini6v39h41n377m381_35 (ChainAt.endAt partMini6v39h41n377m381_36)))

private theorem chainMini6v39h41n377m381_24 : ChainAt 377 381 41 6220 86134 6 6 39 42612 12580 18870 :=
  ChainAt.split (mid:=15725) (ChainAt.cons partMini6v39h41n377m381_25 (ChainAt.cons partMini6v39h41n377m381_26 (chainMini6v39h41n377m381_27))) (ChainAt.cons partMini6v39h41n377m381_31 (ChainAt.cons partMini6v39h41n377m381_32 (chainMini6v39h41n377m381_33)))

private theorem partMini6v39h41n377m381_38 : entry 377 381 41 6220 86134 6 6 39 42612 40259 2 7 386984 18870 22015 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_39 : entry 377 381 41 6220 86134 6 6 39 40259 36470 2 7 373846 18870 22015 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_40 : entry 377 381 41 6220 86134 6 6 39 36470 31213 2 7 351592 18870 22015 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_41 : entry 377 381 41 6220 86134 6 6 39 31213 23708 2 7 317955 18870 22015 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_42 : entry 377 381 41 6220 86134 6 6 39 23708 13369 2 7 261888 18870 22015 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_43 : entry 377 381 41 6220 86134 6 6 39 13369 1101 2 7 149059 18870 22015 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_44 : ChainAt 377 381 41 6220 86134 6 6 39 1101 18870 22015 :=
  ChainAt.close (by decide +kernel : min 22015 (Maple.exteriorCost 1101) < 18870)

private theorem chainMini6v39h41n377m381_40 : ChainAt 377 381 41 6220 86134 6 6 39 36470 18870 22015 :=
  ChainAt.cons partMini6v39h41n377m381_40 (ChainAt.cons partMini6v39h41n377m381_41 (ChainAt.cons partMini6v39h41n377m381_42 (ChainAt.cons partMini6v39h41n377m381_43 (chainMini6v39h41n377m381_44))))

private theorem partMini6v39h41n377m381_45 : entry 377 381 41 6220 86134 6 6 39 42612 40201 2 7 381583 22015 25160 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_46 : entry 377 381 41 6220 86134 6 6 39 40201 36844 2 7 367780 22015 25160 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_47 : entry 377 381 41 6220 86134 6 6 39 36844 32035 2 7 347577 22015 25160 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_48 : entry 377 381 41 6220 86134 6 6 39 32035 25034 2 7 316201 22015 25160 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_49 : entry 377 381 41 6220 86134 6 6 39 25034 15397 2 7 263237 22015 25160 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_50 : entry 377 381 41 6220 86134 6 6 39 15397 3690 2 7 159672 22015 25160 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_51 : ChainAt 377 381 41 6220 86134 6 6 39 3690 22015 25160 :=
  ChainAt.close (by decide +kernel : min 25160 (Maple.exteriorCost 3690) < 22015)

private theorem chainMini6v39h41n377m381_47 : ChainAt 377 381 41 6220 86134 6 6 39 36844 22015 25160 :=
  ChainAt.cons partMini6v39h41n377m381_47 (ChainAt.cons partMini6v39h41n377m381_48 (ChainAt.cons partMini6v39h41n377m381_49 (ChainAt.cons partMini6v39h41n377m381_50 (chainMini6v39h41n377m381_51))))

private theorem chainMini6v39h41n377m381_37 : ChainAt 377 381 41 6220 86134 6 6 39 42612 18870 25160 :=
  ChainAt.split (mid:=22015) (ChainAt.cons partMini6v39h41n377m381_38 (ChainAt.cons partMini6v39h41n377m381_39 (chainMini6v39h41n377m381_40))) (ChainAt.cons partMini6v39h41n377m381_45 (ChainAt.cons partMini6v39h41n377m381_46 (chainMini6v39h41n377m381_47)))

private theorem chainMini6v39h41n377m381_23 : ChainAt 377 381 41 6220 86134 6 6 39 42612 12580 25160 :=
  ChainAt.split (mid:=18870) (chainMini6v39h41n377m381_24) (chainMini6v39h41n377m381_37)

private theorem chainMini6v39h41n377m381_8 : ChainAt 377 381 41 6220 86134 6 6 39 42612 0 25160 :=
  ChainAt.split (mid:=12580) (chainMini6v39h41n377m381_9) (chainMini6v39h41n377m381_23)

private theorem partMini6v39h41n377m381_54 : entry 377 381 41 6220 86134 6 6 39 44707 42468 1 5 387856 25160 31450 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_56 : entry 377 381 41 6220 86134 6 6 39 42468 40468 2 5 375172 25160 28305 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_57 : entry 377 381 41 6220 86134 6 6 39 40468 37561 2 7 363435 25160 28305 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_58 : entry 377 381 41 6220 86134 6 6 39 37561 33291 2 7 345602 25160 28305 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_59 : entry 377 381 41 6220 86134 6 6 39 33291 26914 2 7 317418 25160 28305 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_60 : entry 377 381 41 6220 86134 6 6 39 26914 18165 2 7 269262 25160 28305 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_61 : entry 377 381 41 6220 86134 6 6 39 18165 7053 2 7 180063 25160 28305 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_62 : ChainAt 377 381 41 6220 86134 6 6 39 7053 25160 28305 :=
  ChainAt.close (by decide +kernel : min 28305 (Maple.exteriorCost 7053) < 25160)

private theorem chainMini6v39h41n377m381_58 : ChainAt 377 381 41 6220 86134 6 6 39 37561 25160 28305 :=
  ChainAt.cons partMini6v39h41n377m381_58 (ChainAt.cons partMini6v39h41n377m381_59 (ChainAt.cons partMini6v39h41n377m381_60 (ChainAt.cons partMini6v39h41n377m381_61 (chainMini6v39h41n377m381_62))))

private theorem partMini6v39h41n377m381_63 : entry 377 381 41 6220 86134 6 6 39 42468 40374 2 5 369372 28305 31450 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_64 : entry 377 381 41 6220 86134 6 6 39 40374 37380 2 7 356735 28305 31450 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_65 : entry 377 381 41 6220 86134 6 6 39 37380 33019 2 7 337762 28305 31450 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_66 : entry 377 381 41 6220 86134 6 6 39 33019 26521 2 7 307805 28305 31450 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_67 : entry 377 381 41 6220 86134 6 6 39 26521 17610 2 7 255861 28305 31450 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_68 : entry 377 381 41 6220 86134 6 6 39 17610 6749 2 7 152599 28305 31450 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_69 : ChainAt 377 381 41 6220 86134 6 6 39 6749 28305 31450 :=
  ChainAt.close (by decide +kernel : min 31450 (Maple.exteriorCost 6749) < 28305)

private theorem chainMini6v39h41n377m381_65 : ChainAt 377 381 41 6220 86134 6 6 39 37380 28305 31450 :=
  ChainAt.cons partMini6v39h41n377m381_65 (ChainAt.cons partMini6v39h41n377m381_66 (ChainAt.cons partMini6v39h41n377m381_67 (ChainAt.cons partMini6v39h41n377m381_68 (chainMini6v39h41n377m381_69))))

private theorem chainMini6v39h41n377m381_55 : ChainAt 377 381 41 6220 86134 6 6 39 42468 25160 31450 :=
  ChainAt.split (mid:=28305) (ChainAt.cons partMini6v39h41n377m381_56 (ChainAt.cons partMini6v39h41n377m381_57 (chainMini6v39h41n377m381_58))) (ChainAt.cons partMini6v39h41n377m381_63 (ChainAt.cons partMini6v39h41n377m381_64 (chainMini6v39h41n377m381_65)))

private theorem partMini6v39h41n377m381_70 : entry 377 381 41 6220 86134 6 6 39 44707 42809 1 5 376716 31450 37740 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_73 : entry 377 381 41 6220 86134 6 6 39 42809 40700 2 5 365428 31450 33022 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_74 : entry 377 381 41 6220 86134 6 6 39 40700 37293 2 7 352415 31450 33022 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_75 : entry 377 381 41 6220 86134 6 6 39 37293 32455 2 7 330184 31450 33022 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_76 : entry 377 381 41 6220 86134 6 6 39 32455 25451 2 7 295378 31450 33022 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_77 : entry 377 381 41 6220 86134 6 6 39 25451 15969 2 7 234517 31450 33022 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_78 : entry 377 381 41 6220 86134 6 6 39 15969 3963 2 7 79114 31450 33022 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_79 : ChainAt 377 381 41 6220 86134 6 6 39 3963 31450 33022 :=
  ChainAt.close (by decide +kernel : min 33022 (Maple.exteriorCost 3963) < 31450)

private theorem chainMini6v39h41n377m381_74 : ChainAt 377 381 41 6220 86134 6 6 39 40700 31450 33022 :=
  ChainAt.cons partMini6v39h41n377m381_74 (ChainAt.cons partMini6v39h41n377m381_75 (ChainAt.cons partMini6v39h41n377m381_76 (ChainAt.cons partMini6v39h41n377m381_77 (ChainAt.cons partMini6v39h41n377m381_78 (chainMini6v39h41n377m381_79)))))

private theorem partMini6v39h41n377m381_80 : entry 377 381 41 6220 86134 6 6 39 42809 40438 2 5 362366 33022 34595 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_81 : entry 377 381 41 6220 86134 6 6 39 40438 37183 2 7 347481 33022 34595 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_82 : entry 377 381 41 6220 86134 6 6 39 37183 32502 2 7 325802 33022 34595 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_83 : entry 377 381 41 6220 86134 6 6 39 32502 25693 2 7 291414 33022 34595 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_84 : entry 377 381 41 6220 86134 6 6 39 25693 16446 2 7 230826 33022 34595 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_85 : entry 377 381 41 6220 86134 6 6 39 16446 4200 2 7 65174 33022 34595 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_86 : ChainAt 377 381 41 6220 86134 6 6 39 4200 33022 34595 :=
  ChainAt.close (by decide +kernel : min 34595 (Maple.exteriorCost 4200) < 33022)

private theorem chainMini6v39h41n377m381_81 : ChainAt 377 381 41 6220 86134 6 6 39 40438 33022 34595 :=
  ChainAt.cons partMini6v39h41n377m381_81 (ChainAt.cons partMini6v39h41n377m381_82 (ChainAt.cons partMini6v39h41n377m381_83 (ChainAt.cons partMini6v39h41n377m381_84 (ChainAt.cons partMini6v39h41n377m381_85 (chainMini6v39h41n377m381_86)))))

private theorem chainMini6v39h41n377m381_72 : ChainAt 377 381 41 6220 86134 6 6 39 42809 31450 34595 :=
  ChainAt.split (mid:=33022) (ChainAt.cons partMini6v39h41n377m381_73 (chainMini6v39h41n377m381_74)) (ChainAt.cons partMini6v39h41n377m381_80 (chainMini6v39h41n377m381_81))

private theorem partMini6v39h41n377m381_88 : entry 377 381 41 6220 86134 6 6 39 42809 40569 2 5 359244 34595 36167 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_89 : entry 377 381 41 6220 86134 6 6 39 40569 37456 2 7 344985 34595 36167 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_90 : entry 377 381 41 6220 86134 6 6 39 37456 32939 2 7 323990 34595 36167 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_91 : entry 377 381 41 6220 86134 6 6 39 32939 26284 2 7 290442 34595 36167 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_92 : entry 377 381 41 6220 86134 6 6 39 26284 17187 2 7 230654 34595 36167 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_93 : entry 377 381 41 6220 86134 6 6 39 17187 5048 2 7 65403 34595 36167 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_94 : ChainAt 377 381 41 6220 86134 6 6 39 5048 34595 36167 :=
  ChainAt.close (by decide +kernel : min 36167 (Maple.exteriorCost 5048) < 34595)

private theorem chainMini6v39h41n377m381_89 : ChainAt 377 381 41 6220 86134 6 6 39 40569 34595 36167 :=
  ChainAt.cons partMini6v39h41n377m381_89 (ChainAt.cons partMini6v39h41n377m381_90 (ChainAt.cons partMini6v39h41n377m381_91 (ChainAt.cons partMini6v39h41n377m381_92 (ChainAt.cons partMini6v39h41n377m381_93 (chainMini6v39h41n377m381_94)))))

private theorem partMini6v39h41n377m381_95 : entry 377 381 41 6220 86134 6 6 39 42809 40848 2 5 356061 36167 37740 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_96 : entry 377 381 41 6220 86134 6 6 39 40848 38053 2 5 343419 36167 37740 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_97 : entry 377 381 41 6220 86134 6 6 39 38053 33943 2 7 324433 36167 37740 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_98 : entry 377 381 41 6220 86134 6 6 39 33943 27783 2 7 293954 36167 37740 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_99 : entry 377 381 41 6220 86134 6 6 39 27783 19257 2 7 239766 36167 37740 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_100 : entry 377 381 41 6220 86134 6 6 39 19257 8363 2 7 116974 36167 37740 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_101 : ChainAt 377 381 41 6220 86134 6 6 39 8363 36167 37740 :=
  ChainAt.close (by decide +kernel : min 37740 (Maple.exteriorCost 8363) < 36167)

private theorem chainMini6v39h41n377m381_96 : ChainAt 377 381 41 6220 86134 6 6 39 40848 36167 37740 :=
  ChainAt.cons partMini6v39h41n377m381_96 (ChainAt.cons partMini6v39h41n377m381_97 (ChainAt.cons partMini6v39h41n377m381_98 (ChainAt.cons partMini6v39h41n377m381_99 (ChainAt.cons partMini6v39h41n377m381_100 (chainMini6v39h41n377m381_101)))))

private theorem chainMini6v39h41n377m381_87 : ChainAt 377 381 41 6220 86134 6 6 39 42809 34595 37740 :=
  ChainAt.split (mid:=36167) (ChainAt.cons partMini6v39h41n377m381_88 (chainMini6v39h41n377m381_89)) (ChainAt.cons partMini6v39h41n377m381_95 (chainMini6v39h41n377m381_96))

private theorem chainMini6v39h41n377m381_71 : ChainAt 377 381 41 6220 86134 6 6 39 42809 31450 37740 :=
  ChainAt.split (mid:=34595) (chainMini6v39h41n377m381_72) (chainMini6v39h41n377m381_87)

private theorem chainMini6v39h41n377m381_53 : ChainAt 377 381 41 6220 86134 6 6 39 44707 25160 37740 :=
  ChainAt.split (mid:=31450) (ChainAt.cons partMini6v39h41n377m381_54 (chainMini6v39h41n377m381_55)) (ChainAt.cons partMini6v39h41n377m381_70 (chainMini6v39h41n377m381_71))

private theorem partMini6v39h41n377m381_104 : entry 377 381 41 6220 86134 6 6 39 44707 42811 1 5 364760 37740 40885 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_106 : entry 377 381 41 6220 86134 6 6 39 42811 40948 2 5 352825 37740 39312 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_107 : entry 377 381 41 6220 86134 6 6 39 40948 37880 2 5 340635 37740 39312 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_108 : entry 377 381 41 6220 86134 6 6 39 37880 33428 2 5 319399 37740 39312 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_109 : entry 377 381 41 6220 86134 6 6 39 33428 26991 2 7 285321 37740 39312 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_110 : entry 377 381 41 6220 86134 6 6 39 26991 18213 2 7 225217 37740 39312 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_111 : ChainAt 377 381 41 6220 86134 6 6 39 18213 37740 39312 :=
  ChainAt.close (by decide +kernel : min 39312 (Maple.exteriorCost 18213) < 37740)

private theorem chainMini6v39h41n377m381_107 : ChainAt 377 381 41 6220 86134 6 6 39 40948 37740 39312 :=
  ChainAt.cons partMini6v39h41n377m381_107 (ChainAt.cons partMini6v39h41n377m381_108 (ChainAt.cons partMini6v39h41n377m381_109 (ChainAt.cons partMini6v39h41n377m381_110 (chainMini6v39h41n377m381_111))))

private theorem partMini6v39h41n377m381_112 : entry 377 381 41 6220 86134 6 6 39 42811 40735 2 5 349510 39312 40885 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_113 : entry 377 381 41 6220 86134 6 6 39 40735 37808 2 5 335668 39312 40885 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_114 : entry 377 381 41 6220 86134 6 6 39 37808 33529 2 5 314958 39312 40885 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_115 : entry 377 381 41 6220 86134 6 6 39 33529 27297 2 7 281472 39312 40885 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_116 : entry 377 381 41 6220 86134 6 6 39 27297 18732 2 7 221838 39312 40885 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_117 : ChainAt 377 381 41 6220 86134 6 6 39 18732 39312 40885 :=
  ChainAt.close (by decide +kernel : min 40885 (Maple.exteriorCost 18732) < 39312)

private theorem chainMini6v39h41n377m381_113 : ChainAt 377 381 41 6220 86134 6 6 39 40735 39312 40885 :=
  ChainAt.cons partMini6v39h41n377m381_113 (ChainAt.cons partMini6v39h41n377m381_114 (ChainAt.cons partMini6v39h41n377m381_115 (ChainAt.cons partMini6v39h41n377m381_116 (chainMini6v39h41n377m381_117))))

private theorem chainMini6v39h41n377m381_105 : ChainAt 377 381 41 6220 86134 6 6 39 42811 37740 40885 :=
  ChainAt.split (mid:=39312) (ChainAt.cons partMini6v39h41n377m381_106 (chainMini6v39h41n377m381_107)) (ChainAt.cons partMini6v39h41n377m381_112 (chainMini6v39h41n377m381_113))

private theorem partMini6v39h41n377m381_118 : entry 377 381 41 6220 86134 6 6 39 44707 42900 1 5 358432 40885 44030 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_120 : entry 377 381 41 6220 86134 6 6 39 42900 41056 2 5 346712 40885 42457 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_121 : entry 377 381 41 6220 86134 6 6 39 41056 38416 2 5 334264 40885 42457 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_122 : entry 377 381 41 6220 86134 6 6 39 38416 34455 2 5 315449 40885 42457 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_123 : entry 377 381 41 6220 86134 6 6 39 34455 28580 2 7 284473 40885 42457 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_124 : entry 377 381 41 6220 86134 6 6 39 28580 20478 2 7 229210 40885 42457 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_125 : entry 377 381 41 6220 86134 6 6 39 20478 9436 2 7 86806 40885 42457 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_126 : ChainAt 377 381 41 6220 86134 6 6 39 9436 40885 42457 :=
  ChainAt.close (by decide +kernel : min 42457 (Maple.exteriorCost 9436) < 40885)

private theorem chainMini6v39h41n377m381_121 : ChainAt 377 381 41 6220 86134 6 6 39 41056 40885 42457 :=
  ChainAt.cons partMini6v39h41n377m381_121 (ChainAt.cons partMini6v39h41n377m381_122 (ChainAt.cons partMini6v39h41n377m381_123 (ChainAt.cons partMini6v39h41n377m381_124 (ChainAt.cons partMini6v39h41n377m381_125 (chainMini6v39h41n377m381_126)))))

private theorem partMini6v39h41n377m381_127 : entry 377 381 41 6220 86134 6 6 39 42900 41172 2 5 343262 42457 44030 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_128 : entry 377 381 41 6220 86134 6 6 39 41172 38280 2 5 331408 42457 44030 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_129 : entry 377 381 41 6220 86134 6 6 39 38280 34365 2 5 310383 42457 44030 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_130 : entry 377 381 41 6220 86134 6 6 39 34365 28538 2 7 278919 42457 44030 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_131 : entry 377 381 41 6220 86134 6 6 39 28538 20403 2 7 221975 42457 44030 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_132 : ChainAt 377 381 41 6220 86134 6 6 39 20403 42457 44030 :=
  ChainAt.close (by decide +kernel : min 44030 (Maple.exteriorCost 20403) < 42457)

private theorem chainMini6v39h41n377m381_128 : ChainAt 377 381 41 6220 86134 6 6 39 41172 42457 44030 :=
  ChainAt.cons partMini6v39h41n377m381_128 (ChainAt.cons partMini6v39h41n377m381_129 (ChainAt.cons partMini6v39h41n377m381_130 (ChainAt.cons partMini6v39h41n377m381_131 (chainMini6v39h41n377m381_132))))

private theorem chainMini6v39h41n377m381_119 : ChainAt 377 381 41 6220 86134 6 6 39 42900 40885 44030 :=
  ChainAt.split (mid:=42457) (ChainAt.cons partMini6v39h41n377m381_120 (chainMini6v39h41n377m381_121)) (ChainAt.cons partMini6v39h41n377m381_127 (chainMini6v39h41n377m381_128))

private theorem chainMini6v39h41n377m381_103 : ChainAt 377 381 41 6220 86134 6 6 39 44707 37740 44030 :=
  ChainAt.split (mid:=40885) (ChainAt.cons partMini6v39h41n377m381_104 (chainMini6v39h41n377m381_105)) (ChainAt.cons partMini6v39h41n377m381_118 (chainMini6v39h41n377m381_119))

private theorem partMini6v39h41n377m381_135 : entry 377 381 41 6220 86134 6 6 39 44707 42960 1 5 351842 44030 45602 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_136 : entry 377 381 41 6220 86134 6 6 39 42960 41025 2 5 340142 44030 45602 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_137 : entry 377 381 41 6220 86134 6 6 39 41025 38270 2 5 326611 44030 45602 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_138 : entry 377 381 41 6220 86134 6 6 39 38270 34178 2 5 306128 44030 45602 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_139 : entry 377 381 41 6220 86134 6 6 39 34178 28234 2 7 272288 44030 45602 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_140 : entry 377 381 41 6220 86134 6 6 39 28234 20052 2 7 211116 44030 45602 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_141 : ChainAt 377 381 41 6220 86134 6 6 39 20052 44030 45602 :=
  ChainAt.close (by decide +kernel : min 45602 (Maple.exteriorCost 20052) < 44030)

private theorem chainMini6v39h41n377m381_137 : ChainAt 377 381 41 6220 86134 6 6 39 41025 44030 45602 :=
  ChainAt.cons partMini6v39h41n377m381_137 (ChainAt.cons partMini6v39h41n377m381_138 (ChainAt.cons partMini6v39h41n377m381_139 (ChainAt.cons partMini6v39h41n377m381_140 (chainMini6v39h41n377m381_141))))

private theorem partMini6v39h41n377m381_142 : entry 377 381 41 6220 86134 6 6 39 44707 42971 1 5 348442 45602 47175 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_143 : entry 377 381 41 6220 86134 6 6 39 42971 41153 2 5 336616 45602 47175 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_144 : entry 377 381 41 6220 86134 6 6 39 41153 38520 2 5 323686 45602 47175 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_145 : entry 377 381 41 6220 86134 6 6 39 38520 34567 2 5 303800 45602 47175 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_146 : entry 377 381 41 6220 86134 6 6 39 34567 28764 2 7 270620 45602 47175 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_147 : entry 377 381 41 6220 86134 6 6 39 28764 20699 2 7 209969 45602 47175 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_148 : ChainAt 377 381 41 6220 86134 6 6 39 20699 45602 47175 :=
  ChainAt.close (by decide +kernel : min 47175 (Maple.exteriorCost 20699) < 45602)

private theorem chainMini6v39h41n377m381_144 : ChainAt 377 381 41 6220 86134 6 6 39 41153 45602 47175 :=
  ChainAt.cons partMini6v39h41n377m381_144 (ChainAt.cons partMini6v39h41n377m381_145 (ChainAt.cons partMini6v39h41n377m381_146 (ChainAt.cons partMini6v39h41n377m381_147 (chainMini6v39h41n377m381_148))))

private theorem chainMini6v39h41n377m381_134 : ChainAt 377 381 41 6220 86134 6 6 39 44707 44030 47175 :=
  ChainAt.split (mid:=45602) (ChainAt.cons partMini6v39h41n377m381_135 (ChainAt.cons partMini6v39h41n377m381_136 (chainMini6v39h41n377m381_137))) (ChainAt.cons partMini6v39h41n377m381_142 (ChainAt.cons partMini6v39h41n377m381_143 (chainMini6v39h41n377m381_144)))

private theorem partMini6v39h41n377m381_150 : entry 377 381 41 6220 86134 6 6 39 44707 43063 1 5 344964 47175 48747 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_151 : entry 377 381 41 6220 86134 6 6 39 43063 41495 2 5 333577 47175 48747 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_152 : entry 377 381 41 6220 86134 6 6 39 41495 39184 2 5 322273 47175 48747 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_153 : entry 377 381 41 6220 86134 6 6 39 39184 35614 2 5 304697 47175 48747 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_154 : entry 377 381 41 6220 86134 6 6 39 35614 30350 2 7 274856 47175 48747 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_155 : entry 377 381 41 6220 86134 6 6 39 30350 22967 2 7 221610 47175 48747 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_156 : ChainAt 377 381 41 6220 86134 6 6 39 22967 47175 48747 :=
  ChainAt.close (by decide +kernel : min 48747 (Maple.exteriorCost 22967) < 47175)

private theorem chainMini6v39h41n377m381_152 : ChainAt 377 381 41 6220 86134 6 6 39 41495 47175 48747 :=
  ChainAt.cons partMini6v39h41n377m381_152 (ChainAt.cons partMini6v39h41n377m381_153 (ChainAt.cons partMini6v39h41n377m381_154 (ChainAt.cons partMini6v39h41n377m381_155 (chainMini6v39h41n377m381_156))))

private theorem partMini6v39h41n377m381_157 : entry 377 381 41 6220 86134 6 6 39 44707 43163 1 5 341409 48747 50320 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_158 : entry 377 381 41 6220 86134 6 6 39 43163 41380 2 5 330531 48747 50320 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_159 : entry 377 381 41 6220 86134 6 6 39 41380 38784 2 5 317416 48747 50320 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_160 : entry 377 381 41 6220 86134 6 6 39 38784 34923 2 5 297068 48747 50320 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_161 : entry 377 381 41 6220 86134 6 6 39 34923 29288 2 7 263208 48747 50320 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_162 : entry 377 381 41 6220 86134 6 6 39 29288 21387 2 7 200521 48747 50320 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_163 : ChainAt 377 381 41 6220 86134 6 6 39 21387 48747 50320 :=
  ChainAt.close (by decide +kernel : min 50320 (Maple.exteriorCost 21387) < 48747)

private theorem chainMini6v39h41n377m381_159 : ChainAt 377 381 41 6220 86134 6 6 39 41380 48747 50320 :=
  ChainAt.cons partMini6v39h41n377m381_159 (ChainAt.cons partMini6v39h41n377m381_160 (ChainAt.cons partMini6v39h41n377m381_161 (ChainAt.cons partMini6v39h41n377m381_162 (chainMini6v39h41n377m381_163))))

private theorem chainMini6v39h41n377m381_149 : ChainAt 377 381 41 6220 86134 6 6 39 44707 47175 50320 :=
  ChainAt.split (mid:=48747) (ChainAt.cons partMini6v39h41n377m381_150 (ChainAt.cons partMini6v39h41n377m381_151 (chainMini6v39h41n377m381_152))) (ChainAt.cons partMini6v39h41n377m381_157 (ChainAt.cons partMini6v39h41n377m381_158 (chainMini6v39h41n377m381_159)))

private theorem chainMini6v39h41n377m381_133 : ChainAt 377 381 41 6220 86134 6 6 39 44707 44030 50320 :=
  ChainAt.split (mid:=47175) (chainMini6v39h41n377m381_134) (chainMini6v39h41n377m381_149)

private theorem chainMini6v39h41n377m381_102 : ChainAt 377 381 41 6220 86134 6 6 39 44707 37740 50320 :=
  ChainAt.split (mid:=44030) (chainMini6v39h41n377m381_103) (chainMini6v39h41n377m381_133)

private theorem chainMini6v39h41n377m381_52 : ChainAt 377 381 41 6220 86134 6 6 39 44707 25160 50320 :=
  ChainAt.split (mid:=37740) (chainMini6v39h41n377m381_53) (chainMini6v39h41n377m381_102)

private theorem chainMini6v39h41n377m381_6 : ChainAt 377 381 41 6220 86134 6 6 39 44707 0 50320 :=
  ChainAt.split (mid:=25160) (ChainAt.cons partMini6v39h41n377m381_7 (chainMini6v39h41n377m381_8)) (chainMini6v39h41n377m381_52)

private theorem partMini6v39h41n377m381_164 : entry 377 381 41 6220 86134 6 6 39 47788 45295 1 5 358686 50320 1000000 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_169 : entry 377 381 41 6220 86134 6 6 39 45295 43367 1 5 341877 50320 53119 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_170 : entry 377 381 41 6220 86134 6 6 39 43367 42237 2 5 328172 50320 53119 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_171 : entry 377 381 41 6220 86134 6 6 39 42237 40497 2 5 319813 50320 53119 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_172 : entry 377 381 41 6220 86134 6 6 39 40497 37921 2 5 306400 50320 53119 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_173 : entry 377 381 41 6220 86134 6 6 39 37921 34113 2 5 285120 50320 53119 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_174 : entry 377 381 41 6220 86134 6 6 39 34113 28599 2 7 249471 50320 53119 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_175 : entry 377 381 41 6220 86134 6 6 39 28599 20642 2 7 181279 50320 53119 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_176 : ChainAt 377 381 41 6220 86134 6 6 39 20642 50320 53119 :=
  ChainAt.close (by decide +kernel : min 53119 (Maple.exteriorCost 20642) < 50320)

private theorem chainMini6v39h41n377m381_172 : ChainAt 377 381 41 6220 86134 6 6 39 40497 50320 53119 :=
  ChainAt.cons partMini6v39h41n377m381_172 (ChainAt.cons partMini6v39h41n377m381_173 (ChainAt.cons partMini6v39h41n377m381_174 (ChainAt.cons partMini6v39h41n377m381_175 (chainMini6v39h41n377m381_176))))

private theorem partMini6v39h41n377m381_177 : entry 377 381 41 6220 86134 6 6 39 45295 43456 1 5 335315 53119 55919 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_178 : entry 377 381 41 6220 86134 6 6 39 43456 42576 2 5 321798 53119 55919 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_179 : entry 377 381 41 6220 86134 6 6 39 42576 41145 2 5 315080 53119 55919 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_180 : entry 377 381 41 6220 86134 6 6 39 41145 38945 2 5 303766 53119 55919 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_181 : entry 377 381 41 6220 86134 6 6 39 38945 35484 2 5 285285 53119 55919 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_182 : entry 377 381 41 6220 86134 6 6 39 35484 30361 2 7 252718 53119 55919 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_183 : entry 377 381 41 6220 86134 6 6 39 30361 22964 2 7 190721 53119 55919 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_184 : ChainAt 377 381 41 6220 86134 6 6 39 22964 53119 55919 :=
  ChainAt.close (by decide +kernel : min 55919 (Maple.exteriorCost 22964) < 53119)

private theorem chainMini6v39h41n377m381_180 : ChainAt 377 381 41 6220 86134 6 6 39 41145 53119 55919 :=
  ChainAt.cons partMini6v39h41n377m381_180 (ChainAt.cons partMini6v39h41n377m381_181 (ChainAt.cons partMini6v39h41n377m381_182 (ChainAt.cons partMini6v39h41n377m381_183 (chainMini6v39h41n377m381_184))))

private theorem chainMini6v39h41n377m381_168 : ChainAt 377 381 41 6220 86134 6 6 39 45295 50320 55919 :=
  ChainAt.split (mid:=53119) (ChainAt.cons partMini6v39h41n377m381_169 (ChainAt.cons partMini6v39h41n377m381_170 (ChainAt.cons partMini6v39h41n377m381_171 (chainMini6v39h41n377m381_172)))) (ChainAt.cons partMini6v39h41n377m381_177 (ChainAt.cons partMini6v39h41n377m381_178 (ChainAt.cons partMini6v39h41n377m381_179 (chainMini6v39h41n377m381_180))))

private theorem partMini6v39h41n377m381_186 : entry 377 381 41 6220 86134 6 6 39 45295 43543 1 5 328454 55919 58718 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_187 : entry 377 381 41 6220 86134 6 6 39 43543 42524 2 5 315107 55919 58718 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_188 : entry 377 381 41 6220 86134 6 6 39 42524 40887 2 5 307013 55919 58718 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_189 : entry 377 381 41 6220 86134 6 6 39 40887 38363 2 5 293426 55919 58718 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_190 : entry 377 381 41 6220 86134 6 6 39 38363 34546 2 5 270774 55919 58718 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_191 : entry 377 381 41 6220 86134 6 6 39 34546 28808 2 7 230930 55919 58718 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_192 : entry 377 381 41 6220 86134 6 6 39 28808 20666 2 7 140006 55919 58718 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_193 : ChainAt 377 381 41 6220 86134 6 6 39 20666 55919 58718 :=
  ChainAt.close (by decide +kernel : min 58718 (Maple.exteriorCost 20666) < 55919)

private theorem chainMini6v39h41n377m381_189 : ChainAt 377 381 41 6220 86134 6 6 39 40887 55919 58718 :=
  ChainAt.cons partMini6v39h41n377m381_189 (ChainAt.cons partMini6v39h41n377m381_190 (ChainAt.cons partMini6v39h41n377m381_191 (ChainAt.cons partMini6v39h41n377m381_192 (chainMini6v39h41n377m381_193))))

private theorem partMini6v39h41n377m381_194 : entry 377 381 41 6220 86134 6 6 39 45295 43514 1 5 321266 58718 61518 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_195 : entry 377 381 41 6220 86134 6 6 39 43514 42197 2 5 307140 58718 61518 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_196 : entry 377 381 41 6220 86134 6 6 39 42197 40147 2 5 296146 58718 61518 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_197 : entry 377 381 41 6220 86134 6 6 39 40147 36871 2 5 277922 58718 61518 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_198 : entry 377 381 41 6220 86134 6 6 39 36871 31937 2 7 245071 58718 61518 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_199 : entry 377 381 41 6220 86134 6 6 39 31937 24860 2 7 179355 58718 61518 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_200 : ChainAt 377 381 41 6220 86134 6 6 39 24860 58718 61518 :=
  ChainAt.close (by decide +kernel : min 61518 (Maple.exteriorCost 24860) < 58718)

private theorem chainMini6v39h41n377m381_197 : ChainAt 377 381 41 6220 86134 6 6 39 40147 58718 61518 :=
  ChainAt.cons partMini6v39h41n377m381_197 (ChainAt.cons partMini6v39h41n377m381_198 (ChainAt.cons partMini6v39h41n377m381_199 (chainMini6v39h41n377m381_200)))

private theorem chainMini6v39h41n377m381_185 : ChainAt 377 381 41 6220 86134 6 6 39 45295 55919 61518 :=
  ChainAt.split (mid:=58718) (ChainAt.cons partMini6v39h41n377m381_186 (ChainAt.cons partMini6v39h41n377m381_187 (ChainAt.cons partMini6v39h41n377m381_188 (chainMini6v39h41n377m381_189)))) (ChainAt.cons partMini6v39h41n377m381_194 (ChainAt.cons partMini6v39h41n377m381_195 (ChainAt.cons partMini6v39h41n377m381_196 (chainMini6v39h41n377m381_197))))

private theorem chainMini6v39h41n377m381_167 : ChainAt 377 381 41 6220 86134 6 6 39 45295 50320 61518 :=
  ChainAt.split (mid:=55919) (chainMini6v39h41n377m381_168) (chainMini6v39h41n377m381_185)

private theorem partMini6v39h41n377m381_203 : entry 377 381 41 6220 86134 6 6 39 45295 43440 1 5 313707 61518 64317 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_204 : entry 377 381 41 6220 86134 6 6 39 43440 41883 2 5 298323 61518 64317 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_205 : entry 377 381 41 6220 86134 6 6 39 41883 39536 2 5 284581 61518 64317 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_206 : entry 377 381 41 6220 86134 6 6 39 39536 35931 2 6 262064 61518 64317 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_207 : entry 377 381 41 6220 86134 6 6 39 35931 30462 2 7 221289 61518 64317 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_208 : entry 377 381 41 6220 86134 6 6 39 30462 22065 2 7 115808 61518 64317 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_209 : ChainAt 377 381 41 6220 86134 6 6 39 22065 61518 64317 :=
  ChainAt.close (by decide +kernel : min 64317 (Maple.exteriorCost 22065) < 61518)

private theorem chainMini6v39h41n377m381_206 : ChainAt 377 381 41 6220 86134 6 6 39 39536 61518 64317 :=
  ChainAt.cons partMini6v39h41n377m381_206 (ChainAt.cons partMini6v39h41n377m381_207 (ChainAt.cons partMini6v39h41n377m381_208 (chainMini6v39h41n377m381_209)))

private theorem partMini6v39h41n377m381_210 : entry 377 381 41 6220 86134 6 6 39 45295 43345 1 5 305733 64317 67117 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_211 : entry 377 381 41 6220 86134 6 6 39 43345 41421 2 5 288746 64317 67117 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_212 : entry 377 381 41 6220 86134 6 6 39 41421 38557 2 6 270597 64317 67117 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_213 : entry 377 381 41 6220 86134 6 6 39 38557 34157 2 7 240077 64317 67117 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_214 : entry 377 381 41 6220 86134 6 6 39 34157 27646 2 7 177791 64317 67117 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_215 : ChainAt 377 381 41 6220 86134 6 6 39 27646 64317 67117 :=
  ChainAt.close (by decide +kernel : min 67117 (Maple.exteriorCost 27646) < 64317)

private theorem chainMini6v39h41n377m381_213 : ChainAt 377 381 41 6220 86134 6 6 39 38557 64317 67117 :=
  ChainAt.cons partMini6v39h41n377m381_213 (ChainAt.cons partMini6v39h41n377m381_214 (chainMini6v39h41n377m381_215))

private theorem chainMini6v39h41n377m381_202 : ChainAt 377 381 41 6220 86134 6 6 39 45295 61518 67117 :=
  ChainAt.split (mid:=64317) (ChainAt.cons partMini6v39h41n377m381_203 (ChainAt.cons partMini6v39h41n377m381_204 (ChainAt.cons partMini6v39h41n377m381_205 (chainMini6v39h41n377m381_206)))) (ChainAt.cons partMini6v39h41n377m381_210 (ChainAt.cons partMini6v39h41n377m381_211 (ChainAt.cons partMini6v39h41n377m381_212 (chainMini6v39h41n377m381_213))))

private theorem partMini6v39h41n377m381_216 : entry 377 381 41 6220 86134 6 6 39 45295 43319 1 5 297279 67117 72717 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_218 : entry 377 381 41 6220 86134 6 6 39 43319 41448 2 5 279130 67117 69917 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_219 : entry 377 381 41 6220 86134 6 6 39 41448 38387 2 6 260353 67117 69917 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_220 : entry 377 381 41 6220 86134 6 6 39 38387 33617 2 7 224785 67117 69917 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_221 : entry 377 381 41 6220 86134 6 6 39 33617 26556 2 7 139290 67117 69917 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_222 : ChainAt 377 381 41 6220 86134 6 6 39 26556 67117 69917 :=
  ChainAt.close (by decide +kernel : min 69917 (Maple.exteriorCost 26556) < 67117)

private theorem chainMini6v39h41n377m381_220 : ChainAt 377 381 41 6220 86134 6 6 39 38387 67117 69917 :=
  ChainAt.cons partMini6v39h41n377m381_220 (ChainAt.cons partMini6v39h41n377m381_221 (chainMini6v39h41n377m381_222))

private theorem partMini6v39h41n377m381_223 : entry 377 381 41 6220 86134 6 6 39 43319 41128 2 7 269033 69917 72717 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_224 : entry 377 381 41 6220 86134 6 6 39 41128 37464 2 7 245200 69917 72717 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_225 : entry 377 381 41 6220 86134 6 6 39 37464 32045 2 7 195360 69917 72717 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_226 : ChainAt 377 381 41 6220 86134 6 6 39 32045 69917 72717 :=
  ChainAt.close (by decide +kernel : min 72717 (Maple.exteriorCost 32045) < 69917)

private theorem chainMini6v39h41n377m381_225 : ChainAt 377 381 41 6220 86134 6 6 39 37464 69917 72717 :=
  ChainAt.cons partMini6v39h41n377m381_225 (chainMini6v39h41n377m381_226)

private theorem chainMini6v39h41n377m381_217 : ChainAt 377 381 41 6220 86134 6 6 39 43319 67117 72717 :=
  ChainAt.split (mid:=69917) (ChainAt.cons partMini6v39h41n377m381_218 (ChainAt.cons partMini6v39h41n377m381_219 (chainMini6v39h41n377m381_220))) (ChainAt.cons partMini6v39h41n377m381_223 (ChainAt.cons partMini6v39h41n377m381_224 (chainMini6v39h41n377m381_225)))

private theorem chainMini6v39h41n377m381_201 : ChainAt 377 381 41 6220 86134 6 6 39 45295 61518 72717 :=
  ChainAt.split (mid:=67117) (chainMini6v39h41n377m381_202) (ChainAt.cons partMini6v39h41n377m381_216 (chainMini6v39h41n377m381_217))

private theorem chainMini6v39h41n377m381_166 : ChainAt 377 381 41 6220 86134 6 6 39 45295 50320 72717 :=
  ChainAt.split (mid:=61518) (chainMini6v39h41n377m381_167) (chainMini6v39h41n377m381_201)

private theorem partMini6v39h41n377m381_227 : entry 377 381 41 6220 86134 6 6 39 45295 43493 1 5 278619 72717 1000000 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_230 : entry 377 381 41 6220 86134 6 6 39 43493 41571 2 7 259969 72717 77322 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_231 : entry 377 381 41 6220 86134 6 6 39 41571 38446 2 7 237723 72717 77322 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_232 : entry 377 381 41 6220 86134 6 6 39 38446 33742 2 7 192832 72717 77322 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_233 : ChainAt 377 381 41 6220 86134 6 6 39 33742 72717 77322 :=
  ChainAt.close (by decide +kernel : min 77322 (Maple.exteriorCost 33742) < 72717)

private theorem partMini6v39h41n377m381_234 : entry 377 381 41 6220 86134 6 6 39 43493 41071 2 7 239737 77322 81928 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_235 : entry 377 381 41 6220 86134 6 6 39 41071 37282 2 7 205631 77322 81928 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_236 : entry 377 381 41 6220 86134 6 6 39 37282 29880 2 7 102167 77322 81928 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_237 : ChainAt 377 381 41 6220 86134 6 6 39 29880 77322 81928 :=
  ChainAt.close (by decide +kernel : min 81928 (Maple.exteriorCost 29880) < 77322)

private theorem chainMini6v39h41n377m381_229 : ChainAt 377 381 41 6220 86134 6 6 39 43493 72717 81928 :=
  ChainAt.split (mid:=77322) (ChainAt.cons partMini6v39h41n377m381_230 (ChainAt.cons partMini6v39h41n377m381_231 (ChainAt.cons partMini6v39h41n377m381_232 (chainMini6v39h41n377m381_233)))) (ChainAt.cons partMini6v39h41n377m381_234 (ChainAt.cons partMini6v39h41n377m381_235 (ChainAt.cons partMini6v39h41n377m381_236 (chainMini6v39h41n377m381_237))))

private theorem partMini6v39h41n377m381_239 : entry 377 381 41 6220 86134 6 6 39 43493 40562 2 7 214986 81928 86534 = true := by
  decide +kernel

private theorem partMini6v39h41n377m381_240 : entry 377 381 41 6220 86134 6 6 39 40562 35450 2 7 156706 81928 86534 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_241 : ChainAt 377 381 41 6220 86134 6 6 39 35450 81928 86534 :=
  ChainAt.close (by decide +kernel : min 86534 (Maple.exteriorCost 35450) < 81928)

private theorem partMini6v39h41n377m381_242 : entry 377 381 41 6220 86134 6 6 39 43493 39273 2 7 181477 86534 1000000 = true := by
  decide +kernel

private theorem chainMini6v39h41n377m381_243 : ChainAt 377 381 41 6220 86134 6 6 39 39273 86534 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 39273) < 86534)

private theorem chainMini6v39h41n377m381_238 : ChainAt 377 381 41 6220 86134 6 6 39 43493 81928 1000000 :=
  ChainAt.split (mid:=86534) (ChainAt.cons partMini6v39h41n377m381_239 (ChainAt.cons partMini6v39h41n377m381_240 (chainMini6v39h41n377m381_241))) (ChainAt.cons partMini6v39h41n377m381_242 (chainMini6v39h41n377m381_243))

private theorem chainMini6v39h41n377m381_228 : ChainAt 377 381 41 6220 86134 6 6 39 43493 72717 1000000 :=
  ChainAt.split (mid:=81928) (chainMini6v39h41n377m381_229) (chainMini6v39h41n377m381_238)

private theorem chainMini6v39h41n377m381_165 : ChainAt 377 381 41 6220 86134 6 6 39 45295 50320 1000000 :=
  ChainAt.split (mid:=72717) (chainMini6v39h41n377m381_166) (ChainAt.cons partMini6v39h41n377m381_227 (chainMini6v39h41n377m381_228))

private theorem chainMini6v39h41n377m381_4 : ChainAt 377 381 41 6220 86134 6 6 39 47788 0 1000000 :=
  ChainAt.split (mid:=50320) (ChainAt.cons partMini6v39h41n377m381_5 (chainMini6v39h41n377m381_6)) (ChainAt.cons partMini6v39h41n377m381_164 (chainMini6v39h41n377m381_165))

theorem coverMini6v39h41n377m381 : Covers 377 381 41 6220 86134 6 6 39 :=
  ChainAt.cons partMini6v39h41n377m381_0 (ChainAt.cons partMini6v39h41n377m381_1 (ChainAt.cons partMini6v39h41n377m381_2 (ChainAt.cons partMini6v39h41n377m381_3 (chainMini6v39h41n377m381_4))))

private theorem gainMini6v39h41n377m381 : WorstPoint.Gram.checkGain false 6 5405 377 5 = true := by
  decide +kernel

private theorem tollMini6v39h41n377m381 : PairRay.CrestPrime.toll 377 381 6 381 ≤ 6220*377 := by
  decide +kernel

theorem rangeMini6v39h41n377m381 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 377 ≤ n) (hM : n ≤ 381)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 39 ≤ B.card) (hB : B.card ≤ 41) :
    F.card ≤ szabo n :=
  finish (N:=377) (M:=381) (k:=6) (H:=6) (p:=6220) (L:=86134) (m:=41) (v:=39) (P:=5405)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini6v39h41n377m381 (by decide) gainMini6v39h41n377m381
    (by decide) (by decide) coverMini6v39h41n377m381

end Conjectures.Erdos272.ShortBound.Skerry
