module

public import Conjectures.Erdos272.BayMiniTree

/-! A short witness of size 8 and an avoider of size at least 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Bay
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini8_0 : entry 8 8 21 254000 161354 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini8_1 : entry 8 8 21 161354 109112 1 2 805878 0 1000000 = true := by
  decide +kernel

private theorem partMini8_2 : entry 8 8 21 109112 85116 1 3 663143 0 1000000 = true := by
  decide +kernel

private theorem partMini8_3 : entry 8 8 21 85116 74664 1 3 585993 0 1000000 = true := by
  decide +kernel

private theorem partMini8_4 : entry 8 8 21 74664 70405 1 3 548995 0 1000000 = true := by
  decide +kernel

private theorem partMini8_5 : entry 8 8 21 70405 68474 1 4 533179 0 1000000 = true := by
  decide +kernel

private theorem partMini8_7 : entry 8 8 21 68474 63481 1 4 525851 0 73942 = true := by
  decide +kernel

private theorem partMini8_8 : entry 8 8 21 63481 61552 1 4 506409 0 73942 = true := by
  decide +kernel

private theorem partMini8_10 : entry 8 8 21 61552 54074 2 4 498694 0 36971 = true := by
  decide +kernel

private theorem partMini8_11 : entry 8 8 21 54074 46727 2 4 467577 0 36971 = true := by
  decide +kernel

private theorem partMini8_12 : entry 8 8 21 46727 40243 2 4 434829 0 36971 = true := by
  decide +kernel

private theorem partMini8_13 : entry 8 8 21 40243 34960 2 4 403714 0 36971 = true := by
  decide +kernel

private theorem partMini8_14 : entry 8 8 21 34960 30811 2 4 376452 0 36971 = true := by
  decide +kernel

private theorem partMini8_15 : entry 8 8 21 30811 27648 2 4 353562 0 36971 = true := by
  decide +kernel

private theorem partMini8_16 : entry 8 8 21 27648 25048 2 5 335054 0 36971 = true := by
  decide +kernel

private theorem partMini8_17 : entry 8 8 21 25048 22952 2 5 319032 0 36971 = true := by
  decide +kernel

private theorem partMini8_19 : entry 8 8 21 22952 17408 2 5 305499 0 18485 = true := by
  decide +kernel

private theorem partMini8_20 : entry 8 8 21 17408 13082 2 5 266379 0 18485 = true := by
  decide +kernel

private theorem partMini8_21 : entry 8 8 21 13082 9672 2 5 231254 0 18485 = true := by
  decide +kernel

private theorem partMini8_22 : entry 8 8 21 9672 7047 2 5 199193 0 18485 = true := by
  decide +kernel

private theorem partMini8_23 : entry 8 8 21 7047 3862 2 5 170393 0 18485 = true := by
  decide +kernel

private theorem partMini8_24 : entry 8 8 21 3862 0 3 5 126790 0 18485 = true := by
  decide +kernel

private theorem partMini8_25 : entry 8 8 21 22952 19351 2 5 255889 18485 36971 = true := by
  decide +kernel

private theorem partMini8_26 : entry 8 8 21 19351 16516 2 5 222915 18485 36971 = true := by
  decide +kernel

private theorem partMini8_27 : entry 8 8 21 16516 13381 2 5 192554 18485 36971 = true := by
  decide +kernel

private theorem partMini8_28 : entry 8 8 21 13381 9089 2 5 150969 18485 36971 = true := by
  decide +kernel

private theorem chainMini8_29 : ChainAt 8 8 21 9089 18485 36971 :=
  ChainAt.close (by decide +kernel : min 36971 (Maple.exteriorCost 9089) < 18485)

private theorem chainMini8_18 : ChainAt 8 8 21 22952 0 36971 :=
  ChainAt.split (mid:=18485) (ChainAt.cons partMini8_19 (ChainAt.cons partMini8_20 (ChainAt.cons partMini8_21 (ChainAt.cons partMini8_22 (ChainAt.cons partMini8_23 (ChainAt.endAt partMini8_24)))))) (ChainAt.cons partMini8_25 (ChainAt.cons partMini8_26 (ChainAt.cons partMini8_27 (ChainAt.cons partMini8_28 (chainMini8_29)))))

private theorem chainMini8_13 : ChainAt 8 8 21 40243 0 36971 :=
  ChainAt.cons partMini8_13 (ChainAt.cons partMini8_14 (ChainAt.cons partMini8_15 (ChainAt.cons partMini8_16 (ChainAt.cons partMini8_17 (chainMini8_18)))))

private theorem partMini8_30 : entry 8 8 21 61552 57258 2 4 456164 36971 73942 = true := by
  decide +kernel

private theorem partMini8_31 : entry 8 8 21 57258 53094 2 4 435018 36971 73942 = true := by
  decide +kernel

private theorem partMini8_32 : entry 8 8 21 53094 49513 2 4 413371 36971 73942 = true := by
  decide +kernel

private theorem partMini8_33 : entry 8 8 21 49513 46409 2 4 393699 36971 73942 = true := by
  decide +kernel

private theorem partMini8_34 : entry 8 8 21 46409 43843 2 4 375717 36971 73942 = true := by
  decide +kernel

private theorem partMini8_35 : entry 8 8 21 43843 41810 2 4 360091 36971 73942 = true := by
  decide +kernel

private theorem partMini8_36 : entry 8 8 21 41810 40003 2 5 347148 36971 73942 = true := by
  decide +kernel

private theorem partMini8_38 : entry 8 8 21 40003 34351 2 5 335169 36971 55456 = true := by
  decide +kernel

private theorem partMini8_39 : entry 8 8 21 34351 29447 2 5 294087 36971 55456 = true := by
  decide +kernel

private theorem partMini8_40 : entry 8 8 21 29447 25289 2 5 252105 36971 55456 = true := by
  decide +kernel

private theorem partMini8_41 : entry 8 8 21 25289 20885 2 5 208530 36971 55456 = true := by
  decide +kernel

private theorem partMini8_42 : entry 8 8 21 20885 14546 2 5 144185 36971 55456 = true := by
  decide +kernel

private theorem chainMini8_43 : ChainAt 8 8 21 14546 36971 55456 :=
  ChainAt.close (by decide +kernel : min 55456 (Maple.exteriorCost 14546) < 36971)

private theorem partMini8_44 : entry 8 8 21 40003 35172 2 5 286376 55456 73942 = true := by
  decide +kernel

private theorem partMini8_45 : entry 8 8 21 35172 30576 2 5 239206 55456 73942 = true := by
  decide +kernel

private theorem partMini8_46 : entry 8 8 21 30576 23800 2 5 178237 55456 73942 = true := by
  decide +kernel

private theorem chainMini8_47 : ChainAt 8 8 21 23800 55456 73942 :=
  ChainAt.close (by decide +kernel : min 73942 (Maple.exteriorCost 23800) < 55456)

private theorem chainMini8_37 : ChainAt 8 8 21 40003 36971 73942 :=
  ChainAt.split (mid:=55456) (ChainAt.cons partMini8_38 (ChainAt.cons partMini8_39 (ChainAt.cons partMini8_40 (ChainAt.cons partMini8_41 (ChainAt.cons partMini8_42 (chainMini8_43)))))) (ChainAt.cons partMini8_44 (ChainAt.cons partMini8_45 (ChainAt.cons partMini8_46 (chainMini8_47))))

private theorem chainMini8_33 : ChainAt 8 8 21 49513 36971 73942 :=
  ChainAt.cons partMini8_33 (ChainAt.cons partMini8_34 (ChainAt.cons partMini8_35 (ChainAt.cons partMini8_36 (chainMini8_37))))

private theorem chainMini8_9 : ChainAt 8 8 21 61552 0 73942 :=
  ChainAt.split (mid:=36971) (ChainAt.cons partMini8_10 (ChainAt.cons partMini8_11 (ChainAt.cons partMini8_12 (chainMini8_13)))) (ChainAt.cons partMini8_30 (ChainAt.cons partMini8_31 (ChainAt.cons partMini8_32 (chainMini8_33))))

private theorem partMini8_48 : entry 8 8 21 68474 62105 1 4 439043 73942 1000000 = true := by
  decide +kernel

private theorem partMini8_49 : entry 8 8 21 62105 58895 1 4 402024 73942 1000000 = true := by
  decide +kernel

private theorem partMini8_50 : entry 8 8 21 58895 56748 1 4 381669 73942 1000000 = true := by
  decide +kernel

private theorem partMini8_52 : entry 8 8 21 56748 52006 2 4 367261 73942 97367 = true := by
  decide +kernel

private theorem partMini8_53 : entry 8 8 21 52006 47832 2 5 332582 73942 97367 = true := by
  decide +kernel

private theorem partMini8_54 : entry 8 8 21 47832 43884 2 5 297602 73942 97367 = true := by
  decide +kernel

private theorem partMini8_55 : entry 8 8 21 43884 38907 2 5 258430 73942 97367 = true := by
  decide +kernel

private theorem partMini8_56 : entry 8 8 21 38907 31323 2 5 191383 73942 97367 = true := by
  decide +kernel

private theorem chainMini8_57 : ChainAt 8 8 21 31323 73942 97367 :=
  ChainAt.close (by decide +kernel : min 97367 (Maple.exteriorCost 31323) < 73942)

private theorem chainMini8_54 : ChainAt 8 8 21 47832 73942 97367 :=
  ChainAt.cons partMini8_54 (ChainAt.cons partMini8_55 (ChainAt.cons partMini8_56 (chainMini8_57)))

private theorem partMini8_58 : entry 8 8 21 56748 52384 1 4 304167 97367 1000000 = true := by
  decide +kernel

private theorem partMini8_59 : entry 8 8 21 52384 46485 2 5 255695 97367 1000000 = true := by
  decide +kernel

private theorem partMini8_60 : entry 8 8 21 46485 36554 2 5 126065 97367 1000000 = true := by
  decide +kernel

private theorem chainMini8_61 : ChainAt 8 8 21 36554 97367 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 36554) < 97367)

private theorem chainMini8_60 : ChainAt 8 8 21 46485 97367 1000000 :=
  ChainAt.cons partMini8_60 (chainMini8_61)

private theorem chainMini8_51 : ChainAt 8 8 21 56748 73942 1000000 :=
  ChainAt.split (mid:=97367) (ChainAt.cons partMini8_52 (ChainAt.cons partMini8_53 (chainMini8_54))) (ChainAt.cons partMini8_58 (ChainAt.cons partMini8_59 (chainMini8_60)))

private theorem chainMini8_6 : ChainAt 8 8 21 68474 0 1000000 :=
  ChainAt.split (mid:=73942) (ChainAt.cons partMini8_7 (ChainAt.cons partMini8_8 (chainMini8_9))) (ChainAt.cons partMini8_48 (ChainAt.cons partMini8_49 (ChainAt.cons partMini8_50 (chainMini8_51))))

theorem coverMini8 : Covers 8 8 21 :=
  ChainAt.cons partMini8_0 (ChainAt.cons partMini8_1 (ChainAt.cons partMini8_2 (ChainAt.cons partMini8_3 (ChainAt.cons partMini8_4 (ChainAt.cons partMini8_5 (chainMini8_6))))))

end Conjectures.Erdos272.ShortBound.Bay
