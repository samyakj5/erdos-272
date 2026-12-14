module

public import Conjectures.Erdos272.GlenMiniTree

/-! A witness of size between 18 and 18 and an avoider of size at least 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Glen
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini407k18v40_0 : entry 407 449 44 15878 101373 18 18 40 254000 241668 1 8 0 0 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_1 : entry 407 449 44 15878 101373 18 18 40 241668 235829 1 8 985695 0 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_2 : entry 407 449 44 15878 101373 18 18 40 235829 232673 1 8 973745 0 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_3 : entry 407 449 44 15878 101373 18 18 40 232673 230792 1 8 967224 0 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_5 : entry 407 449 44 15878 101373 18 18 40 230792 220345 1 8 963317 0 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_6 : entry 407 449 44 15878 101373 18 18 40 220345 217886 1 8 941319 0 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_8 : entry 407 449 44 15878 101373 18 18 40 217886 210545 1 8 936066 0 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_9 : entry 407 449 44 15878 101373 18 18 40 210545 202360 1 8 920204 0 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_10 : entry 407 449 44 15878 101373 18 18 40 202360 199929 1 8 902189 0 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_11 : entry 407 449 44 15878 101373 18 18 40 199929 198111 1 8 896769 0 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_13 : entry 407 449 44 15878 101373 18 18 40 198111 184422 2 8 892694 0 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_14 : entry 407 449 44 15878 101373 18 18 40 184422 169237 2 8 861388 0 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_15 : entry 407 449 44 15878 101373 18 18 40 169237 156896 2 8 825269 0 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_16 : entry 407 449 44 15878 101373 18 18 40 156896 147284 2 8 794702 0 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_17 : entry 407 449 44 15878 101373 18 18 40 147284 139477 3 8 770052 0 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_18 : entry 407 449 44 15878 101373 18 18 40 139477 133086 3 8 749433 0 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_19 : entry 407 449 44 15878 101373 18 18 40 133086 128422 3 8 732120 0 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_20 : entry 407 449 44 15878 101373 18 18 40 128422 124959 3 8 719221 0 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_22 : entry 407 449 44 15878 101373 18 18 40 124959 108251 3 8 709491 0 45175 = true := by
  decide +kernel

private theorem partMini407k18v40_23 : entry 407 449 44 15878 101373 18 18 40 108251 96323 5 240178 660531 0 45175 = true := by
  decide +kernel

private theorem partMini407k18v40_24 : entry 407 449 44 15878 101373 18 18 40 96323 80752 5 262224 623219 0 45175 = true := by
  decide +kernel

private theorem partMini407k18v40_25 : entry 407 449 44 15878 101373 18 18 40 80752 61264 5 291704 570838 0 45175 = true := by
  decide +kernel

private theorem partMini407k18v40_26 : entry 407 449 44 15878 101373 18 18 40 61264 37921 5 329819 497532 0 45175 = true := by
  decide +kernel

private theorem partMini407k18v40_27 : entry 407 449 44 15878 101373 18 18 40 37921 8237 5 9 391967 0 45175 = true := by
  decide +kernel

private theorem partMini407k18v40_28 : entry 407 449 44 15878 101373 18 18 40 8237 0 4 9 184016 0 45175 = true := by
  decide +kernel

private theorem chainMini407k18v40_27 : ChainAt 407 449 44 15878 101373 18 18 40 37921 0 45175 :=
  ChainAt.cons partMini407k18v40_27 (ChainAt.endAt partMini407k18v40_28)

private theorem partMini407k18v40_29 : entry 407 449 44 15878 101373 18 18 40 124959 116622 3 8 689179 45175 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_30 : entry 407 449 44 15878 101373 18 18 40 116622 111360 4 171275 662638 45175 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_31 : entry 407 449 44 15878 101373 18 18 40 111360 104037 5 152171 645280 45175 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_32 : entry 407 449 44 15878 101373 18 18 40 104037 94500 5 165314 620248 45175 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_33 : entry 407 449 44 15878 101373 18 18 40 94500 82350 5 182667 585905 45175 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_34 : entry 407 449 44 15878 101373 18 18 40 82350 67438 5 205184 538685 45175 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_35 : entry 407 449 44 15878 101373 18 18 40 67438 49025 5 233487 473637 45175 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_36 : entry 407 449 44 15878 101373 18 18 40 49025 25846 5 9 375991 45175 90351 = true := by
  decide +kernel

private theorem partMini407k18v40_37 : entry 407 449 44 15878 101373 18 18 40 25846 0 5 9 170455 45175 90351 = true := by
  decide +kernel

private theorem chainMini407k18v40_34 : ChainAt 407 449 44 15878 101373 18 18 40 82350 45175 90351 :=
  ChainAt.cons partMini407k18v40_34 (ChainAt.cons partMini407k18v40_35 (ChainAt.cons partMini407k18v40_36 (ChainAt.endAt partMini407k18v40_37)))

private theorem chainMini407k18v40_21 : ChainAt 407 449 44 15878 101373 18 18 40 124959 0 90351 :=
  ChainAt.split (mid:=45175) (ChainAt.cons partMini407k18v40_22 (ChainAt.cons partMini407k18v40_23 (ChainAt.cons partMini407k18v40_24 (ChainAt.cons partMini407k18v40_25 (ChainAt.cons partMini407k18v40_26 (chainMini407k18v40_27)))))) (ChainAt.cons partMini407k18v40_29 (ChainAt.cons partMini407k18v40_30 (ChainAt.cons partMini407k18v40_31 (ChainAt.cons partMini407k18v40_32 (ChainAt.cons partMini407k18v40_33 (chainMini407k18v40_34))))))

private theorem chainMini407k18v40_13 : ChainAt 407 449 44 15878 101373 18 18 40 198111 0 90351 :=
  ChainAt.cons partMini407k18v40_13 (ChainAt.cons partMini407k18v40_14 (ChainAt.cons partMini407k18v40_15 (ChainAt.cons partMini407k18v40_16 (ChainAt.cons partMini407k18v40_17 (ChainAt.cons partMini407k18v40_18 (ChainAt.cons partMini407k18v40_19 (ChainAt.cons partMini407k18v40_20 (chainMini407k18v40_21))))))))

private theorem partMini407k18v40_38 : entry 407 449 44 15878 101373 18 18 40 198111 185724 2 8 880192 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_39 : entry 407 449 44 15878 101373 18 18 40 185724 175567 2 8 848072 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_40 : entry 407 449 44 15878 101373 18 18 40 175567 165532 2 8 820677 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_41 : entry 407 449 44 15878 101373 18 18 40 165532 157685 2 8 792558 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_42 : entry 407 449 44 15878 101373 18 18 40 157685 153064 2 8 769757 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_43 : entry 407 449 44 15878 101373 18 18 40 153064 149149 3 8 755963 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_44 : entry 407 449 44 15878 101373 18 18 40 149149 146004 3 8 744048 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_45 : entry 407 449 44 15878 101373 18 18 40 146004 141776 3 8 734316 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_46 : entry 407 449 44 15878 101373 18 18 40 141776 137020 3 8 720996 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_47 : entry 407 449 44 15878 101373 18 18 40 137020 134106 3 8 705666 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_48 : entry 407 449 44 15878 101373 18 18 40 134106 131743 3 8 696081 90351 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_50 : entry 407 449 44 15878 101373 18 18 40 131743 122038 3 8 688195 90351 135527 = true := by
  decide +kernel

private theorem partMini407k18v40_51 : entry 407 449 44 15878 101373 18 18 40 122038 116689 3 8 654646 90351 135527 = true := by
  decide +kernel

private theorem partMini407k18v40_52 : entry 407 449 44 15878 101373 18 18 40 116689 112447 5 61956 635270 90351 135527 = true := by
  decide +kernel

private theorem partMini407k18v40_53 : entry 407 449 44 15878 101373 18 18 40 112447 106443 5 69351 619396 90351 135527 = true := by
  decide +kernel

private theorem partMini407k18v40_54 : entry 407 449 44 15878 101373 18 18 40 106443 98539 5 79901 596074 90351 135527 = true := by
  decide +kernel

private theorem partMini407k18v40_55 : entry 407 449 44 15878 101373 18 18 40 98539 88582 5 93940 563614 90351 135527 = true := by
  decide +kernel

private theorem partMini407k18v40_56 : entry 407 449 44 15878 101373 18 18 40 88582 76449 5 111881 519219 90351 135527 = true := by
  decide +kernel

private theorem partMini407k18v40_57 : entry 407 449 44 15878 101373 18 18 40 76449 61760 5 134147 457896 90351 135527 = true := by
  decide +kernel

private theorem partMini407k18v40_58 : entry 407 449 44 15878 101373 18 18 40 61760 42316 5 9 365801 90351 135527 = true := by
  decide +kernel

private theorem chainMini407k18v40_59 : ChainAt 407 449 44 15878 101373 18 18 40 42316 90351 135527 :=
  ChainAt.close (by decide +kernel : min 135527 (Maple.exteriorCost 42316) < 90351)

private theorem chainMini407k18v40_52 : ChainAt 407 449 44 15878 101373 18 18 40 116689 90351 135527 :=
  ChainAt.cons partMini407k18v40_52 (ChainAt.cons partMini407k18v40_53 (ChainAt.cons partMini407k18v40_54 (ChainAt.cons partMini407k18v40_55 (ChainAt.cons partMini407k18v40_56 (ChainAt.cons partMini407k18v40_57 (ChainAt.cons partMini407k18v40_58 (chainMini407k18v40_59)))))))

private theorem partMini407k18v40_60 : entry 407 449 44 15878 101373 18 18 40 131743 126287 3 8 661750 135527 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_61 : entry 407 449 44 15878 101373 18 18 40 126287 123021 3 8 640483 135527 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_63 : entry 407 449 44 15878 101373 18 18 40 123021 116677 3 8 627310 135527 158115 = true := by
  decide +kernel

private theorem partMini407k18v40_64 : entry 407 449 44 15878 101373 18 18 40 116677 108295 5 9 600652 135527 158115 = true := by
  decide +kernel

private theorem partMini407k18v40_65 : entry 407 449 44 15878 101373 18 18 40 108295 97449 5 9 562873 135527 158115 = true := by
  decide +kernel

private theorem partMini407k18v40_66 : entry 407 449 44 15878 101373 18 18 40 97449 83736 5 15899 508311 135527 158115 = true := by
  decide +kernel

private theorem partMini407k18v40_67 : entry 407 449 44 15878 101373 18 18 40 83736 67003 5 40287 424833 135527 158115 = true := by
  decide +kernel

private theorem partMini407k18v40_68 : entry 407 449 44 15878 101373 18 18 40 67003 41241 5 70791 261824 135527 158115 = true := by
  decide +kernel

private theorem chainMini407k18v40_69 : ChainAt 407 449 44 15878 101373 18 18 40 41241 135527 158115 :=
  ChainAt.close (by decide +kernel : min 158115 (Maple.exteriorCost 41241) < 135527)

private theorem partMini407k18v40_70 : entry 407 449 44 15878 101373 18 18 40 123021 117849 5 9 608783 158115 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_71 : entry 407 449 44 15878 101373 18 18 40 117849 110793 5 9 585076 158115 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_72 : entry 407 449 44 15878 101373 18 18 40 110793 101662 5 9 550413 158115 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_73 : entry 407 449 44 15878 101373 18 18 40 101662 90150 5 9 500348 158115 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_74 : entry 407 449 44 15878 101373 18 18 40 90150 75599 5 9 423998 158115 180703 = true := by
  decide +kernel

private theorem partMini407k18v40_75 : entry 407 449 44 15878 101373 18 18 40 75599 51368 5 15187 266286 158115 180703 = true := by
  decide +kernel

private theorem chainMini407k18v40_76 : ChainAt 407 449 44 15878 101373 18 18 40 51368 158115 180703 :=
  ChainAt.close (by decide +kernel : min 180703 (Maple.exteriorCost 51368) < 158115)

private theorem chainMini407k18v40_62 : ChainAt 407 449 44 15878 101373 18 18 40 123021 135527 180703 :=
  ChainAt.split (mid:=158115) (ChainAt.cons partMini407k18v40_63 (ChainAt.cons partMini407k18v40_64 (ChainAt.cons partMini407k18v40_65 (ChainAt.cons partMini407k18v40_66 (ChainAt.cons partMini407k18v40_67 (ChainAt.cons partMini407k18v40_68 (chainMini407k18v40_69))))))) (ChainAt.cons partMini407k18v40_70 (ChainAt.cons partMini407k18v40_71 (ChainAt.cons partMini407k18v40_72 (ChainAt.cons partMini407k18v40_73 (ChainAt.cons partMini407k18v40_74 (ChainAt.cons partMini407k18v40_75 (chainMini407k18v40_76)))))))

private theorem chainMini407k18v40_49 : ChainAt 407 449 44 15878 101373 18 18 40 131743 90351 180703 :=
  ChainAt.split (mid:=135527) (ChainAt.cons partMini407k18v40_50 (ChainAt.cons partMini407k18v40_51 (chainMini407k18v40_52))) (ChainAt.cons partMini407k18v40_60 (ChainAt.cons partMini407k18v40_61 (chainMini407k18v40_62)))

private theorem chainMini407k18v40_38 : ChainAt 407 449 44 15878 101373 18 18 40 198111 90351 180703 :=
  ChainAt.cons partMini407k18v40_38 (ChainAt.cons partMini407k18v40_39 (ChainAt.cons partMini407k18v40_40 (ChainAt.cons partMini407k18v40_41 (ChainAt.cons partMini407k18v40_42 (ChainAt.cons partMini407k18v40_43 (ChainAt.cons partMini407k18v40_44 (ChainAt.cons partMini407k18v40_45 (ChainAt.cons partMini407k18v40_46 (ChainAt.cons partMini407k18v40_47 (ChainAt.cons partMini407k18v40_48 (chainMini407k18v40_49)))))))))))

private theorem chainMini407k18v40_12 : ChainAt 407 449 44 15878 101373 18 18 40 198111 0 180703 :=
  ChainAt.split (mid:=90351) (chainMini407k18v40_13) (chainMini407k18v40_38)

private theorem partMini407k18v40_77 : entry 407 449 44 15878 101373 18 18 40 217886 200567 1 8 919947 180703 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_78 : entry 407 449 44 15878 101373 18 18 40 200567 195101 1 8 871328 180703 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_80 : entry 407 449 44 15878 101373 18 18 40 195101 184912 2 8 855254 180703 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_81 : entry 407 449 44 15878 101373 18 18 40 184912 175549 2 8 824215 180703 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_82 : entry 407 449 44 15878 101373 18 18 40 175549 168043 2 8 794304 180703 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_83 : entry 407 449 44 15878 101373 18 18 40 168043 161864 2 8 769224 180703 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_84 : entry 407 449 44 15878 101373 18 18 40 161864 154826 3 8 747742 180703 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_85 : entry 407 449 44 15878 101373 18 18 40 154826 147849 3 8 722232 180703 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_86 : entry 407 449 44 15878 101373 18 18 40 147849 143270 3 8 695691 180703 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_87 : entry 407 449 44 15878 101373 18 18 40 143270 140091 3 8 677499 180703 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_88 : entry 407 449 44 15878 101373 18 18 40 140091 138238 3 8 664464 180703 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_90 : entry 407 449 44 15878 101373 18 18 40 138238 131157 3 8 656701 180703 225879 = true := by
  decide +kernel

private theorem partMini407k18v40_91 : entry 407 449 44 15878 101373 18 18 40 131157 126984 3 8 625782 180703 225879 = true := by
  decide +kernel

private theorem partMini407k18v40_92 : entry 407 449 44 15878 101373 18 18 40 126984 124652 3 8 606504 180703 225879 = true := by
  decide +kernel

private theorem partMini407k18v40_94 : entry 407 449 44 15878 101373 18 18 40 124652 119670 5 9 595339 180703 203291 = true := by
  decide +kernel

private theorem partMini407k18v40_95 : entry 407 449 44 15878 101373 18 18 40 119670 113117 5 9 570408 180703 203291 = true := by
  decide +kernel

private theorem partMini407k18v40_96 : entry 407 449 44 15878 101373 18 18 40 113117 104804 5 9 534936 180703 203291 = true := by
  decide +kernel

private theorem partMini407k18v40_97 : entry 407 449 44 15878 101373 18 18 40 104804 93931 5 9 483975 180703 203291 = true := by
  decide +kernel

private theorem partMini407k18v40_98 : entry 407 449 44 15878 101373 18 18 40 93931 79579 5 9 399933 180703 203291 = true := by
  decide +kernel

private theorem chainMini407k18v40_99 : ChainAt 407 449 44 15878 101373 18 18 40 79579 180703 203291 :=
  ChainAt.close (by decide +kernel : min 203291 (Maple.exteriorCost 79579) < 180703)

private theorem chainMini407k18v40_96 : ChainAt 407 449 44 15878 101373 18 18 40 113117 180703 203291 :=
  ChainAt.cons partMini407k18v40_96 (ChainAt.cons partMini407k18v40_97 (ChainAt.cons partMini407k18v40_98 (chainMini407k18v40_99)))

private theorem partMini407k18v40_100 : entry 407 449 44 15878 101373 18 18 40 124652 119297 5 9 570967 203291 225879 = true := by
  decide +kernel

private theorem partMini407k18v40_101 : entry 407 449 44 15878 101373 18 18 40 119297 112296 5 9 540356 203291 225879 = true := by
  decide +kernel

private theorem partMini407k18v40_102 : entry 407 449 44 15878 101373 18 18 40 112296 103194 5 9 495497 203291 225879 = true := by
  decide +kernel

private theorem partMini407k18v40_103 : entry 407 449 44 15878 101373 18 18 40 103194 90783 5 9 423785 203291 225879 = true := by
  decide +kernel

private theorem chainMini407k18v40_104 : ChainAt 407 449 44 15878 101373 18 18 40 90783 203291 225879 :=
  ChainAt.close (by decide +kernel : min 225879 (Maple.exteriorCost 90783) < 203291)

private theorem chainMini407k18v40_102 : ChainAt 407 449 44 15878 101373 18 18 40 112296 203291 225879 :=
  ChainAt.cons partMini407k18v40_102 (ChainAt.cons partMini407k18v40_103 (chainMini407k18v40_104))

private theorem chainMini407k18v40_93 : ChainAt 407 449 44 15878 101373 18 18 40 124652 180703 225879 :=
  ChainAt.split (mid:=203291) (ChainAt.cons partMini407k18v40_94 (ChainAt.cons partMini407k18v40_95 (chainMini407k18v40_96))) (ChainAt.cons partMini407k18v40_100 (ChainAt.cons partMini407k18v40_101 (chainMini407k18v40_102)))

private theorem partMini407k18v40_105 : entry 407 449 44 15878 101373 18 18 40 138238 132601 3 8 618527 225879 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_106 : entry 407 449 44 15878 101373 18 18 40 132601 129139 3 8 588473 225879 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_107 : entry 407 449 44 15878 101373 18 18 40 129139 127038 3 8 568702 225879 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_108 : entry 407 449 44 15878 101373 18 18 40 127038 125183 5 9 556122 225879 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_109 : entry 407 449 44 15878 101373 18 18 40 125183 122795 5 9 544600 225879 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_110 : entry 407 449 44 15878 101373 18 18 40 122795 119769 5 9 529117 225879 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_111 : entry 407 449 44 15878 101373 18 18 40 119769 115466 5 9 508271 225879 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_112 : entry 407 449 44 15878 101373 18 18 40 115466 108694 5 9 475619 225879 271055 = true := by
  decide +kernel

private theorem partMini407k18v40_113 : entry 407 449 44 15878 101373 18 18 40 108694 95806 5 9 412877 225879 271055 = true := by
  decide +kernel

private theorem chainMini407k18v40_114 : ChainAt 407 449 44 15878 101373 18 18 40 95806 225879 271055 :=
  ChainAt.close (by decide +kernel : min 271055 (Maple.exteriorCost 95806) < 225879)

private theorem chainMini407k18v40_111 : ChainAt 407 449 44 15878 101373 18 18 40 119769 225879 271055 :=
  ChainAt.cons partMini407k18v40_111 (ChainAt.cons partMini407k18v40_112 (ChainAt.cons partMini407k18v40_113 (chainMini407k18v40_114)))

private theorem chainMini407k18v40_89 : ChainAt 407 449 44 15878 101373 18 18 40 138238 180703 271055 :=
  ChainAt.split (mid:=225879) (ChainAt.cons partMini407k18v40_90 (ChainAt.cons partMini407k18v40_91 (ChainAt.cons partMini407k18v40_92 (chainMini407k18v40_93)))) (ChainAt.cons partMini407k18v40_105 (ChainAt.cons partMini407k18v40_106 (ChainAt.cons partMini407k18v40_107 (ChainAt.cons partMini407k18v40_108 (ChainAt.cons partMini407k18v40_109 (ChainAt.cons partMini407k18v40_110 (chainMini407k18v40_111)))))))

private theorem chainMini407k18v40_82 : ChainAt 407 449 44 15878 101373 18 18 40 175549 180703 271055 :=
  ChainAt.cons partMini407k18v40_82 (ChainAt.cons partMini407k18v40_83 (ChainAt.cons partMini407k18v40_84 (ChainAt.cons partMini407k18v40_85 (ChainAt.cons partMini407k18v40_86 (ChainAt.cons partMini407k18v40_87 (ChainAt.cons partMini407k18v40_88 (chainMini407k18v40_89)))))))

private theorem partMini407k18v40_115 : entry 407 449 44 15878 101373 18 18 40 195101 184127 2 8 831915 271055 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_116 : entry 407 449 44 15878 101373 18 18 40 184127 174190 2 7 791116 271055 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_117 : entry 407 449 44 15878 101373 18 18 40 174190 161279 2 8 751175 271055 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_118 : entry 407 449 44 15878 101373 18 18 40 161279 151993 3 8 693647 271055 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_119 : entry 407 449 44 15878 101373 18 18 40 151993 145343 3 8 646829 271055 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_120 : entry 407 449 44 15878 101373 18 18 40 145343 139653 3 8 609313 271055 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_121 : entry 407 449 44 15878 101373 18 18 40 139653 134106 3 8 573510 271055 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_122 : entry 407 449 44 15878 101373 18 18 40 134106 128878 3 8 533911 271055 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_123 : entry 407 449 44 15878 101373 18 18 40 128878 123294 5 9 490057 271055 361407 = true := by
  decide +kernel

private theorem partMini407k18v40_124 : entry 407 449 44 15878 101373 18 18 40 123294 112006 5 9 430198 271055 361407 = true := by
  decide +kernel

private theorem chainMini407k18v40_125 : ChainAt 407 449 44 15878 101373 18 18 40 112006 271055 361407 :=
  ChainAt.close (by decide +kernel : min 361407 (Maple.exteriorCost 112006) < 271055)

private theorem chainMini407k18v40_117 : ChainAt 407 449 44 15878 101373 18 18 40 174190 271055 361407 :=
  ChainAt.cons partMini407k18v40_117 (ChainAt.cons partMini407k18v40_118 (ChainAt.cons partMini407k18v40_119 (ChainAt.cons partMini407k18v40_120 (ChainAt.cons partMini407k18v40_121 (ChainAt.cons partMini407k18v40_122 (ChainAt.cons partMini407k18v40_123 (ChainAt.cons partMini407k18v40_124 (chainMini407k18v40_125))))))))

private theorem chainMini407k18v40_79 : ChainAt 407 449 44 15878 101373 18 18 40 195101 180703 361407 :=
  ChainAt.split (mid:=271055) (ChainAt.cons partMini407k18v40_80 (ChainAt.cons partMini407k18v40_81 (chainMini407k18v40_82))) (ChainAt.cons partMini407k18v40_115 (ChainAt.cons partMini407k18v40_116 (chainMini407k18v40_117)))

private theorem chainMini407k18v40_7 : ChainAt 407 449 44 15878 101373 18 18 40 217886 0 361407 :=
  ChainAt.split (mid:=180703) (ChainAt.cons partMini407k18v40_8 (ChainAt.cons partMini407k18v40_9 (ChainAt.cons partMini407k18v40_10 (ChainAt.cons partMini407k18v40_11 (chainMini407k18v40_12))))) (ChainAt.cons partMini407k18v40_77 (ChainAt.cons partMini407k18v40_78 (chainMini407k18v40_79)))

private theorem partMini407k18v40_126 : entry 407 449 44 15878 101373 18 18 40 230792 214773 1 8 939207 361407 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_127 : entry 407 449 44 15878 101373 18 18 40 214773 199247 1 8 880524 361407 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_128 : entry 407 449 44 15878 101373 18 18 40 199247 192713 1 8 816444 361407 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_129 : entry 407 449 44 15878 101373 18 18 40 192713 183303 2 8 786581 361407 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_130 : entry 407 449 44 15878 101373 18 18 40 183303 169509 2 8 739425 361407 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_131 : entry 407 449 44 15878 101373 18 18 40 169509 155570 3 8 656887 361407 1000000 = true := by
  decide +kernel

private theorem partMini407k18v40_132 : entry 407 449 44 15878 101373 18 18 40 155570 138575 3 8 537346 361407 1000000 = true := by
  decide +kernel

private theorem chainMini407k18v40_133 : ChainAt 407 449 44 15878 101373 18 18 40 138575 361407 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 138575) < 361407)

private theorem chainMini407k18v40_4 : ChainAt 407 449 44 15878 101373 18 18 40 230792 0 1000000 :=
  ChainAt.split (mid:=361407) (ChainAt.cons partMini407k18v40_5 (ChainAt.cons partMini407k18v40_6 (chainMini407k18v40_7))) (ChainAt.cons partMini407k18v40_126 (ChainAt.cons partMini407k18v40_127 (ChainAt.cons partMini407k18v40_128 (ChainAt.cons partMini407k18v40_129 (ChainAt.cons partMini407k18v40_130 (ChainAt.cons partMini407k18v40_131 (ChainAt.cons partMini407k18v40_132 (chainMini407k18v40_133))))))))

theorem coverMini407k18v40 : Covers 407 449 44 15878 101373 18 18 40 :=
  ChainAt.cons partMini407k18v40_0 (ChainAt.cons partMini407k18v40_1 (ChainAt.cons partMini407k18v40_2 (ChainAt.cons partMini407k18v40_3 (chainMini407k18v40_4))))


private theorem gainMini407k18v40 : WorstPoint.Gram.checkGain false 18 32810 407 43 = true := by
  decide +kernel

private theorem tollMini407k18v40 : PairRay.CrestPrime.toll 407 449 18 449 ≤ 15878*407 := by
  decide +kernel

theorem rangeMini407k18v40 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 407 ≤ n) (hM : n ≤ 449)
    (hy : 18 ≤ Y.card) (hY : Y.card ≤ 18) (hb : 40 ≤ B.card) (hB : B.card ≤ 44) :
    F.card ≤ szabo n :=
  finish (N:=407) (M:=449) (k:=18) (H:=18) (p:=15878) (L:=101373) (m:=44) (v:=40) (P:=32810)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini407k18v40 (by decide) gainMini407k18v40
    (by decide) (by decide) coverMini407k18v40

end Conjectures.Erdos272.ShortBound.Glen
