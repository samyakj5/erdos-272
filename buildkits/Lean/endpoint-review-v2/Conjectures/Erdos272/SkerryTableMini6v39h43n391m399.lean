module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 6 and an avoider of size between 39 and 43. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini6v39h43n391m399_0 : entry 391 399 43 6030 86082 6 6 39 254000 101548 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_1 : entry 391 399 43 6030 86082 6 6 39 101548 58954 1 4 640666 0 1000000 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_2 : entry 391 399 43 6030 86082 6 6 39 58954 50493 1 4 488943 0 1000000 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_3 : entry 391 399 43 6030 86082 6 6 39 50493 48573 1 5 452747 0 1000000 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_5 : entry 391 399 43 6030 86082 6 6 39 48573 45559 1 5 444120 0 51194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_7 : entry 391 399 43 6030 86082 6 6 39 45559 43431 1 7 430226 0 25597 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_10 : entry 391 399 43 6030 86082 6 6 39 43431 40842 2 7 420137 0 6399 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_11 : entry 391 399 43 6030 86082 6 6 39 40842 37481 2 7 407523 0 6399 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_12 : entry 391 399 43 6030 86082 6 6 39 37481 32614 2 7 390535 0 6399 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_13 : entry 391 399 43 6030 86082 6 6 39 32614 25616 2 7 364521 0 6399 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_14 : entry 391 399 43 6030 86082 6 6 39 25616 15199 2 7 323434 0 6399 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_15 : entry 391 399 43 6030 86082 6 6 39 15199 569 2 7 249903 0 6399 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_16 : entry 391 399 43 6030 86082 6 6 39 569 0 2 7 51042 0 6399 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_13 : ChainAt 391 399 43 6030 86082 6 6 39 32614 0 6399 :=
  ChainAt.cons partMini6v39h43n391m399_13 (ChainAt.cons partMini6v39h43n391m399_14 (ChainAt.cons partMini6v39h43n391m399_15 (ChainAt.endAt partMini6v39h43n391m399_16)))

private theorem partMini6v39h43n391m399_18 : entry 391 399 43 6030 86082 6 6 39 43431 40311 2 7 410940 6399 9598 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_19 : entry 391 399 43 6030 86082 6 6 39 40311 35787 2 7 395074 6399 9598 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_20 : entry 391 399 43 6030 86082 6 6 39 35787 29626 2 7 370830 6399 9598 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_21 : entry 391 399 43 6030 86082 6 6 39 29626 20625 2 7 334921 6399 9598 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_22 : entry 391 399 43 6030 86082 6 6 39 20625 7883 2 7 273822 6399 9598 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_23 : entry 391 399 43 6030 86082 6 6 39 7883 0 2 7 146755 6399 9598 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_20 : ChainAt 391 399 43 6030 86082 6 6 39 35787 6399 9598 :=
  ChainAt.cons partMini6v39h43n391m399_20 (ChainAt.cons partMini6v39h43n391m399_21 (ChainAt.cons partMini6v39h43n391m399_22 (ChainAt.endAt partMini6v39h43n391m399_23)))

private theorem partMini6v39h43n391m399_24 : entry 391 399 43 6030 86082 6 6 39 43431 40427 2 7 406150 9598 12798 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_25 : entry 391 399 43 6030 86082 6 6 39 40427 36595 2 7 390562 9598 12798 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_26 : entry 391 399 43 6030 86082 6 6 39 36595 31176 2 7 369690 9598 12798 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_27 : entry 391 399 43 6030 86082 6 6 39 31176 23498 2 7 337894 9598 12798 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_28 : entry 391 399 43 6030 86082 6 6 39 23498 12336 2 7 286589 9598 12798 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_29 : entry 391 399 43 6030 86082 6 6 39 12336 0 2 7 186829 9598 12798 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_26 : ChainAt 391 399 43 6030 86082 6 6 39 36595 9598 12798 :=
  ChainAt.cons partMini6v39h43n391m399_26 (ChainAt.cons partMini6v39h43n391m399_27 (ChainAt.cons partMini6v39h43n391m399_28 (ChainAt.endAt partMini6v39h43n391m399_29)))

private theorem chainMini6v39h43n391m399_17 : ChainAt 391 399 43 6030 86082 6 6 39 43431 6399 12798 :=
  ChainAt.split (mid:=9598) (ChainAt.cons partMini6v39h43n391m399_18 (ChainAt.cons partMini6v39h43n391m399_19 (chainMini6v39h43n391m399_20))) (ChainAt.cons partMini6v39h43n391m399_24 (ChainAt.cons partMini6v39h43n391m399_25 (chainMini6v39h43n391m399_26)))

private theorem chainMini6v39h43n391m399_9 : ChainAt 391 399 43 6030 86082 6 6 39 43431 0 12798 :=
  ChainAt.split (mid:=6399) (ChainAt.cons partMini6v39h43n391m399_10 (ChainAt.cons partMini6v39h43n391m399_11 (ChainAt.cons partMini6v39h43n391m399_12 (chainMini6v39h43n391m399_13)))) (chainMini6v39h43n391m399_17)

private theorem partMini6v39h43n391m399_32 : entry 391 399 43 6030 86082 6 6 39 43431 40946 2 7 401219 12798 15997 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_33 : entry 391 399 43 6030 86082 6 6 39 40946 37680 2 7 388089 12798 15997 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_34 : entry 391 399 43 6030 86082 6 6 39 37680 32911 2 7 370093 12798 15997 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_35 : entry 391 399 43 6030 86082 6 6 39 32911 25997 2 7 342034 12798 15997 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_36 : entry 391 399 43 6030 86082 6 6 39 25997 16125 2 7 296411 12798 15997 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_37 : entry 391 399 43 6030 86082 6 6 39 16125 3293 2 7 213788 12798 15997 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_38 : ChainAt 391 399 43 6030 86082 6 6 39 3293 12798 15997 :=
  ChainAt.close (by decide +kernel : min 15997 (Maple.exteriorCost 3293) < 12798)

private theorem chainMini6v39h43n391m399_34 : ChainAt 391 399 43 6030 86082 6 6 39 37680 12798 15997 :=
  ChainAt.cons partMini6v39h43n391m399_34 (ChainAt.cons partMini6v39h43n391m399_35 (ChainAt.cons partMini6v39h43n391m399_36 (ChainAt.cons partMini6v39h43n391m399_37 (chainMini6v39h43n391m399_38))))

private theorem partMini6v39h43n391m399_39 : entry 391 399 43 6030 86082 6 6 39 43431 40889 2 7 396142 15997 19197 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_40 : entry 391 399 43 6030 86082 6 6 39 40889 37561 2 7 382399 15997 19197 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_41 : entry 391 399 43 6030 86082 6 6 39 37561 32735 2 7 363578 15997 19197 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_42 : entry 391 399 43 6030 86082 6 6 39 32735 25772 2 7 334295 15997 19197 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_43 : entry 391 399 43 6030 86082 6 6 39 25772 16031 2 7 286446 15997 19197 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_44 : entry 391 399 43 6030 86082 6 6 39 16031 3655 2 7 199292 15997 19197 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_45 : ChainAt 391 399 43 6030 86082 6 6 39 3655 15997 19197 :=
  ChainAt.close (by decide +kernel : min 19197 (Maple.exteriorCost 3655) < 15997)

private theorem chainMini6v39h43n391m399_41 : ChainAt 391 399 43 6030 86082 6 6 39 37561 15997 19197 :=
  ChainAt.cons partMini6v39h43n391m399_41 (ChainAt.cons partMini6v39h43n391m399_42 (ChainAt.cons partMini6v39h43n391m399_43 (ChainAt.cons partMini6v39h43n391m399_44 (chainMini6v39h43n391m399_45))))

private theorem chainMini6v39h43n391m399_31 : ChainAt 391 399 43 6030 86082 6 6 39 43431 12798 19197 :=
  ChainAt.split (mid:=15997) (ChainAt.cons partMini6v39h43n391m399_32 (ChainAt.cons partMini6v39h43n391m399_33 (chainMini6v39h43n391m399_34))) (ChainAt.cons partMini6v39h43n391m399_39 (ChainAt.cons partMini6v39h43n391m399_40 (chainMini6v39h43n391m399_41)))

private theorem partMini6v39h43n391m399_47 : entry 391 399 43 6030 86082 6 6 39 43431 41379 2 7 390904 19197 22397 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_48 : entry 391 399 43 6030 86082 6 6 39 41379 38577 2 7 379590 19197 22397 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_49 : entry 391 399 43 6030 86082 6 6 39 38577 34353 2 7 363534 19197 22397 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_50 : entry 391 399 43 6030 86082 6 6 39 34353 28534 2 7 337788 19197 22397 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_51 : entry 391 399 43 6030 86082 6 6 39 28534 20113 2 7 298413 19197 22397 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_52 : entry 391 399 43 6030 86082 6 6 39 20113 8886 2 7 228509 19197 22397 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_53 : ChainAt 391 399 43 6030 86082 6 6 39 8886 19197 22397 :=
  ChainAt.close (by decide +kernel : min 22397 (Maple.exteriorCost 8886) < 19197)

private theorem chainMini6v39h43n391m399_49 : ChainAt 391 399 43 6030 86082 6 6 39 38577 19197 22397 :=
  ChainAt.cons partMini6v39h43n391m399_49 (ChainAt.cons partMini6v39h43n391m399_50 (ChainAt.cons partMini6v39h43n391m399_51 (ChainAt.cons partMini6v39h43n391m399_52 (chainMini6v39h43n391m399_53))))

private theorem partMini6v39h43n391m399_54 : entry 391 399 43 6030 86082 6 6 39 43431 41506 2 7 385498 22397 25597 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_55 : entry 391 399 43 6030 86082 6 6 39 41506 38825 2 7 374632 22397 25597 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_56 : entry 391 399 43 6030 86082 6 6 39 38825 35206 2 7 358910 22397 25597 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_57 : entry 391 399 43 6030 86082 6 6 39 35206 30066 2 7 336427 22397 25597 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_58 : entry 391 399 43 6030 86082 6 6 39 30066 22377 2 7 301361 22397 25597 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_59 : entry 391 399 43 6030 86082 6 6 39 22377 12112 2 7 238371 22397 25597 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_60 : entry 391 399 43 6030 86082 6 6 39 12112 0 2 7 90196 22397 25597 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_56 : ChainAt 391 399 43 6030 86082 6 6 39 38825 22397 25597 :=
  ChainAt.cons partMini6v39h43n391m399_56 (ChainAt.cons partMini6v39h43n391m399_57 (ChainAt.cons partMini6v39h43n391m399_58 (ChainAt.cons partMini6v39h43n391m399_59 (ChainAt.endAt partMini6v39h43n391m399_60))))

private theorem chainMini6v39h43n391m399_46 : ChainAt 391 399 43 6030 86082 6 6 39 43431 19197 25597 :=
  ChainAt.split (mid:=22397) (ChainAt.cons partMini6v39h43n391m399_47 (ChainAt.cons partMini6v39h43n391m399_48 (chainMini6v39h43n391m399_49))) (ChainAt.cons partMini6v39h43n391m399_54 (ChainAt.cons partMini6v39h43n391m399_55 (chainMini6v39h43n391m399_56)))

private theorem chainMini6v39h43n391m399_30 : ChainAt 391 399 43 6030 86082 6 6 39 43431 12798 25597 :=
  ChainAt.split (mid:=19197) (chainMini6v39h43n391m399_31) (chainMini6v39h43n391m399_46)

private theorem chainMini6v39h43n391m399_8 : ChainAt 391 399 43 6030 86082 6 6 39 43431 0 25597 :=
  ChainAt.split (mid:=12798) (chainMini6v39h43n391m399_9) (chainMini6v39h43n391m399_30)

private theorem partMini6v39h43n391m399_63 : entry 391 399 43 6030 86082 6 6 39 45559 43270 1 7 391833 25597 31996 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_66 : entry 391 399 43 6030 86082 6 6 39 43270 41098 2 7 378990 25597 27196 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_67 : entry 391 399 43 6030 86082 6 6 39 41098 38145 2 7 366353 25597 27196 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_68 : entry 391 399 43 6030 86082 6 6 39 38145 33739 2 7 348370 25597 27196 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_69 : entry 391 399 43 6030 86082 6 6 39 33739 27215 2 7 319478 25597 27196 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_70 : entry 391 399 43 6030 86082 6 6 39 27215 17978 2 7 270429 25597 27196 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_71 : entry 391 399 43 6030 86082 6 6 39 17978 6451 2 7 175127 25597 27196 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_72 : ChainAt 391 399 43 6030 86082 6 6 39 6451 25597 27196 :=
  ChainAt.close (by decide +kernel : min 27196 (Maple.exteriorCost 6451) < 25597)

private theorem chainMini6v39h43n391m399_67 : ChainAt 391 399 43 6030 86082 6 6 39 41098 25597 27196 :=
  ChainAt.cons partMini6v39h43n391m399_67 (ChainAt.cons partMini6v39h43n391m399_68 (ChainAt.cons partMini6v39h43n391m399_69 (ChainAt.cons partMini6v39h43n391m399_70 (ChainAt.cons partMini6v39h43n391m399_71 (chainMini6v39h43n391m399_72)))))

private theorem partMini6v39h43n391m399_73 : entry 391 399 43 6030 86082 6 6 39 43270 41390 2 7 376114 27196 28796 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_74 : entry 391 399 43 6030 86082 6 6 39 41390 38286 2 7 365056 27196 28796 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_75 : entry 391 399 43 6030 86082 6 6 39 38286 34155 2 7 345953 27196 28796 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_76 : entry 391 399 43 6030 86082 6 6 39 34155 28033 2 7 318572 27196 28796 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_77 : entry 391 399 43 6030 86082 6 6 39 28033 19145 2 7 272356 27196 28796 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_78 : entry 391 399 43 6030 86082 6 6 39 19145 8013 2 7 181949 27196 28796 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_79 : ChainAt 391 399 43 6030 86082 6 6 39 8013 27196 28796 :=
  ChainAt.close (by decide +kernel : min 28796 (Maple.exteriorCost 8013) < 27196)

private theorem chainMini6v39h43n391m399_74 : ChainAt 391 399 43 6030 86082 6 6 39 41390 27196 28796 :=
  ChainAt.cons partMini6v39h43n391m399_74 (ChainAt.cons partMini6v39h43n391m399_75 (ChainAt.cons partMini6v39h43n391m399_76 (ChainAt.cons partMini6v39h43n391m399_77 (ChainAt.cons partMini6v39h43n391m399_78 (chainMini6v39h43n391m399_79)))))

private theorem chainMini6v39h43n391m399_65 : ChainAt 391 399 43 6030 86082 6 6 39 43270 25597 28796 :=
  ChainAt.split (mid:=27196) (ChainAt.cons partMini6v39h43n391m399_66 (chainMini6v39h43n391m399_67)) (ChainAt.cons partMini6v39h43n391m399_73 (chainMini6v39h43n391m399_74))

private theorem partMini6v39h43n391m399_81 : entry 391 399 43 6030 86082 6 6 39 43270 41229 2 7 373184 28796 30396 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_82 : entry 391 399 43 6030 86082 6 6 39 41229 38402 2 7 360997 28796 30396 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_83 : entry 391 399 43 6030 86082 6 6 39 38402 34166 2 7 343330 28796 30396 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_84 : entry 391 399 43 6030 86082 6 6 39 34166 28301 2 7 314799 28796 30396 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_85 : entry 391 399 43 6030 86082 6 6 39 28301 19732 2 7 269704 28796 30396 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_86 : entry 391 399 43 6030 86082 6 6 39 19732 8797 2 7 181010 28796 30396 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_87 : ChainAt 391 399 43 6030 86082 6 6 39 8797 28796 30396 :=
  ChainAt.close (by decide +kernel : min 30396 (Maple.exteriorCost 8797) < 28796)

private theorem chainMini6v39h43n391m399_82 : ChainAt 391 399 43 6030 86082 6 6 39 41229 28796 30396 :=
  ChainAt.cons partMini6v39h43n391m399_82 (ChainAt.cons partMini6v39h43n391m399_83 (ChainAt.cons partMini6v39h43n391m399_84 (ChainAt.cons partMini6v39h43n391m399_85 (ChainAt.cons partMini6v39h43n391m399_86 (chainMini6v39h43n391m399_87)))))

private theorem partMini6v39h43n391m399_88 : entry 391 399 43 6030 86082 6 6 39 43270 41359 2 7 370200 30396 31996 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_89 : entry 391 399 43 6030 86082 6 6 39 41359 38677 2 7 358643 30396 31996 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_90 : entry 391 399 43 6030 86082 6 6 39 38677 34623 2 7 341691 30396 31996 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_91 : entry 391 399 43 6030 86082 6 6 39 34623 28565 2 7 314130 30396 31996 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_92 : entry 391 399 43 6030 86082 6 6 39 28565 20167 2 7 266951 30396 31996 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_93 : entry 391 399 43 6030 86082 6 6 39 20167 9401 2 7 177952 30396 31996 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_94 : ChainAt 391 399 43 6030 86082 6 6 39 9401 30396 31996 :=
  ChainAt.close (by decide +kernel : min 31996 (Maple.exteriorCost 9401) < 30396)

private theorem chainMini6v39h43n391m399_89 : ChainAt 391 399 43 6030 86082 6 6 39 41359 30396 31996 :=
  ChainAt.cons partMini6v39h43n391m399_89 (ChainAt.cons partMini6v39h43n391m399_90 (ChainAt.cons partMini6v39h43n391m399_91 (ChainAt.cons partMini6v39h43n391m399_92 (ChainAt.cons partMini6v39h43n391m399_93 (chainMini6v39h43n391m399_94)))))

private theorem chainMini6v39h43n391m399_80 : ChainAt 391 399 43 6030 86082 6 6 39 43270 28796 31996 :=
  ChainAt.split (mid:=30396) (ChainAt.cons partMini6v39h43n391m399_81 (chainMini6v39h43n391m399_82)) (ChainAt.cons partMini6v39h43n391m399_88 (chainMini6v39h43n391m399_89))

private theorem chainMini6v39h43n391m399_64 : ChainAt 391 399 43 6030 86082 6 6 39 43270 25597 31996 :=
  ChainAt.split (mid:=28796) (chainMini6v39h43n391m399_65) (chainMini6v39h43n391m399_80)

private theorem partMini6v39h43n391m399_95 : entry 391 399 43 6030 86082 6 6 39 45559 43649 1 5 380682 31996 38395 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_98 : entry 391 399 43 6030 86082 6 6 39 43649 42036 2 7 369438 31996 33595 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_99 : entry 391 399 43 6030 86082 6 6 39 42036 39688 2 7 359639 31996 33595 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_100 : entry 391 399 43 6030 86082 6 6 39 39688 36026 2 7 344820 31996 33595 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_101 : entry 391 399 43 6030 86082 6 6 39 36026 30821 2 7 320174 31996 33595 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_102 : entry 391 399 43 6030 86082 6 6 39 30821 23217 2 7 280923 31996 33595 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_103 : entry 391 399 43 6030 86082 6 6 39 23217 13215 2 7 208246 31996 33595 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_104 : ChainAt 391 399 43 6030 86082 6 6 39 13215 31996 33595 :=
  ChainAt.close (by decide +kernel : min 33595 (Maple.exteriorCost 13215) < 31996)

private theorem chainMini6v39h43n391m399_99 : ChainAt 391 399 43 6030 86082 6 6 39 42036 31996 33595 :=
  ChainAt.cons partMini6v39h43n391m399_99 (ChainAt.cons partMini6v39h43n391m399_100 (ChainAt.cons partMini6v39h43n391m399_101 (ChainAt.cons partMini6v39h43n391m399_102 (ChainAt.cons partMini6v39h43n391m399_103 (chainMini6v39h43n391m399_104)))))

private theorem partMini6v39h43n391m399_105 : entry 391 399 43 6030 86082 6 6 39 43649 42343 2 7 366375 33595 35195 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_106 : entry 391 399 43 6030 86082 6 6 39 42343 40358 2 7 358349 33595 35195 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_107 : entry 391 399 43 6030 86082 6 6 39 40358 37583 2 7 345751 33595 35195 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_108 : entry 391 399 43 6030 86082 6 6 39 37583 33400 2 7 327224 33595 35195 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_109 : entry 391 399 43 6030 86082 6 6 39 33400 27143 2 7 296811 33595 35195 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_110 : entry 391 399 43 6030 86082 6 6 39 27143 18495 2 7 243111 33595 35195 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_111 : entry 391 399 43 6030 86082 6 6 39 18495 7407 2 7 125916 33595 35195 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_112 : ChainAt 391 399 43 6030 86082 6 6 39 7407 33595 35195 :=
  ChainAt.close (by decide +kernel : min 35195 (Maple.exteriorCost 7407) < 33595)

private theorem chainMini6v39h43n391m399_106 : ChainAt 391 399 43 6030 86082 6 6 39 42343 33595 35195 :=
  ChainAt.cons partMini6v39h43n391m399_106 (ChainAt.cons partMini6v39h43n391m399_107 (ChainAt.cons partMini6v39h43n391m399_108 (ChainAt.cons partMini6v39h43n391m399_109 (ChainAt.cons partMini6v39h43n391m399_110 (ChainAt.cons partMini6v39h43n391m399_111 (chainMini6v39h43n391m399_112))))))

private theorem chainMini6v39h43n391m399_97 : ChainAt 391 399 43 6030 86082 6 6 39 43649 31996 35195 :=
  ChainAt.split (mid:=33595) (ChainAt.cons partMini6v39h43n391m399_98 (chainMini6v39h43n391m399_99)) (ChainAt.cons partMini6v39h43n391m399_105 (chainMini6v39h43n391m399_106))

private theorem partMini6v39h43n391m399_114 : entry 391 399 43 6030 86082 6 6 39 43649 42012 2 7 363252 35195 36795 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_115 : entry 391 399 43 6030 86082 6 6 39 42012 39647 2 7 353008 35195 36795 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_116 : entry 391 399 43 6030 86082 6 6 39 39647 36368 2 7 337589 35195 36795 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_117 : entry 391 399 43 6030 86082 6 6 39 36368 31609 2 7 314791 35195 36795 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_118 : entry 391 399 43 6030 86082 6 6 39 31609 24476 2 7 277872 35195 36795 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_119 : entry 391 399 43 6030 86082 6 6 39 24476 15024 2 7 208096 35195 36795 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_120 : ChainAt 391 399 43 6030 86082 6 6 39 15024 35195 36795 :=
  ChainAt.close (by decide +kernel : min 36795 (Maple.exteriorCost 15024) < 35195)

private theorem chainMini6v39h43n391m399_115 : ChainAt 391 399 43 6030 86082 6 6 39 42012 35195 36795 :=
  ChainAt.cons partMini6v39h43n391m399_115 (ChainAt.cons partMini6v39h43n391m399_116 (ChainAt.cons partMini6v39h43n391m399_117 (ChainAt.cons partMini6v39h43n391m399_118 (ChainAt.cons partMini6v39h43n391m399_119 (chainMini6v39h43n391m399_120)))))

private theorem partMini6v39h43n391m399_121 : entry 391 399 43 6030 86082 6 6 39 43649 42268 2 7 360067 36795 38395 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_122 : entry 391 399 43 6030 86082 6 6 39 42268 40206 2 7 351314 36795 38395 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_123 : entry 391 399 43 6030 86082 6 6 39 40206 37327 2 7 337767 36795 38395 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_124 : entry 391 399 43 6030 86082 6 6 39 37327 33008 2 7 317748 36795 38395 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_125 : entry 391 399 43 6030 86082 6 6 39 33008 26642 2 7 284661 36795 38395 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_126 : entry 391 399 43 6030 86082 6 6 39 26642 17896 2 7 225418 36795 38395 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_127 : ChainAt 391 399 43 6030 86082 6 6 39 17896 36795 38395 :=
  ChainAt.close (by decide +kernel : min 38395 (Maple.exteriorCost 17896) < 36795)

private theorem chainMini6v39h43n391m399_122 : ChainAt 391 399 43 6030 86082 6 6 39 42268 36795 38395 :=
  ChainAt.cons partMini6v39h43n391m399_122 (ChainAt.cons partMini6v39h43n391m399_123 (ChainAt.cons partMini6v39h43n391m399_124 (ChainAt.cons partMini6v39h43n391m399_125 (ChainAt.cons partMini6v39h43n391m399_126 (chainMini6v39h43n391m399_127)))))

private theorem chainMini6v39h43n391m399_113 : ChainAt 391 399 43 6030 86082 6 6 39 43649 35195 38395 :=
  ChainAt.split (mid:=36795) (ChainAt.cons partMini6v39h43n391m399_114 (chainMini6v39h43n391m399_115)) (ChainAt.cons partMini6v39h43n391m399_121 (chainMini6v39h43n391m399_122))

private theorem chainMini6v39h43n391m399_96 : ChainAt 391 399 43 6030 86082 6 6 39 43649 31996 38395 :=
  ChainAt.split (mid:=35195) (chainMini6v39h43n391m399_97) (chainMini6v39h43n391m399_113)

private theorem chainMini6v39h43n391m399_62 : ChainAt 391 399 43 6030 86082 6 6 39 45559 25597 38395 :=
  ChainAt.split (mid:=31996) (ChainAt.cons partMini6v39h43n391m399_63 (chainMini6v39h43n391m399_64)) (ChainAt.cons partMini6v39h43n391m399_95 (chainMini6v39h43n391m399_96))

private theorem partMini6v39h43n391m399_130 : entry 391 399 43 6030 86082 6 6 39 45559 43692 1 7 368716 38395 41594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_132 : entry 391 399 43 6030 86082 6 6 39 43692 42390 2 7 357090 38395 39994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_133 : entry 391 399 43 6030 86082 6 6 39 42390 40413 2 7 348722 38395 39994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_134 : entry 391 399 43 6030 86082 6 6 39 40413 37637 2 7 335560 38395 39994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_135 : entry 391 399 43 6030 86082 6 6 39 37637 33434 2 7 316014 38395 39994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_136 : entry 391 399 43 6030 86082 6 6 39 33434 26937 2 7 283432 38395 39994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_137 : entry 391 399 43 6030 86082 6 6 39 26937 18177 2 7 221819 38395 39994 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_138 : ChainAt 391 399 43 6030 86082 6 6 39 18177 38395 39994 :=
  ChainAt.close (by decide +kernel : min 39994 (Maple.exteriorCost 18177) < 38395)

private theorem chainMini6v39h43n391m399_133 : ChainAt 391 399 43 6030 86082 6 6 39 42390 38395 39994 :=
  ChainAt.cons partMini6v39h43n391m399_133 (ChainAt.cons partMini6v39h43n391m399_134 (ChainAt.cons partMini6v39h43n391m399_135 (ChainAt.cons partMini6v39h43n391m399_136 (ChainAt.cons partMini6v39h43n391m399_137 (chainMini6v39h43n391m399_138)))))

private theorem partMini6v39h43n391m399_139 : entry 391 399 43 6030 86082 6 6 39 43692 42260 2 7 353779 39994 41594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_140 : entry 391 399 43 6030 86082 6 6 39 42260 40149 2 7 344412 39994 41594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_141 : entry 391 399 43 6030 86082 6 6 39 40149 37208 2 7 330047 39994 41594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_142 : entry 391 399 43 6030 86082 6 6 39 37208 32785 2 7 308740 39994 41594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_143 : entry 391 399 43 6030 86082 6 6 39 32785 26156 2 7 273005 39994 41594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_144 : entry 391 399 43 6030 86082 6 6 39 26156 17337 2 7 205302 39994 41594 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_145 : ChainAt 391 399 43 6030 86082 6 6 39 17337 39994 41594 :=
  ChainAt.close (by decide +kernel : min 41594 (Maple.exteriorCost 17337) < 39994)

private theorem chainMini6v39h43n391m399_140 : ChainAt 391 399 43 6030 86082 6 6 39 42260 39994 41594 :=
  ChainAt.cons partMini6v39h43n391m399_140 (ChainAt.cons partMini6v39h43n391m399_141 (ChainAt.cons partMini6v39h43n391m399_142 (ChainAt.cons partMini6v39h43n391m399_143 (ChainAt.cons partMini6v39h43n391m399_144 (chainMini6v39h43n391m399_145)))))

private theorem chainMini6v39h43n391m399_131 : ChainAt 391 399 43 6030 86082 6 6 39 43692 38395 41594 :=
  ChainAt.split (mid:=39994) (ChainAt.cons partMini6v39h43n391m399_132 (chainMini6v39h43n391m399_133)) (ChainAt.cons partMini6v39h43n391m399_139 (chainMini6v39h43n391m399_140))

private theorem partMini6v39h43n391m399_146 : entry 391 399 43 6030 86082 6 6 39 45559 43759 1 7 362384 41594 44794 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_148 : entry 391 399 43 6030 86082 6 6 39 43759 42556 2 7 350834 41594 43194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_149 : entry 391 399 43 6030 86082 6 6 39 42556 40713 2 7 342865 41594 43194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_150 : entry 391 399 43 6030 86082 6 6 39 40713 38064 2 7 330225 41594 43194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_151 : entry 391 399 43 6030 86082 6 6 39 38064 34045 2 7 311008 41594 43194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_152 : entry 391 399 43 6030 86082 6 6 39 34045 28158 2 7 278856 41594 43194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_153 : entry 391 399 43 6030 86082 6 6 39 28158 19974 2 7 221490 41594 43194 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_154 : ChainAt 391 399 43 6030 86082 6 6 39 19974 41594 43194 :=
  ChainAt.close (by decide +kernel : min 43194 (Maple.exteriorCost 19974) < 41594)

private theorem chainMini6v39h43n391m399_149 : ChainAt 391 399 43 6030 86082 6 6 39 42556 41594 43194 :=
  ChainAt.cons partMini6v39h43n391m399_149 (ChainAt.cons partMini6v39h43n391m399_150 (ChainAt.cons partMini6v39h43n391m399_151 (ChainAt.cons partMini6v39h43n391m399_152 (ChainAt.cons partMini6v39h43n391m399_153 (chainMini6v39h43n391m399_154)))))

private theorem partMini6v39h43n391m399_155 : entry 391 399 43 6030 86082 6 6 39 43759 42664 2 7 347383 43194 44794 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_156 : entry 391 399 43 6030 86082 6 6 39 42664 40928 2 7 340014 43194 44794 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_157 : entry 391 399 43 6030 86082 6 6 39 40928 38432 2 7 327935 43194 44794 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_158 : entry 391 399 43 6030 86082 6 6 39 38432 34565 2 7 309598 43194 44794 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_159 : entry 391 399 43 6030 86082 6 6 39 34565 28837 2 7 278342 43194 44794 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_160 : entry 391 399 43 6030 86082 6 6 39 28837 20885 2 7 222101 43194 44794 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_161 : ChainAt 391 399 43 6030 86082 6 6 39 20885 43194 44794 :=
  ChainAt.close (by decide +kernel : min 44794 (Maple.exteriorCost 20885) < 43194)

private theorem chainMini6v39h43n391m399_156 : ChainAt 391 399 43 6030 86082 6 6 39 42664 43194 44794 :=
  ChainAt.cons partMini6v39h43n391m399_156 (ChainAt.cons partMini6v39h43n391m399_157 (ChainAt.cons partMini6v39h43n391m399_158 (ChainAt.cons partMini6v39h43n391m399_159 (ChainAt.cons partMini6v39h43n391m399_160 (chainMini6v39h43n391m399_161)))))

private theorem chainMini6v39h43n391m399_147 : ChainAt 391 399 43 6030 86082 6 6 39 43759 41594 44794 :=
  ChainAt.split (mid:=43194) (ChainAt.cons partMini6v39h43n391m399_148 (chainMini6v39h43n391m399_149)) (ChainAt.cons partMini6v39h43n391m399_155 (chainMini6v39h43n391m399_156))

private theorem chainMini6v39h43n391m399_129 : ChainAt 391 399 43 6030 86082 6 6 39 45559 38395 44794 :=
  ChainAt.split (mid:=41594) (ChainAt.cons partMini6v39h43n391m399_130 (chainMini6v39h43n391m399_131)) (ChainAt.cons partMini6v39h43n391m399_146 (chainMini6v39h43n391m399_147))

private theorem partMini6v39h43n391m399_164 : entry 391 399 43 6030 86082 6 6 39 45559 43822 1 7 355788 44794 46394 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_165 : entry 391 399 43 6030 86082 6 6 39 43822 42573 2 7 344281 44794 46394 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_166 : entry 391 399 43 6030 86082 6 6 39 42573 41078 2 7 335723 44794 46394 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_167 : entry 391 399 43 6030 86082 6 6 39 41078 38868 2 7 325131 44794 46394 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_168 : entry 391 399 43 6030 86082 6 6 39 38868 35347 2 7 308687 44794 46394 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_169 : entry 391 399 43 6030 86082 6 6 39 35347 29999 2 7 280091 44794 46394 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_170 : entry 391 399 43 6030 86082 6 6 39 29999 22573 2 7 228169 44794 46394 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_171 : entry 391 399 43 6030 86082 6 6 39 22573 12252 2 7 100191 44794 46394 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_172 : ChainAt 391 399 43 6030 86082 6 6 39 12252 44794 46394 :=
  ChainAt.close (by decide +kernel : min 46394 (Maple.exteriorCost 12252) < 44794)

private theorem chainMini6v39h43n391m399_166 : ChainAt 391 399 43 6030 86082 6 6 39 42573 44794 46394 :=
  ChainAt.cons partMini6v39h43n391m399_166 (ChainAt.cons partMini6v39h43n391m399_167 (ChainAt.cons partMini6v39h43n391m399_168 (ChainAt.cons partMini6v39h43n391m399_169 (ChainAt.cons partMini6v39h43n391m399_170 (ChainAt.cons partMini6v39h43n391m399_171 (chainMini6v39h43n391m399_172))))))

private theorem partMini6v39h43n391m399_173 : entry 391 399 43 6030 86082 6 6 39 45559 43916 1 7 352384 46394 47994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_174 : entry 391 399 43 6030 86082 6 6 39 43916 42855 2 7 341325 46394 47994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_175 : entry 391 399 43 6030 86082 6 6 39 42855 41177 2 7 333954 46394 47994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_176 : entry 391 399 43 6030 86082 6 6 39 41177 38753 2 7 321891 46394 47994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_177 : entry 391 399 43 6030 86082 6 6 39 38753 34976 2 7 303454 46394 47994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_178 : entry 391 399 43 6030 86082 6 6 39 34976 29395 2 7 271693 46394 47994 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_179 : entry 391 399 43 6030 86082 6 6 39 29395 21682 2 7 213876 46394 47994 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_180 : ChainAt 391 399 43 6030 86082 6 6 39 21682 46394 47994 :=
  ChainAt.close (by decide +kernel : min 47994 (Maple.exteriorCost 21682) < 46394)

private theorem chainMini6v39h43n391m399_175 : ChainAt 391 399 43 6030 86082 6 6 39 42855 46394 47994 :=
  ChainAt.cons partMini6v39h43n391m399_175 (ChainAt.cons partMini6v39h43n391m399_176 (ChainAt.cons partMini6v39h43n391m399_177 (ChainAt.cons partMini6v39h43n391m399_178 (ChainAt.cons partMini6v39h43n391m399_179 (chainMini6v39h43n391m399_180)))))

private theorem chainMini6v39h43n391m399_163 : ChainAt 391 399 43 6030 86082 6 6 39 45559 44794 47994 :=
  ChainAt.split (mid:=46394) (ChainAt.cons partMini6v39h43n391m399_164 (ChainAt.cons partMini6v39h43n391m399_165 (chainMini6v39h43n391m399_166))) (ChainAt.cons partMini6v39h43n391m399_173 (ChainAt.cons partMini6v39h43n391m399_174 (chainMini6v39h43n391m399_175)))

private theorem partMini6v39h43n391m399_182 : entry 391 399 43 6030 86082 6 6 39 45559 43901 1 7 348904 47994 49594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_183 : entry 391 399 43 6030 86082 6 6 39 43901 42917 2 7 337544 47994 49594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_184 : entry 391 399 43 6030 86082 6 6 39 42917 41344 2 7 330584 47994 49594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_185 : entry 391 399 43 6030 86082 6 6 39 41344 39039 2 7 319081 47994 49594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_186 : entry 391 399 43 6030 86082 6 6 39 39039 35368 2 7 301271 47994 49594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_187 : entry 391 399 43 6030 86082 6 6 39 35368 29947 2 7 269932 47994 49594 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_188 : entry 391 399 43 6030 86082 6 6 39 29947 22357 2 7 212894 47994 49594 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_189 : ChainAt 391 399 43 6030 86082 6 6 39 22357 47994 49594 :=
  ChainAt.close (by decide +kernel : min 49594 (Maple.exteriorCost 22357) < 47994)

private theorem chainMini6v39h43n391m399_184 : ChainAt 391 399 43 6030 86082 6 6 39 42917 47994 49594 :=
  ChainAt.cons partMini6v39h43n391m399_184 (ChainAt.cons partMini6v39h43n391m399_185 (ChainAt.cons partMini6v39h43n391m399_186 (ChainAt.cons partMini6v39h43n391m399_187 (ChainAt.cons partMini6v39h43n391m399_188 (chainMini6v39h43n391m399_189)))))

private theorem partMini6v39h43n391m399_190 : entry 391 399 43 6030 86082 6 6 39 45559 44014 1 7 345345 49594 51194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_191 : entry 391 399 43 6030 86082 6 6 39 44014 42944 2 7 334580 49594 51194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_192 : entry 391 399 43 6030 86082 6 6 39 42944 41614 2 7 326877 49594 51194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_193 : entry 391 399 43 6030 86082 6 6 39 41614 39585 2 7 316988 49594 51194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_194 : entry 391 399 43 6030 86082 6 6 39 39585 36333 2 7 301145 49594 51194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_195 : entry 391 399 43 6030 86082 6 6 39 36333 31422 2 7 273391 49594 51194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_196 : entry 391 399 43 6030 86082 6 6 39 31422 24426 2 7 223104 49594 51194 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_197 : entry 391 399 43 6030 86082 6 6 39 24426 14104 2 7 84163 49594 51194 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_198 : ChainAt 391 399 43 6030 86082 6 6 39 14104 49594 51194 :=
  ChainAt.close (by decide +kernel : min 51194 (Maple.exteriorCost 14104) < 49594)

private theorem chainMini6v39h43n391m399_192 : ChainAt 391 399 43 6030 86082 6 6 39 42944 49594 51194 :=
  ChainAt.cons partMini6v39h43n391m399_192 (ChainAt.cons partMini6v39h43n391m399_193 (ChainAt.cons partMini6v39h43n391m399_194 (ChainAt.cons partMini6v39h43n391m399_195 (ChainAt.cons partMini6v39h43n391m399_196 (ChainAt.cons partMini6v39h43n391m399_197 (chainMini6v39h43n391m399_198))))))

private theorem chainMini6v39h43n391m399_181 : ChainAt 391 399 43 6030 86082 6 6 39 45559 47994 51194 :=
  ChainAt.split (mid:=49594) (ChainAt.cons partMini6v39h43n391m399_182 (ChainAt.cons partMini6v39h43n391m399_183 (chainMini6v39h43n391m399_184))) (ChainAt.cons partMini6v39h43n391m399_190 (ChainAt.cons partMini6v39h43n391m399_191 (chainMini6v39h43n391m399_192)))

private theorem chainMini6v39h43n391m399_162 : ChainAt 391 399 43 6030 86082 6 6 39 45559 44794 51194 :=
  ChainAt.split (mid:=47994) (chainMini6v39h43n391m399_163) (chainMini6v39h43n391m399_181)

private theorem chainMini6v39h43n391m399_128 : ChainAt 391 399 43 6030 86082 6 6 39 45559 38395 51194 :=
  ChainAt.split (mid:=44794) (chainMini6v39h43n391m399_129) (chainMini6v39h43n391m399_162)

private theorem chainMini6v39h43n391m399_61 : ChainAt 391 399 43 6030 86082 6 6 39 45559 25597 51194 :=
  ChainAt.split (mid:=38395) (chainMini6v39h43n391m399_62) (chainMini6v39h43n391m399_128)

private theorem chainMini6v39h43n391m399_6 : ChainAt 391 399 43 6030 86082 6 6 39 45559 0 51194 :=
  ChainAt.split (mid:=25597) (ChainAt.cons partMini6v39h43n391m399_7 (chainMini6v39h43n391m399_8)) (chainMini6v39h43n391m399_61)

private theorem partMini6v39h43n391m399_199 : entry 391 399 43 6030 86082 6 6 39 48573 46188 1 5 361977 51194 1000000 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_204 : entry 391 399 43 6030 86082 6 6 39 46188 44234 1 7 346050 51194 54062 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_205 : entry 391 399 43 6030 86082 6 6 39 44234 43836 2 7 332321 51194 54062 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_206 : entry 391 399 43 6030 86082 6 6 39 43836 43256 2 7 329441 51194 54062 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_207 : entry 391 399 43 6030 86082 6 6 39 43256 42533 2 7 325188 51194 54062 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_208 : entry 391 399 43 6030 86082 6 6 39 42533 41285 2 7 319792 51194 54062 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_209 : entry 391 399 43 6030 86082 6 6 39 41285 39345 2 7 310210 51194 54062 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_210 : entry 391 399 43 6030 86082 6 6 39 39345 36529 2 7 294555 51194 54062 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_211 : entry 391 399 43 6030 86082 6 6 39 36529 32148 2 7 269816 51194 54062 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_212 : entry 391 399 43 6030 86082 6 6 39 32148 25709 2 7 224307 51194 54062 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_213 : entry 391 399 43 6030 86082 6 6 39 25709 16248 2 7 109925 51194 54062 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_214 : ChainAt 391 399 43 6030 86082 6 6 39 16248 51194 54062 :=
  ChainAt.close (by decide +kernel : min 54062 (Maple.exteriorCost 16248) < 51194)

private theorem chainMini6v39h43n391m399_207 : ChainAt 391 399 43 6030 86082 6 6 39 43256 51194 54062 :=
  ChainAt.cons partMini6v39h43n391m399_207 (ChainAt.cons partMini6v39h43n391m399_208 (ChainAt.cons partMini6v39h43n391m399_209 (ChainAt.cons partMini6v39h43n391m399_210 (ChainAt.cons partMini6v39h43n391m399_211 (ChainAt.cons partMini6v39h43n391m399_212 (ChainAt.cons partMini6v39h43n391m399_213 (chainMini6v39h43n391m399_214)))))))

private theorem partMini6v39h43n391m399_215 : entry 391 399 43 6030 86082 6 6 39 46188 44292 1 7 339444 54062 56931 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_216 : entry 391 399 43 6030 86082 6 6 39 44292 43953 1 6 325663 54062 56931 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_217 : entry 391 399 43 6030 86082 6 6 39 43953 43289 2 7 323123 54062 56931 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_218 : entry 391 399 43 6030 86082 6 6 39 43289 42440 2 7 318078 54062 56931 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_219 : entry 391 399 43 6030 86082 6 6 39 42440 41046 2 7 311481 54062 56931 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_220 : entry 391 399 43 6030 86082 6 6 39 41046 38934 2 7 300260 54062 56931 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_221 : entry 391 399 43 6030 86082 6 6 39 38934 35542 2 6 282196 54062 56931 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_222 : entry 391 399 43 6030 86082 6 6 39 35542 30420 2 7 249664 54062 56931 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_223 : entry 391 399 43 6030 86082 6 6 39 30420 23075 2 7 185766 54062 56931 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_224 : ChainAt 391 399 43 6030 86082 6 6 39 23075 54062 56931 :=
  ChainAt.close (by decide +kernel : min 56931 (Maple.exteriorCost 23075) < 54062)

private theorem chainMini6v39h43n391m399_218 : ChainAt 391 399 43 6030 86082 6 6 39 43289 54062 56931 :=
  ChainAt.cons partMini6v39h43n391m399_218 (ChainAt.cons partMini6v39h43n391m399_219 (ChainAt.cons partMini6v39h43n391m399_220 (ChainAt.cons partMini6v39h43n391m399_221 (ChainAt.cons partMini6v39h43n391m399_222 (ChainAt.cons partMini6v39h43n391m399_223 (chainMini6v39h43n391m399_224))))))

private theorem chainMini6v39h43n391m399_203 : ChainAt 391 399 43 6030 86082 6 6 39 46188 51194 56931 :=
  ChainAt.split (mid:=54062) (ChainAt.cons partMini6v39h43n391m399_204 (ChainAt.cons partMini6v39h43n391m399_205 (ChainAt.cons partMini6v39h43n391m399_206 (chainMini6v39h43n391m399_207)))) (ChainAt.cons partMini6v39h43n391m399_215 (ChainAt.cons partMini6v39h43n391m399_216 (ChainAt.cons partMini6v39h43n391m399_217 (chainMini6v39h43n391m399_218))))

private theorem partMini6v39h43n391m399_226 : entry 391 399 43 6030 86082 6 6 39 46188 44366 1 7 332536 56931 59799 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_227 : entry 391 399 43 6030 86082 6 6 39 44366 44029 1 6 318806 56931 59799 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_228 : entry 391 399 43 6030 86082 6 6 39 44029 43564 2 7 316186 56931 59799 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_229 : entry 391 399 43 6030 86082 6 6 39 43564 42659 2 7 312526 56931 59799 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_230 : entry 391 399 43 6030 86082 6 6 39 42659 41487 2 6 305245 56931 59799 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_231 : entry 391 399 43 6030 86082 6 6 39 41487 39558 2 6 295483 56931 59799 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_232 : entry 391 399 43 6030 86082 6 6 39 39558 36395 2 6 278465 56931 59799 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_233 : entry 391 399 43 6030 86082 6 6 39 36395 31550 2 7 247239 56931 59799 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_234 : entry 391 399 43 6030 86082 6 6 39 31550 24444 2 7 185082 56931 59799 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_235 : ChainAt 391 399 43 6030 86082 6 6 39 24444 56931 59799 :=
  ChainAt.close (by decide +kernel : min 59799 (Maple.exteriorCost 24444) < 56931)

private theorem chainMini6v39h43n391m399_229 : ChainAt 391 399 43 6030 86082 6 6 39 43564 56931 59799 :=
  ChainAt.cons partMini6v39h43n391m399_229 (ChainAt.cons partMini6v39h43n391m399_230 (ChainAt.cons partMini6v39h43n391m399_231 (ChainAt.cons partMini6v39h43n391m399_232 (ChainAt.cons partMini6v39h43n391m399_233 (ChainAt.cons partMini6v39h43n391m399_234 (chainMini6v39h43n391m399_235))))))

private theorem partMini6v39h43n391m399_236 : entry 391 399 43 6030 86082 6 6 39 46188 44435 1 5 325297 59799 62668 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_237 : entry 391 399 43 6030 86082 6 6 39 44435 43962 1 6 311564 59799 62668 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_238 : entry 391 399 43 6030 86082 6 6 39 43962 43272 2 6 307727 59799 62668 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_239 : entry 391 399 43 6030 86082 6 6 39 43272 42028 2 6 302018 59799 62668 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_240 : entry 391 399 43 6030 86082 6 6 39 42028 40017 2 6 291366 59799 62668 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_241 : entry 391 399 43 6030 86082 6 6 39 40017 36821 2 6 273005 59799 62668 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_242 : entry 391 399 43 6030 86082 6 6 39 36821 31968 2 7 239944 59799 62668 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_243 : entry 391 399 43 6030 86082 6 6 39 31968 24980 2 7 171991 59799 62668 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_244 : ChainAt 391 399 43 6030 86082 6 6 39 24980 59799 62668 :=
  ChainAt.close (by decide +kernel : min 62668 (Maple.exteriorCost 24980) < 59799)

private theorem chainMini6v39h43n391m399_239 : ChainAt 391 399 43 6030 86082 6 6 39 43272 59799 62668 :=
  ChainAt.cons partMini6v39h43n391m399_239 (ChainAt.cons partMini6v39h43n391m399_240 (ChainAt.cons partMini6v39h43n391m399_241 (ChainAt.cons partMini6v39h43n391m399_242 (ChainAt.cons partMini6v39h43n391m399_243 (chainMini6v39h43n391m399_244)))))

private theorem chainMini6v39h43n391m399_225 : ChainAt 391 399 43 6030 86082 6 6 39 46188 56931 62668 :=
  ChainAt.split (mid:=59799) (ChainAt.cons partMini6v39h43n391m399_226 (ChainAt.cons partMini6v39h43n391m399_227 (ChainAt.cons partMini6v39h43n391m399_228 (chainMini6v39h43n391m399_229)))) (ChainAt.cons partMini6v39h43n391m399_236 (ChainAt.cons partMini6v39h43n391m399_237 (ChainAt.cons partMini6v39h43n391m399_238 (chainMini6v39h43n391m399_239))))

private theorem chainMini6v39h43n391m399_202 : ChainAt 391 399 43 6030 86082 6 6 39 46188 51194 62668 :=
  ChainAt.split (mid:=56931) (chainMini6v39h43n391m399_203) (chainMini6v39h43n391m399_225)

private theorem partMini6v39h43n391m399_247 : entry 391 399 43 6030 86082 6 6 39 46188 44320 1 6 317683 62668 65536 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_248 : entry 391 399 43 6030 86082 6 6 39 44320 43544 2 6 302374 62668 65536 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_249 : entry 391 399 43 6030 86082 6 6 39 43544 42421 2 6 295714 62668 65536 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_250 : entry 391 399 43 6030 86082 6 6 39 42421 40578 2 6 285719 62668 65536 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_251 : entry 391 399 43 6030 86082 6 6 39 40578 37592 2 6 268248 62668 65536 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_252 : entry 391 399 43 6030 86082 6 6 39 37592 32939 2 7 236177 62668 65536 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_253 : entry 391 399 43 6030 86082 6 6 39 32939 26155 2 7 167724 62668 65536 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_254 : ChainAt 391 399 43 6030 86082 6 6 39 26155 62668 65536 :=
  ChainAt.close (by decide +kernel : min 65536 (Maple.exteriorCost 26155) < 62668)

private theorem chainMini6v39h43n391m399_250 : ChainAt 391 399 43 6030 86082 6 6 39 42421 62668 65536 :=
  ChainAt.cons partMini6v39h43n391m399_250 (ChainAt.cons partMini6v39h43n391m399_251 (ChainAt.cons partMini6v39h43n391m399_252 (ChainAt.cons partMini6v39h43n391m399_253 (chainMini6v39h43n391m399_254))))

private theorem partMini6v39h43n391m399_255 : entry 391 399 43 6030 86082 6 6 39 46188 44185 1 6 309650 65536 68405 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_256 : entry 391 399 43 6030 86082 6 6 39 44185 42988 2 6 292394 65536 68405 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_257 : entry 391 399 43 6030 86082 6 6 39 42988 41048 2 6 281415 65536 68405 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_258 : entry 391 399 43 6030 86082 6 6 39 41048 37947 2 6 262300 65536 68405 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_259 : entry 391 399 43 6030 86082 6 6 39 37947 33166 2 7 227019 65536 68405 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_260 : entry 391 399 43 6030 86082 6 6 39 33166 26160 2 7 145597 65536 68405 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_261 : ChainAt 391 399 43 6030 86082 6 6 39 26160 65536 68405 :=
  ChainAt.close (by decide +kernel : min 68405 (Maple.exteriorCost 26160) < 65536)

private theorem chainMini6v39h43n391m399_258 : ChainAt 391 399 43 6030 86082 6 6 39 41048 65536 68405 :=
  ChainAt.cons partMini6v39h43n391m399_258 (ChainAt.cons partMini6v39h43n391m399_259 (ChainAt.cons partMini6v39h43n391m399_260 (chainMini6v39h43n391m399_261)))

private theorem chainMini6v39h43n391m399_246 : ChainAt 391 399 43 6030 86082 6 6 39 46188 62668 68405 :=
  ChainAt.split (mid:=65536) (ChainAt.cons partMini6v39h43n391m399_247 (ChainAt.cons partMini6v39h43n391m399_248 (ChainAt.cons partMini6v39h43n391m399_249 (chainMini6v39h43n391m399_250)))) (ChainAt.cons partMini6v39h43n391m399_255 (ChainAt.cons partMini6v39h43n391m399_256 (ChainAt.cons partMini6v39h43n391m399_257 (chainMini6v39h43n391m399_258))))

private theorem partMini6v39h43n391m399_262 : entry 391 399 43 6030 86082 6 6 39 46188 44157 1 6 301133 68405 74142 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_264 : entry 391 399 43 6030 86082 6 6 39 44157 42719 2 6 282683 68405 71273 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_265 : entry 391 399 43 6030 86082 6 6 39 42719 40432 2 7 268578 68405 71273 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_266 : entry 391 399 43 6030 86082 6 6 39 40432 36906 2 7 243778 68405 71273 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_267 : entry 391 399 43 6030 86082 6 6 39 36906 31506 2 7 196211 68405 71273 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_268 : ChainAt 391 399 43 6030 86082 6 6 39 31506 68405 71273 :=
  ChainAt.close (by decide +kernel : min 71273 (Maple.exteriorCost 31506) < 68405)

private theorem chainMini6v39h43n391m399_266 : ChainAt 391 399 43 6030 86082 6 6 39 40432 68405 71273 :=
  ChainAt.cons partMini6v39h43n391m399_266 (ChainAt.cons partMini6v39h43n391m399_267 (chainMini6v39h43n391m399_268))

private theorem partMini6v39h43n391m399_269 : entry 391 399 43 6030 86082 6 6 39 44157 42336 2 7 272501 71273 74142 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_270 : entry 391 399 43 6030 86082 6 6 39 42336 39300 2 7 253151 71273 74142 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_271 : entry 391 399 43 6030 86082 6 6 39 39300 34738 2 7 215085 71273 74142 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_272 : entry 391 399 43 6030 86082 6 6 39 34738 27156 2 7 113154 71273 74142 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_273 : ChainAt 391 399 43 6030 86082 6 6 39 27156 71273 74142 :=
  ChainAt.close (by decide +kernel : min 74142 (Maple.exteriorCost 27156) < 71273)

private theorem chainMini6v39h43n391m399_271 : ChainAt 391 399 43 6030 86082 6 6 39 39300 71273 74142 :=
  ChainAt.cons partMini6v39h43n391m399_271 (ChainAt.cons partMini6v39h43n391m399_272 (chainMini6v39h43n391m399_273))

private theorem chainMini6v39h43n391m399_263 : ChainAt 391 399 43 6030 86082 6 6 39 44157 68405 74142 :=
  ChainAt.split (mid:=71273) (ChainAt.cons partMini6v39h43n391m399_264 (ChainAt.cons partMini6v39h43n391m399_265 (chainMini6v39h43n391m399_266))) (ChainAt.cons partMini6v39h43n391m399_269 (ChainAt.cons partMini6v39h43n391m399_270 (chainMini6v39h43n391m399_271)))

private theorem chainMini6v39h43n391m399_245 : ChainAt 391 399 43 6030 86082 6 6 39 46188 62668 74142 :=
  ChainAt.split (mid:=68405) (chainMini6v39h43n391m399_246) (ChainAt.cons partMini6v39h43n391m399_262 (chainMini6v39h43n391m399_263))

private theorem chainMini6v39h43n391m399_201 : ChainAt 391 399 43 6030 86082 6 6 39 46188 51194 74142 :=
  ChainAt.split (mid:=62668) (chainMini6v39h43n391m399_202) (chainMini6v39h43n391m399_245)

private theorem partMini6v39h43n391m399_274 : entry 391 399 43 6030 86082 6 6 39 46188 44255 1 7 282330 74142 1000000 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_278 : entry 391 399 43 6030 86082 6 6 39 44255 42074 2 7 262498 74142 76476 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_279 : entry 391 399 43 6030 86082 6 6 39 42074 38608 2 7 237192 74142 76476 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_280 : entry 391 399 43 6030 86082 6 6 39 38608 33258 2 7 185389 74142 76476 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_281 : ChainAt 391 399 43 6030 86082 6 6 39 33258 74142 76476 :=
  ChainAt.close (by decide +kernel : min 76476 (Maple.exteriorCost 33258) < 74142)

private theorem chainMini6v39h43n391m399_280 : ChainAt 391 399 43 6030 86082 6 6 39 38608 74142 76476 :=
  ChainAt.cons partMini6v39h43n391m399_280 (chainMini6v39h43n391m399_281)

private theorem partMini6v39h43n391m399_282 : entry 391 399 43 6030 86082 6 6 39 44255 41722 2 7 252775 76476 78811 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_283 : entry 391 399 43 6030 86082 6 6 39 41722 37745 2 7 220468 76476 78811 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_284 : entry 391 399 43 6030 86082 6 6 39 37745 31581 2 7 142073 76476 78811 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_285 : ChainAt 391 399 43 6030 86082 6 6 39 31581 76476 78811 :=
  ChainAt.close (by decide +kernel : min 78811 (Maple.exteriorCost 31581) < 76476)

private theorem chainMini6v39h43n391m399_284 : ChainAt 391 399 43 6030 86082 6 6 39 37745 76476 78811 :=
  ChainAt.cons partMini6v39h43n391m399_284 (chainMini6v39h43n391m399_285)

private theorem chainMini6v39h43n391m399_277 : ChainAt 391 399 43 6030 86082 6 6 39 44255 74142 78811 :=
  ChainAt.split (mid:=76476) (ChainAt.cons partMini6v39h43n391m399_278 (ChainAt.cons partMini6v39h43n391m399_279 (chainMini6v39h43n391m399_280))) (ChainAt.cons partMini6v39h43n391m399_282 (ChainAt.cons partMini6v39h43n391m399_283 (chainMini6v39h43n391m399_284)))

private theorem partMini6v39h43n391m399_286 : entry 391 399 43 6030 86082 6 6 39 44255 42151 2 7 242174 78811 83480 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_287 : entry 391 399 43 6030 86082 6 6 39 42151 38880 2 7 213268 78811 83480 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_288 : entry 391 399 43 6030 86082 6 6 39 38880 33116 2 7 146248 78811 83480 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_289 : ChainAt 391 399 43 6030 86082 6 6 39 33116 78811 83480 :=
  ChainAt.close (by decide +kernel : min 83480 (Maple.exteriorCost 33116) < 78811)

private theorem chainMini6v39h43n391m399_276 : ChainAt 391 399 43 6030 86082 6 6 39 44255 74142 83480 :=
  ChainAt.split (mid:=78811) (chainMini6v39h43n391m399_277) (ChainAt.cons partMini6v39h43n391m399_286 (ChainAt.cons partMini6v39h43n391m399_287 (ChainAt.cons partMini6v39h43n391m399_288 (chainMini6v39h43n391m399_289))))

private theorem partMini6v39h43n391m399_290 : entry 391 399 43 6030 86082 6 6 39 44255 41677 1 7 217309 83480 1000000 = true := by
  decide +kernel

private theorem partMini6v39h43n391m399_291 : entry 391 399 43 6030 86082 6 6 39 41677 36662 2 7 168771 83480 1000000 = true := by
  decide +kernel

private theorem chainMini6v39h43n391m399_292 : ChainAt 391 399 43 6030 86082 6 6 39 36662 83480 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 36662) < 83480)

private theorem chainMini6v39h43n391m399_275 : ChainAt 391 399 43 6030 86082 6 6 39 44255 74142 1000000 :=
  ChainAt.split (mid:=83480) (chainMini6v39h43n391m399_276) (ChainAt.cons partMini6v39h43n391m399_290 (ChainAt.cons partMini6v39h43n391m399_291 (chainMini6v39h43n391m399_292)))

private theorem chainMini6v39h43n391m399_200 : ChainAt 391 399 43 6030 86082 6 6 39 46188 51194 1000000 :=
  ChainAt.split (mid:=74142) (chainMini6v39h43n391m399_201) (ChainAt.cons partMini6v39h43n391m399_274 (chainMini6v39h43n391m399_275))

private theorem chainMini6v39h43n391m399_4 : ChainAt 391 399 43 6030 86082 6 6 39 48573 0 1000000 :=
  ChainAt.split (mid:=51194) (ChainAt.cons partMini6v39h43n391m399_5 (chainMini6v39h43n391m399_6)) (ChainAt.cons partMini6v39h43n391m399_199 (chainMini6v39h43n391m399_200))

theorem coverMini6v39h43n391m399 : Covers 391 399 43 6030 86082 6 6 39 :=
  ChainAt.cons partMini6v39h43n391m399_0 (ChainAt.cons partMini6v39h43n391m399_1 (ChainAt.cons partMini6v39h43n391m399_2 (ChainAt.cons partMini6v39h43n391m399_3 (chainMini6v39h43n391m399_4))))

private theorem gainMini6v39h43n391m399 : WorstPoint.Gram.checkGain false 6 5331 391 9 = true := by
  decide +kernel

private theorem tollMini6v39h43n391m399 : PairRay.CrestPrime.toll 391 399 6 399 ≤ 6030*391 := by
  decide +kernel

theorem rangeMini6v39h43n391m399 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 391 ≤ n) (hM : n ≤ 399)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 39 ≤ B.card) (hB : B.card ≤ 43) :
    F.card ≤ szabo n :=
  finish (N:=391) (M:=399) (k:=6) (H:=6) (p:=6030) (L:=86082) (m:=43) (v:=39) (P:=5331)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini6v39h43n391m399 (by decide) gainMini6v39h43n391m399
    (by decide) (by decide) coverMini6v39h43n391m399

end Conjectures.Erdos272.ShortBound.Skerry
