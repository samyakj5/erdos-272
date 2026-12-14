module

public import Conjectures.Erdos272.BayMiniTree

/-! A short witness of size 6 and an avoider of size at least 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Bay
set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

private theorem partMini6_0 : entry 6 6 23 254000 123272 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini6_1 : entry 6 6 23 123272 61122 1 2 704703 0 1000000 = true := by
  decide +kernel

private theorem partMini6_2 : entry 6 6 23 61122 42976 1 3 496958 0 1000000 = true := by
  decide +kernel

private theorem partMini6_3 : entry 6 6 23 42976 36777 1 3 417114 0 1000000 = true := by
  decide +kernel

private theorem partMini6_4 : entry 6 6 23 36777 34478 1 4 386047 0 1000000 = true := by
  decide +kernel

private theorem partMini6_6 : entry 6 6 23 34478 32037 1 4 373866 0 35757 = true := by
  decide +kernel

private theorem partMini6_9 : entry 6 6 23 32037 30154 1 4 360478 0 8939 = true := by
  decide +kernel

private theorem partMini6_11 : entry 6 6 23 30154 28346 2 4 349799 0 4469 = true := by
  decide +kernel

private theorem partMini6_12 : entry 6 6 23 28346 25235 2 4 339226 0 4469 = true := by
  decide +kernel

private theorem partMini6_13 : entry 6 6 23 25235 19630 2 4 320211 0 4469 = true := by
  decide +kernel

private theorem partMini6_14 : entry 6 6 23 19630 9590 2 4 282715 0 4469 = true := by
  decide +kernel

private theorem partMini6_15 : entry 6 6 23 9590 0 2 4 198358 0 4469 = true := by
  decide +kernel

private theorem chainMini6_13 : ChainAt 6 6 23 25235 0 4469 :=
  ChainAt.cons partMini6_13 (ChainAt.cons partMini6_14 (ChainAt.endAt partMini6_15))

private theorem partMini6_17 : entry 6 6 23 30154 27590 2 4 341182 4469 6704 = true := by
  decide +kernel

private theorem partMini6_18 : entry 6 6 23 27590 23306 2 4 325469 4469 6704 = true := by
  decide +kernel

private theorem partMini6_19 : entry 6 6 23 23306 15398 2 4 297324 4469 6704 = true := by
  decide +kernel

private theorem partMini6_20 : entry 6 6 23 15398 2429 2 4 236478 4469 6704 = true := by
  decide +kernel

private theorem partMini6_21 : entry 6 6 23 2429 0 2 5 35218 4469 6704 = true := by
  decide +kernel

private theorem chainMini6_18 : ChainAt 6 6 23 27590 4469 6704 :=
  ChainAt.cons partMini6_18 (ChainAt.cons partMini6_19 (ChainAt.cons partMini6_20 (ChainAt.endAt partMini6_21)))

private theorem partMini6_22 : entry 6 6 23 30154 27752 2 4 336699 6704 8939 = true := by
  decide +kernel

private theorem partMini6_23 : entry 6 6 23 27752 23441 2 4 321686 6704 8939 = true := by
  decide +kernel

private theorem partMini6_24 : entry 6 6 23 23441 15807 2 4 292755 6704 8939 = true := by
  decide +kernel

private theorem partMini6_25 : entry 6 6 23 15807 3200 2 4 232509 6704 8939 = true := by
  decide +kernel

private theorem chainMini6_26 : ChainAt 6 6 23 3200 6704 8939 :=
  ChainAt.close (by decide +kernel : min 8939 (Maple.exteriorCost 3200) < 6704)

private theorem chainMini6_23 : ChainAt 6 6 23 27752 6704 8939 :=
  ChainAt.cons partMini6_23 (ChainAt.cons partMini6_24 (ChainAt.cons partMini6_25 (chainMini6_26)))

private theorem chainMini6_16 : ChainAt 6 6 23 30154 4469 8939 :=
  ChainAt.split (mid:=6704) (ChainAt.cons partMini6_17 (chainMini6_18)) (ChainAt.cons partMini6_22 (chainMini6_23))

private theorem chainMini6_10 : ChainAt 6 6 23 30154 0 8939 :=
  ChainAt.split (mid:=4469) (ChainAt.cons partMini6_11 (ChainAt.cons partMini6_12 (chainMini6_13))) (chainMini6_16)

private theorem partMini6_27 : entry 6 6 23 32037 30110 1 4 343629 8939 17878 = true := by
  decide +kernel

private theorem partMini6_29 : entry 6 6 23 30110 28230 2 4 331817 8939 13408 = true := by
  decide +kernel

private theorem partMini6_30 : entry 6 6 23 28230 25033 2 4 319858 8939 13408 = true := by
  decide +kernel

private theorem partMini6_31 : entry 6 6 23 25033 19398 2 4 298378 8939 13408 = true := by
  decide +kernel

private theorem partMini6_32 : entry 6 6 23 19398 9767 2 4 255967 8939 13408 = true := by
  decide +kernel

private theorem partMini6_33 : entry 6 6 23 9767 0 2 5 157282 8939 13408 = true := by
  decide +kernel

private theorem chainMini6_31 : ChainAt 6 6 23 25033 8939 13408 :=
  ChainAt.cons partMini6_31 (ChainAt.cons partMini6_32 (ChainAt.endAt partMini6_33))

private theorem partMini6_34 : entry 6 6 23 30110 28139 2 4 322183 13408 17878 = true := by
  decide +kernel

private theorem partMini6_35 : entry 6 6 23 28139 24838 2 4 309029 13408 17878 = true := by
  decide +kernel

private theorem partMini6_36 : entry 6 6 23 24838 18901 2 4 285567 13408 17878 = true := by
  decide +kernel

private theorem partMini6_37 : entry 6 6 23 18901 9294 2 4 237195 13408 17878 = true := by
  decide +kernel

private theorem partMini6_38 : entry 6 6 23 9294 0 2 5 118572 13408 17878 = true := by
  decide +kernel

private theorem chainMini6_36 : ChainAt 6 6 23 24838 13408 17878 :=
  ChainAt.cons partMini6_36 (ChainAt.cons partMini6_37 (ChainAt.endAt partMini6_38))

private theorem chainMini6_28 : ChainAt 6 6 23 30110 8939 17878 :=
  ChainAt.split (mid:=13408) (ChainAt.cons partMini6_29 (ChainAt.cons partMini6_30 (chainMini6_31))) (ChainAt.cons partMini6_34 (ChainAt.cons partMini6_35 (chainMini6_36)))

private theorem chainMini6_8 : ChainAt 6 6 23 32037 0 17878 :=
  ChainAt.split (mid:=8939) (ChainAt.cons partMini6_9 (chainMini6_10)) (ChainAt.cons partMini6_27 (chainMini6_28))

private theorem partMini6_40 : entry 6 6 23 32037 29967 1 4 324864 17878 26817 = true := by
  decide +kernel

private theorem partMini6_42 : entry 6 6 23 29967 27804 2 4 310950 17878 22347 = true := by
  decide +kernel

private theorem partMini6_43 : entry 6 6 23 27804 23961 2 4 295659 17878 22347 = true := by
  decide +kernel

private theorem partMini6_44 : entry 6 6 23 23961 17458 2 4 266158 17878 22347 = true := by
  decide +kernel

private theorem partMini6_45 : entry 6 6 23 17458 7283 2 4 205839 17878 22347 = true := by
  decide +kernel

private theorem chainMini6_46 : ChainAt 6 6 23 7283 17878 22347 :=
  ChainAt.close (by decide +kernel : min 22347 (Maple.exteriorCost 7283) < 17878)

private theorem chainMini6_44 : ChainAt 6 6 23 23961 17878 22347 :=
  ChainAt.cons partMini6_44 (ChainAt.cons partMini6_45 (chainMini6_46))

private theorem partMini6_47 : entry 6 6 23 29967 27642 2 4 299935 22347 26817 = true := by
  decide +kernel

private theorem partMini6_48 : entry 6 6 23 27642 23530 2 4 282478 22347 26817 = true := by
  decide +kernel

private theorem partMini6_49 : entry 6 6 23 23530 16676 2 4 248287 22347 26817 = true := by
  decide +kernel

private theorem partMini6_50 : entry 6 6 23 16676 6001 2 4 174879 22347 26817 = true := by
  decide +kernel

private theorem chainMini6_51 : ChainAt 6 6 23 6001 22347 26817 :=
  ChainAt.close (by decide +kernel : min 26817 (Maple.exteriorCost 6001) < 22347)

private theorem chainMini6_49 : ChainAt 6 6 23 23530 22347 26817 :=
  ChainAt.cons partMini6_49 (ChainAt.cons partMini6_50 (chainMini6_51))

private theorem chainMini6_41 : ChainAt 6 6 23 29967 17878 26817 :=
  ChainAt.split (mid:=22347) (ChainAt.cons partMini6_42 (ChainAt.cons partMini6_43 (chainMini6_44))) (ChainAt.cons partMini6_47 (ChainAt.cons partMini6_48 (chainMini6_49)))

private theorem partMini6_52 : entry 6 6 23 32037 29749 1 4 303604 26817 35757 = true := by
  decide +kernel

private theorem partMini6_54 : entry 6 6 23 29749 26855 2 4 286380 26817 31287 = true := by
  decide +kernel

private theorem partMini6_55 : entry 6 6 23 26855 22024 2 4 262781 26817 31287 = true := by
  decide +kernel

private theorem partMini6_56 : entry 6 6 23 22024 13954 2 4 216884 26817 31287 = true := by
  decide +kernel

private theorem partMini6_57 : entry 6 6 23 13954 171 2 5 83180 26817 31287 = true := by
  decide +kernel

private theorem chainMini6_58 : ChainAt 6 6 23 171 26817 31287 :=
  ChainAt.close (by decide +kernel : min 31287 (Maple.exteriorCost 171) < 26817)

private theorem chainMini6_56 : ChainAt 6 6 23 22024 26817 31287 :=
  ChainAt.cons partMini6_56 (ChainAt.cons partMini6_57 (chainMini6_58))

private theorem partMini6_59 : entry 6 6 23 29749 26713 2 4 273372 31287 35757 = true := by
  decide +kernel

private theorem partMini6_60 : entry 6 6 23 26713 21521 2 4 246524 31287 35757 = true := by
  decide +kernel

private theorem partMini6_61 : entry 6 6 23 21521 13003 2 4 190277 31287 35757 = true := by
  decide +kernel

private theorem chainMini6_62 : ChainAt 6 6 23 13003 31287 35757 :=
  ChainAt.close (by decide +kernel : min 35757 (Maple.exteriorCost 13003) < 31287)

private theorem chainMini6_61 : ChainAt 6 6 23 21521 31287 35757 :=
  ChainAt.cons partMini6_61 (chainMini6_62)

private theorem chainMini6_53 : ChainAt 6 6 23 29749 26817 35757 :=
  ChainAt.split (mid:=31287) (ChainAt.cons partMini6_54 (ChainAt.cons partMini6_55 (chainMini6_56))) (ChainAt.cons partMini6_59 (ChainAt.cons partMini6_60 (chainMini6_61)))

private theorem chainMini6_39 : ChainAt 6 6 23 32037 17878 35757 :=
  ChainAt.split (mid:=26817) (ChainAt.cons partMini6_40 (chainMini6_41)) (ChainAt.cons partMini6_52 (chainMini6_53))

private theorem chainMini6_7 : ChainAt 6 6 23 32037 0 35757 :=
  ChainAt.split (mid:=17878) (chainMini6_8) (chainMini6_39)

private theorem partMini6_63 : entry 6 6 23 34478 31565 1 4 298405 35757 1000000 = true := by
  decide +kernel

private theorem partMini6_65 : entry 6 6 23 31565 29558 1 4 274953 35757 50508 = true := by
  decide +kernel

private theorem partMini6_67 : entry 6 6 23 29558 27041 2 4 257339 35757 43132 = true := by
  decide +kernel

private theorem partMini6_68 : entry 6 6 23 27041 22676 2 4 233010 35757 43132 = true := by
  decide +kernel

private theorem partMini6_69 : entry 6 6 23 22676 15535 2 4 181326 35757 43132 = true := by
  decide +kernel

private theorem chainMini6_70 : ChainAt 6 6 23 15535 35757 43132 :=
  ChainAt.close (by decide +kernel : min 43132 (Maple.exteriorCost 15535) < 35757)

private theorem partMini6_71 : entry 6 6 23 29558 25429 2 4 229557 43132 50508 = true := by
  decide +kernel

private theorem partMini6_72 : entry 6 6 23 25429 18414 2 5 177209 43132 50508 = true := by
  decide +kernel

private theorem chainMini6_73 : ChainAt 6 6 23 18414 43132 50508 :=
  ChainAt.close (by decide +kernel : min 50508 (Maple.exteriorCost 18414) < 43132)

private theorem chainMini6_66 : ChainAt 6 6 23 29558 35757 50508 :=
  ChainAt.split (mid:=43132) (ChainAt.cons partMini6_67 (ChainAt.cons partMini6_68 (ChainAt.cons partMini6_69 (chainMini6_70)))) (ChainAt.cons partMini6_71 (ChainAt.cons partMini6_72 (chainMini6_73)))

private theorem partMini6_74 : entry 6 6 23 31565 27141 1 4 219727 50508 1000000 = true := by
  decide +kernel

private theorem partMini6_75 : entry 6 6 23 27141 19228 2 5 153503 50508 1000000 = true := by
  decide +kernel

private theorem chainMini6_76 : ChainAt 6 6 23 19228 50508 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 19228) < 50508)

private theorem chainMini6_64 : ChainAt 6 6 23 31565 35757 1000000 :=
  ChainAt.split (mid:=50508) (ChainAt.cons partMini6_65 (chainMini6_66)) (ChainAt.cons partMini6_74 (ChainAt.cons partMini6_75 (chainMini6_76)))

private theorem chainMini6_5 : ChainAt 6 6 23 34478 0 1000000 :=
  ChainAt.split (mid:=35757) (ChainAt.cons partMini6_6 (chainMini6_7)) (ChainAt.cons partMini6_63 (chainMini6_64))

theorem coverMini6 : Covers 6 6 23 :=
  ChainAt.cons partMini6_0 (ChainAt.cons partMini6_1 (ChainAt.cons partMini6_2 (ChainAt.cons partMini6_3 (ChainAt.cons partMini6_4 (chainMini6_5)))))

end Conjectures.Erdos272.ShortBound.Bay
