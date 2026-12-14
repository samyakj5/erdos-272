module

public import Conjectures.Erdos272.SkerryMiniTree

/-! A short witness of size 6 and an avoider of size between 31 and 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Skerry
set_option maxRecDepth 64000
set_option maxHeartbeats 160000000

private theorem partMini6v31h36n369m399_0 : entry 369 399 36 6735 86082 6 6 31 254000 109363 1 2 0 0 1000000 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_1 : entry 369 399 36 6735 86082 6 6 31 109363 59880 1 3 664736 0 1000000 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_2 : entry 369 399 36 6735 86082 6 6 31 59880 45565 1 4 492742 0 1000000 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_3 : entry 369 399 36 6735 86082 6 6 31 45565 41765 1 4 430254 0 1000000 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_5 : entry 369 399 36 6735 86082 6 6 31 41765 38234 1 5 412064 0 43673 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_7 : entry 369 399 36 6735 86082 6 6 31 38234 35724 1 5 394405 0 21836 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_9 : entry 369 399 36 6735 86082 6 6 31 35724 33637 2 5 381350 0 10918 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_10 : entry 369 399 36 6735 86082 6 6 31 33637 30570 2 5 370142 0 10918 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_11 : entry 369 399 36 6735 86082 6 6 31 30570 26276 2 5 353020 0 10918 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_12 : entry 369 399 36 6735 86082 6 6 31 26276 19041 2 5 327532 0 10918 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_13 : entry 369 399 36 6735 86082 6 6 31 19041 7720 2 6 279313 0 10918 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_14 : entry 369 399 36 6735 86082 6 6 31 7720 0 2 6 179062 0 10918 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_13 : ChainAt 369 399 36 6735 86082 6 6 31 19041 0 10918 :=
  ChainAt.cons partMini6v31h36n369m399_13 (ChainAt.endAt partMini6v31h36n369m399_14)

private theorem partMini6v31h36n369m399_16 : entry 369 399 36 6735 86082 6 6 31 35724 32906 2 5 362361 10918 16377 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_17 : entry 369 399 36 6735 86082 6 6 31 32906 28417 2 5 345775 10918 16377 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_18 : entry 369 399 36 6735 86082 6 6 31 28417 21709 2 5 317487 10918 16377 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_19 : entry 369 399 36 6735 86082 6 6 31 21709 11192 2 5 269437 10918 16377 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_20 : entry 369 399 36 6735 86082 6 6 31 11192 0 2 6 166079 10918 16377 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_19 : ChainAt 369 399 36 6735 86082 6 6 31 21709 10918 16377 :=
  ChainAt.cons partMini6v31h36n369m399_19 (ChainAt.endAt partMini6v31h36n369m399_20)

private theorem partMini6v31h36n369m399_21 : entry 369 399 36 6735 86082 6 6 31 35724 33162 2 5 351992 16377 21836 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_22 : entry 369 399 36 6735 86082 6 6 31 33162 28956 2 5 336196 16377 21836 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_23 : entry 369 399 36 6735 86082 6 6 31 28956 22734 2 5 308395 16377 21836 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_24 : entry 369 399 36 6735 86082 6 6 31 22734 13066 2 5 261476 16377 21836 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_25 : entry 369 399 36 6735 86082 6 6 31 13066 515 2 6 160347 16377 21836 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_26 : ChainAt 369 399 36 6735 86082 6 6 31 515 16377 21836 :=
  ChainAt.close (by decide +kernel : min 21836 (Maple.exteriorCost 515) < 16377)

private theorem chainMini6v31h36n369m399_24 : ChainAt 369 399 36 6735 86082 6 6 31 22734 16377 21836 :=
  ChainAt.cons partMini6v31h36n369m399_24 (ChainAt.cons partMini6v31h36n369m399_25 (chainMini6v31h36n369m399_26))

private theorem chainMini6v31h36n369m399_15 : ChainAt 369 399 36 6735 86082 6 6 31 35724 10918 21836 :=
  ChainAt.split (mid:=16377) (ChainAt.cons partMini6v31h36n369m399_16 (ChainAt.cons partMini6v31h36n369m399_17 (ChainAt.cons partMini6v31h36n369m399_18 (chainMini6v31h36n369m399_19)))) (ChainAt.cons partMini6v31h36n369m399_21 (ChainAt.cons partMini6v31h36n369m399_22 (ChainAt.cons partMini6v31h36n369m399_23 (chainMini6v31h36n369m399_24))))

private theorem chainMini6v31h36n369m399_8 : ChainAt 369 399 36 6735 86082 6 6 31 35724 0 21836 :=
  ChainAt.split (mid:=10918) (ChainAt.cons partMini6v31h36n369m399_9 (ChainAt.cons partMini6v31h36n369m399_10 (ChainAt.cons partMini6v31h36n369m399_11 (ChainAt.cons partMini6v31h36n369m399_12 (chainMini6v31h36n369m399_13))))) (chainMini6v31h36n369m399_15)

private theorem partMini6v31h36n369m399_28 : entry 369 399 36 6735 86082 6 6 31 38234 36101 1 5 356442 21836 32754 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_30 : entry 369 399 36 6735 86082 6 6 31 36101 33898 2 5 343304 21836 27295 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_31 : entry 369 399 36 6735 86082 6 6 31 33898 30568 2 5 329139 21836 27295 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_32 : entry 369 399 36 6735 86082 6 6 31 30568 25423 2 5 306376 21836 27295 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_33 : entry 369 399 36 6735 86082 6 6 31 25423 17476 2 5 267032 21836 27295 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_34 : entry 369 399 36 6735 86082 6 6 31 17476 6591 2 5 188599 21836 27295 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_35 : ChainAt 369 399 36 6735 86082 6 6 31 6591 21836 27295 :=
  ChainAt.close (by decide +kernel : min 27295 (Maple.exteriorCost 6591) < 21836)

private theorem chainMini6v31h36n369m399_33 : ChainAt 369 399 36 6735 86082 6 6 31 25423 21836 27295 :=
  ChainAt.cons partMini6v31h36n369m399_33 (ChainAt.cons partMini6v31h36n369m399_34 (chainMini6v31h36n369m399_35))

private theorem partMini6v31h36n369m399_36 : entry 369 399 36 6735 86082 6 6 31 36101 34215 2 5 331560 27295 32754 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_37 : entry 369 399 36 6735 86082 6 6 31 34215 31335 2 5 318753 27295 32754 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_38 : entry 369 399 36 6735 86082 6 6 31 31335 26659 2 5 298015 27295 32754 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_39 : entry 369 399 36 6735 86082 6 6 31 26659 19434 2 5 260392 27295 32754 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_40 : entry 369 399 36 6735 86082 6 6 31 19434 9344 2 5 185197 27295 32754 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_41 : ChainAt 369 399 36 6735 86082 6 6 31 9344 27295 32754 :=
  ChainAt.close (by decide +kernel : min 32754 (Maple.exteriorCost 9344) < 27295)

private theorem chainMini6v31h36n369m399_39 : ChainAt 369 399 36 6735 86082 6 6 31 26659 27295 32754 :=
  ChainAt.cons partMini6v31h36n369m399_39 (ChainAt.cons partMini6v31h36n369m399_40 (chainMini6v31h36n369m399_41))

private theorem chainMini6v31h36n369m399_29 : ChainAt 369 399 36 6735 86082 6 6 31 36101 21836 32754 :=
  ChainAt.split (mid:=27295) (ChainAt.cons partMini6v31h36n369m399_30 (ChainAt.cons partMini6v31h36n369m399_31 (ChainAt.cons partMini6v31h36n369m399_32 (chainMini6v31h36n369m399_33)))) (ChainAt.cons partMini6v31h36n369m399_36 (ChainAt.cons partMini6v31h36n369m399_37 (ChainAt.cons partMini6v31h36n369m399_38 (chainMini6v31h36n369m399_39))))

private theorem partMini6v31h36n369m399_43 : entry 369 399 36 6735 86082 6 6 31 38234 36177 1 5 333579 32754 38213 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_45 : entry 369 399 36 6735 86082 6 6 31 36177 33503 2 5 319413 32754 35483 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_46 : entry 369 399 36 6735 86082 6 6 31 33503 29106 2 5 299863 32754 35483 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_47 : entry 369 399 36 6735 86082 6 6 31 29106 22427 2 5 264099 32754 35483 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_48 : entry 369 399 36 6735 86082 6 6 31 22427 12549 2 5 195063 32754 35483 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_49 : ChainAt 369 399 36 6735 86082 6 6 31 12549 32754 35483 :=
  ChainAt.close (by decide +kernel : min 35483 (Maple.exteriorCost 12549) < 32754)

private theorem chainMini6v31h36n369m399_47 : ChainAt 369 399 36 6735 86082 6 6 31 29106 32754 35483 :=
  ChainAt.cons partMini6v31h36n369m399_47 (ChainAt.cons partMini6v31h36n369m399_48 (chainMini6v31h36n369m399_49))

private theorem partMini6v31h36n369m399_50 : entry 369 399 36 6735 86082 6 6 31 36177 33354 2 5 312681 35483 38213 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_51 : entry 369 399 36 6735 86082 6 6 31 33354 28774 2 5 291224 35483 38213 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_52 : entry 369 399 36 6735 86082 6 6 31 28774 21737 2 5 251865 35483 38213 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_53 : entry 369 399 36 6735 86082 6 6 31 21737 11512 2 5 170123 35483 38213 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_54 : ChainAt 369 399 36 6735 86082 6 6 31 11512 35483 38213 :=
  ChainAt.close (by decide +kernel : min 38213 (Maple.exteriorCost 11512) < 35483)

private theorem chainMini6v31h36n369m399_52 : ChainAt 369 399 36 6735 86082 6 6 31 28774 35483 38213 :=
  ChainAt.cons partMini6v31h36n369m399_52 (ChainAt.cons partMini6v31h36n369m399_53 (chainMini6v31h36n369m399_54))

private theorem chainMini6v31h36n369m399_44 : ChainAt 369 399 36 6735 86082 6 6 31 36177 32754 38213 :=
  ChainAt.split (mid:=35483) (ChainAt.cons partMini6v31h36n369m399_45 (ChainAt.cons partMini6v31h36n369m399_46 (chainMini6v31h36n369m399_47))) (ChainAt.cons partMini6v31h36n369m399_50 (ChainAt.cons partMini6v31h36n369m399_51 (chainMini6v31h36n369m399_52)))

private theorem partMini6v31h36n369m399_55 : entry 369 399 36 6735 86082 6 6 31 38234 36405 1 5 320779 38213 43673 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_57 : entry 369 399 36 6735 86082 6 6 31 36405 33941 2 5 307356 38213 40943 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_58 : entry 369 399 36 6735 86082 6 6 31 33941 29833 2 5 288120 38213 40943 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_59 : entry 369 399 36 6735 86082 6 6 31 29833 23481 2 5 252180 38213 40943 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_60 : entry 369 399 36 6735 86082 6 6 31 23481 13918 2 5 179236 38213 40943 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_61 : ChainAt 369 399 36 6735 86082 6 6 31 13918 38213 40943 :=
  ChainAt.close (by decide +kernel : min 40943 (Maple.exteriorCost 13918) < 38213)

private theorem chainMini6v31h36n369m399_59 : ChainAt 369 399 36 6735 86082 6 6 31 29833 38213 40943 :=
  ChainAt.cons partMini6v31h36n369m399_59 (ChainAt.cons partMini6v31h36n369m399_60 (chainMini6v31h36n369m399_61))

private theorem partMini6v31h36n369m399_62 : entry 369 399 36 6735 86082 6 6 31 36405 33749 2 5 300032 40943 43673 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_63 : entry 369 399 36 6735 86082 6 6 31 33749 29413 2 5 278342 40943 43673 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_64 : entry 369 399 36 6735 86082 6 6 31 29413 22448 2 5 237778 40943 43673 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_65 : entry 369 399 36 6735 86082 6 6 31 22448 12149 2 6 142167 40943 43673 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_66 : ChainAt 369 399 36 6735 86082 6 6 31 12149 40943 43673 :=
  ChainAt.close (by decide +kernel : min 43673 (Maple.exteriorCost 12149) < 40943)

private theorem chainMini6v31h36n369m399_64 : ChainAt 369 399 36 6735 86082 6 6 31 29413 40943 43673 :=
  ChainAt.cons partMini6v31h36n369m399_64 (ChainAt.cons partMini6v31h36n369m399_65 (chainMini6v31h36n369m399_66))

private theorem chainMini6v31h36n369m399_56 : ChainAt 369 399 36 6735 86082 6 6 31 36405 38213 43673 :=
  ChainAt.split (mid:=40943) (ChainAt.cons partMini6v31h36n369m399_57 (ChainAt.cons partMini6v31h36n369m399_58 (chainMini6v31h36n369m399_59))) (ChainAt.cons partMini6v31h36n369m399_62 (ChainAt.cons partMini6v31h36n369m399_63 (chainMini6v31h36n369m399_64)))

private theorem chainMini6v31h36n369m399_42 : ChainAt 369 399 36 6735 86082 6 6 31 38234 32754 43673 :=
  ChainAt.split (mid:=38213) (ChainAt.cons partMini6v31h36n369m399_43 (chainMini6v31h36n369m399_44)) (ChainAt.cons partMini6v31h36n369m399_55 (chainMini6v31h36n369m399_56))

private theorem chainMini6v31h36n369m399_27 : ChainAt 369 399 36 6735 86082 6 6 31 38234 21836 43673 :=
  ChainAt.split (mid:=32754) (ChainAt.cons partMini6v31h36n369m399_28 (chainMini6v31h36n369m399_29)) (chainMini6v31h36n369m399_42)

private theorem chainMini6v31h36n369m399_6 : ChainAt 369 399 36 6735 86082 6 6 31 38234 0 43673 :=
  ChainAt.split (mid:=21836) (ChainAt.cons partMini6v31h36n369m399_7 (chainMini6v31h36n369m399_8)) (chainMini6v31h36n369m399_27)

private theorem partMini6v31h36n369m399_67 : entry 369 399 36 6735 86082 6 6 31 41765 38895 1 5 332702 43673 1000000 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_70 : entry 369 399 36 6735 86082 6 6 31 38895 36937 1 5 311850 43673 53024 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_73 : entry 369 399 36 6735 86082 6 6 31 36937 34600 2 5 296626 43673 46010 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_74 : entry 369 399 36 6735 86082 6 6 31 34600 30631 2 5 277141 43673 46010 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_75 : entry 369 399 36 6735 86082 6 6 31 30631 24046 2 5 239583 43673 46010 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_76 : entry 369 399 36 6735 86082 6 6 31 24046 14270 2 5 150667 43673 46010 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_77 : ChainAt 369 399 36 6735 86082 6 6 31 14270 43673 46010 :=
  ChainAt.close (by decide +kernel : min 46010 (Maple.exteriorCost 14270) < 43673)

private theorem chainMini6v31h36n369m399_75 : ChainAt 369 399 36 6735 86082 6 6 31 30631 43673 46010 :=
  ChainAt.cons partMini6v31h36n369m399_75 (ChainAt.cons partMini6v31h36n369m399_76 (chainMini6v31h36n369m399_77))

private theorem partMini6v31h36n369m399_78 : entry 369 399 36 6735 86082 6 6 31 36937 34293 2 5 289854 46010 48348 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_79 : entry 369 399 36 6735 86082 6 6 31 34293 29899 2 5 266759 46010 48348 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_80 : entry 369 399 36 6735 86082 6 6 31 29899 22905 2 5 221661 46010 48348 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_81 : entry 369 399 36 6735 86082 6 6 31 22905 11717 2 6 90780 46010 48348 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_82 : ChainAt 369 399 36 6735 86082 6 6 31 11717 46010 48348 :=
  ChainAt.close (by decide +kernel : min 48348 (Maple.exteriorCost 11717) < 46010)

private theorem chainMini6v31h36n369m399_80 : ChainAt 369 399 36 6735 86082 6 6 31 29899 46010 48348 :=
  ChainAt.cons partMini6v31h36n369m399_80 (ChainAt.cons partMini6v31h36n369m399_81 (chainMini6v31h36n369m399_82))

private theorem chainMini6v31h36n369m399_72 : ChainAt 369 399 36 6735 86082 6 6 31 36937 43673 48348 :=
  ChainAt.split (mid:=46010) (ChainAt.cons partMini6v31h36n369m399_73 (ChainAt.cons partMini6v31h36n369m399_74 (chainMini6v31h36n369m399_75))) (ChainAt.cons partMini6v31h36n369m399_78 (ChainAt.cons partMini6v31h36n369m399_79 (chainMini6v31h36n369m399_80)))

private theorem partMini6v31h36n369m399_83 : entry 369 399 36 6735 86082 6 6 31 36937 34712 2 5 282744 48348 53024 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_84 : entry 369 399 36 6735 86082 6 6 31 34712 30993 2 5 262608 48348 53024 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_85 : entry 369 399 36 6735 86082 6 6 31 30993 25154 2 5 223768 48348 53024 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_86 : entry 369 399 36 6735 86082 6 6 31 25154 15804 2 6 130787 48348 53024 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_87 : ChainAt 369 399 36 6735 86082 6 6 31 15804 48348 53024 :=
  ChainAt.close (by decide +kernel : min 53024 (Maple.exteriorCost 15804) < 48348)

private theorem chainMini6v31h36n369m399_86 : ChainAt 369 399 36 6735 86082 6 6 31 25154 48348 53024 :=
  ChainAt.cons partMini6v31h36n369m399_86 (chainMini6v31h36n369m399_87)

private theorem chainMini6v31h36n369m399_71 : ChainAt 369 399 36 6735 86082 6 6 31 36937 43673 53024 :=
  ChainAt.split (mid:=48348) (chainMini6v31h36n369m399_72) (ChainAt.cons partMini6v31h36n369m399_83 (ChainAt.cons partMini6v31h36n369m399_84 (ChainAt.cons partMini6v31h36n369m399_85 (chainMini6v31h36n369m399_86))))

private theorem partMini6v31h36n369m399_88 : entry 369 399 36 6735 86082 6 6 31 38895 36623 1 5 285146 53024 62375 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_90 : entry 369 399 36 6735 86082 6 6 31 36623 33988 2 5 264338 53024 57699 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_91 : entry 369 399 36 6735 86082 6 6 31 33988 29469 2 5 237233 53024 57699 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_92 : entry 369 399 36 6735 86082 6 6 31 29469 22529 2 5 177352 53024 57699 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_93 : ChainAt 369 399 36 6735 86082 6 6 31 22529 53024 57699 :=
  ChainAt.close (by decide +kernel : min 57699 (Maple.exteriorCost 22529) < 53024)

private theorem partMini6v31h36n369m399_94 : entry 369 399 36 6735 86082 6 6 31 36623 33437 2 5 246568 57699 62375 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_95 : entry 369 399 36 6735 86082 6 6 31 33437 28181 2 5 208272 57699 62375 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_96 : entry 369 399 36 6735 86082 6 6 31 28181 18250 2 6 86630 57699 62375 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_97 : ChainAt 369 399 36 6735 86082 6 6 31 18250 57699 62375 :=
  ChainAt.close (by decide +kernel : min 62375 (Maple.exteriorCost 18250) < 57699)

private theorem chainMini6v31h36n369m399_89 : ChainAt 369 399 36 6735 86082 6 6 31 36623 53024 62375 :=
  ChainAt.split (mid:=57699) (ChainAt.cons partMini6v31h36n369m399_90 (ChainAt.cons partMini6v31h36n369m399_91 (ChainAt.cons partMini6v31h36n369m399_92 (chainMini6v31h36n369m399_93)))) (ChainAt.cons partMini6v31h36n369m399_94 (ChainAt.cons partMini6v31h36n369m399_95 (ChainAt.cons partMini6v31h36n369m399_96 (chainMini6v31h36n369m399_97))))

private theorem chainMini6v31h36n369m399_69 : ChainAt 369 399 36 6735 86082 6 6 31 38895 43673 62375 :=
  ChainAt.split (mid:=53024) (ChainAt.cons partMini6v31h36n369m399_70 (chainMini6v31h36n369m399_71)) (ChainAt.cons partMini6v31h36n369m399_88 (chainMini6v31h36n369m399_89))

private theorem partMini6v31h36n369m399_98 : entry 369 399 36 6735 86082 6 6 31 38895 36444 1 5 252044 62375 1000000 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_100 : entry 369 399 36 6735 86082 6 6 31 36444 33349 2 5 223560 62375 69067 = true := by
  decide +kernel

private theorem partMini6v31h36n369m399_101 : entry 369 399 36 6735 86082 6 6 31 33349 28334 2 6 177677 62375 69067 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_102 : ChainAt 369 399 36 6735 86082 6 6 31 28334 62375 69067 :=
  ChainAt.close (by decide +kernel : min 69067 (Maple.exteriorCost 28334) < 62375)

private theorem partMini6v31h36n369m399_103 : entry 369 399 36 6735 86082 6 6 31 36444 31809 2 6 183812 69067 1000000 = true := by
  decide +kernel

private theorem chainMini6v31h36n369m399_104 : ChainAt 369 399 36 6735 86082 6 6 31 31809 69067 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 31809) < 69067)

private theorem chainMini6v31h36n369m399_99 : ChainAt 369 399 36 6735 86082 6 6 31 36444 62375 1000000 :=
  ChainAt.split (mid:=69067) (ChainAt.cons partMini6v31h36n369m399_100 (ChainAt.cons partMini6v31h36n369m399_101 (chainMini6v31h36n369m399_102))) (ChainAt.cons partMini6v31h36n369m399_103 (chainMini6v31h36n369m399_104))

private theorem chainMini6v31h36n369m399_68 : ChainAt 369 399 36 6735 86082 6 6 31 38895 43673 1000000 :=
  ChainAt.split (mid:=62375) (chainMini6v31h36n369m399_69) (ChainAt.cons partMini6v31h36n369m399_98 (chainMini6v31h36n369m399_99))

private theorem chainMini6v31h36n369m399_4 : ChainAt 369 399 36 6735 86082 6 6 31 41765 0 1000000 :=
  ChainAt.split (mid:=43673) (ChainAt.cons partMini6v31h36n369m399_5 (chainMini6v31h36n369m399_6)) (ChainAt.cons partMini6v31h36n369m399_67 (chainMini6v31h36n369m399_68))

theorem coverMini6v31h36n369m399 : Covers 369 399 36 6735 86082 6 6 31 :=
  ChainAt.cons partMini6v31h36n369m399_0 (ChainAt.cons partMini6v31h36n369m399_1 (ChainAt.cons partMini6v31h36n369m399_2 (ChainAt.cons partMini6v31h36n369m399_3 (chainMini6v31h36n369m399_4))))

private theorem gainMini6v31h36n369m399 : WorstPoint.Gram.checkGain false 6 5331 369 31 = true := by
  decide +kernel

private theorem tollMini6v31h36n369m399 : PairRay.CrestPrime.toll 369 399 6 399 ≤ 6735*369 := by
  decide +kernel

theorem rangeMini6v31h36n369m399 {n : ℕ} {F : Family} {c x : ℤ} {B Y : Block}
    (h : WorstPoint.Witness F n c B) (z : WorstPoint.Second F c x Y)
    (hk : Y.card ≤ B.card) (hn : 369 ≤ n) (hM : n ≤ 399)
    (hy : 6 ≤ Y.card) (hY : Y.card ≤ 6) (hb : 31 ≤ B.card) (hB : B.card ≤ 36) :
    F.card ≤ szabo n :=
  finish (N:=369) (M:=399) (k:=6) (H:=6) (p:=6735) (L:=86082) (m:=36) (v:=31) (P:=5331)
    h z (by decide) hn hM (by decide) hk (by decide) hB hb hy hY tollMini6v31h36n369m399 (by decide) gainMini6v31h36n369m399
    (by decide) (by decide) coverMini6v31h36n369m399

end Conjectures.Erdos272.ShortBound.Skerry
