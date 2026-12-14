module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 575 to 603, witness sizes 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS575k18h18 : Mid.Policy := ⟨575, 603, 29, 18, 11304, 102395, false⟩

private theorem gainextraS575k18h18 : WorstPoint.Gram.checkGain true 18 44747 575 29 = true := by
  decide +kernel

private theorem tollextraS575k18h18 : WorstPoint.crestToll policyextraS575k18h18 19 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS575k18h18_0 : entry true policyextraS575k18h18 18 18 254000 173469 5 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_1 : entry true policyextraS575k18h18 18 18 173469 159861 4 1669987 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_2 : entry true policyextraS575k18h18 18 18 159861 153563 4 1603307 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_3 : entry true policyextraS575k18h18 18 18 153563 150245 5 1571487 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_4 : entry true policyextraS575k18h18 18 18 150245 148563 5 1554459 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_5 : entry true policyextraS575k18h18 18 18 148563 147564 5 1545757 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_6 : entry true policyextraS575k18h18 18 18 147564 147080 5 1540565 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_7 : entry true policyextraS575k18h18 18 18 147080 146821 5 1538043 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_8 : entry true policyextraS575k18h18 18 18 146821 146533 5 1536691 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_9 : entry true policyextraS575k18h18 18 18 146533 146277 5 1535187 0 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_11 : entry true policyextraS575k18h18 18 18 146277 135016 5 1533849 0 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_12 : entry true policyextraS575k18h18 18 18 135016 130307 5 1473783 0 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_13 : entry true policyextraS575k18h18 18 18 130307 128444 5 1447925 0 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_14 : entry true policyextraS575k18h18 18 18 128444 127685 5 1437565 0 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_15 : entry true policyextraS575k18h18 18 18 127685 127340 5 1433323 0 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_17 : entry true policyextraS575k18h18 18 18 127340 118507 5 1431391 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_18 : entry true policyextraS575k18h18 18 18 118507 110775 5 1380995 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_19 : entry true policyextraS575k18h18 18 18 110775 105483 5 1335317 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_20 : entry true policyextraS575k18h18 18 18 105483 102436 5 1303127 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_21 : entry true policyextraS575k18h18 18 18 102436 100520 5 1284227 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_22 : entry true policyextraS575k18h18 18 18 100520 98311 5 595337867532 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_23 : entry true policyextraS575k18h18 18 18 98311 95689 5 603885862068 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_24 : entry true policyextraS575k18h18 18 18 95689 92645 5 614079855424 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_25 : entry true policyextraS575k18h18 18 18 92645 88948 5 625979847484 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_26 : entry true policyextraS575k18h18 18 18 88948 84581 5 640523837490 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_27 : entry true policyextraS575k18h18 18 18 84581 79531 5 657839825152 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_28 : entry true policyextraS575k18h18 18 18 79531 73693 5 678053810102 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_29 : entry true policyextraS575k18h18 18 18 73693 66907 5 701679791538 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_30 : entry true policyextraS575k18h18 18 18 66907 57672 5 1038656 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_31 : entry true policyextraS575k18h18 18 18 57672 44823 5 964600 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_32 : entry true policyextraS575k18h18 18 18 44823 26268 4 850858 0 88970 = true := by
  decide +kernel

private theorem partextraS575k18h18_33 : entry true policyextraS575k18h18 18 18 26268 0 3 652298 0 88970 = true := by
  decide +kernel

private theorem chainextraS575k18h18_27 : ChainAt true policyextraS575k18h18 18 18 84581 0 88970 :=
  ChainAt.cons partextraS575k18h18_27 (ChainAt.cons partextraS575k18h18_28 (ChainAt.cons partextraS575k18h18_29 (ChainAt.cons partextraS575k18h18_30 (ChainAt.cons partextraS575k18h18_31 (ChainAt.cons partextraS575k18h18_32 (ChainAt.endAt partextraS575k18h18_33))))))

private theorem partextraS575k18h18_34 : entry true policyextraS575k18h18 18 18 127340 117354 5 1346993 88970 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_35 : entry true policyextraS575k18h18 18 18 117354 111538 5 1276275 88970 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_36 : entry true policyextraS575k18h18 18 18 111538 107754 5 1232899 88970 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_37 : entry true policyextraS575k18h18 18 18 107754 105317 5 1203689 88970 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_38 : entry true policyextraS575k18h18 18 18 105317 103903 5 1184427 88970 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_39 : entry true policyextraS575k18h18 18 18 103903 102856 5 1173079 88970 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_40 : entry true policyextraS575k18h18 18 18 102856 102238 5 1164591 88970 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_41 : entry true policyextraS575k18h18 18 18 102238 101823 5 1159547 88970 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_42 : entry true policyextraS575k18h18 18 18 101823 101600 5 1156145 88970 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_44 : entry true policyextraS575k18h18 18 18 101600 98960 5 1154311 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_45 : entry true policyextraS575k18h18 18 18 98960 96678 5 274587406928 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_46 : entry true policyextraS575k18h18 18 18 96678 93955 5 283075396010 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_47 : entry true policyextraS575k18h18 18 18 93955 90635 5 293249382484 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_48 : entry true policyextraS575k18h18 18 18 90635 86691 5 305719365192 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_49 : entry true policyextraS575k18h18 18 18 86691 81920 5 320627343376 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_50 : entry true policyextraS575k18h18 18 18 81920 76158 5 338805314862 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_51 : entry true policyextraS575k18h18 18 18 76158 69165 5 360973276692 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_52 : entry true policyextraS575k18h18 18 18 69165 59934 5 835044 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_53 : entry true policyextraS575k18h18 18 18 59934 45782 5 710000 88970 133455 = true := by
  decide +kernel

private theorem partextraS575k18h18_54 : entry true policyextraS575k18h18 18 18 45782 18438 5 481996892880 88970 133455 = true := by
  decide +kernel

private theorem chainextraS575k18h18_55 : ChainAt true policyextraS575k18h18 18 18 18438 88970 133455 :=
  ChainAt.close (by decide +kernel : min 133455 (Maple.exteriorCost 18438) < 88970)

private theorem chainextraS575k18h18_44 : ChainAt true policyextraS575k18h18 18 18 101600 88970 133455 :=
  ChainAt.cons partextraS575k18h18_44 (ChainAt.cons partextraS575k18h18_45 (ChainAt.cons partextraS575k18h18_46 (ChainAt.cons partextraS575k18h18_47 (ChainAt.cons partextraS575k18h18_48 (ChainAt.cons partextraS575k18h18_49 (ChainAt.cons partextraS575k18h18_50 (ChainAt.cons partextraS575k18h18_51 (ChainAt.cons partextraS575k18h18_52 (ChainAt.cons partextraS575k18h18_53 (ChainAt.cons partextraS575k18h18_54 (chainextraS575k18h18_55)))))))))))

private theorem partextraS575k18h18_56 : entry true policyextraS575k18h18 18 18 101600 98737 5 1064133 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_57 : entry true policyextraS575k18h18 18 18 98737 96930 5 1034713 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_58 : entry true policyextraS575k18h18 18 18 96930 95744 5 1015547 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_59 : entry true policyextraS575k18h18 18 18 95744 94950 5 1002695 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_60 : entry true policyextraS575k18h18 18 18 94950 94432 5 993961 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_61 : entry true policyextraS575k18h18 18 18 94432 93971 5 132129120334 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_62 : entry true policyextraS575k18h18 18 18 93971 93419 5 133823116868 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_63 : entry true policyextraS575k18h18 18 18 93419 92749 5 135851112668 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_64 : entry true policyextraS575k18h18 18 18 92749 91921 5 138317107500 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_65 : entry true policyextraS575k18h18 18 18 91921 90899 5 141369101000 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_66 : entry true policyextraS575k18h18 18 18 90899 89655 5 145141092796 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_67 : entry true policyextraS575k18h18 18 18 89655 88144 5 149741082528 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_68 : entry true policyextraS575k18h18 18 18 88144 86168 5 155343069608 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_69 : entry true policyextraS575k18h18 18 18 86168 83584 5 889206 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_70 : entry true policyextraS575k18h18 18 18 83584 79874 5 854816 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_71 : entry true policyextraS575k18h18 18 18 79874 74210 5 801556 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_72 : entry true policyextraS575k18h18 18 18 74210 64585 5 707902 133455 177940 = true := by
  decide +kernel

private theorem partextraS575k18h18_73 : entry true policyextraS575k18h18 18 18 64585 44024 5 244630707794 133455 177940 = true := by
  decide +kernel

private theorem chainextraS575k18h18_74 : ChainAt true policyextraS575k18h18 18 18 44024 133455 177940 :=
  ChainAt.close (by decide +kernel : min 177940 (Maple.exteriorCost 44024) < 133455)

private theorem chainextraS575k18h18_70 : ChainAt true policyextraS575k18h18 18 18 83584 133455 177940 :=
  ChainAt.cons partextraS575k18h18_70 (ChainAt.cons partextraS575k18h18_71 (ChainAt.cons partextraS575k18h18_72 (ChainAt.cons partextraS575k18h18_73 (chainextraS575k18h18_74))))

private theorem chainextraS575k18h18_56 : ChainAt true policyextraS575k18h18 18 18 101600 133455 177940 :=
  ChainAt.cons partextraS575k18h18_56 (ChainAt.cons partextraS575k18h18_57 (ChainAt.cons partextraS575k18h18_58 (ChainAt.cons partextraS575k18h18_59 (ChainAt.cons partextraS575k18h18_60 (ChainAt.cons partextraS575k18h18_61 (ChainAt.cons partextraS575k18h18_62 (ChainAt.cons partextraS575k18h18_63 (ChainAt.cons partextraS575k18h18_64 (ChainAt.cons partextraS575k18h18_65 (ChainAt.cons partextraS575k18h18_66 (ChainAt.cons partextraS575k18h18_67 (ChainAt.cons partextraS575k18h18_68 (ChainAt.cons partextraS575k18h18_69 (chainextraS575k18h18_70))))))))))))))

private theorem chainextraS575k18h18_43 : ChainAt true policyextraS575k18h18 18 18 101600 88970 177940 :=
  ChainAt.split (mid:=133455) (chainextraS575k18h18_44) (chainextraS575k18h18_56)

private theorem chainextraS575k18h18_16 : ChainAt true policyextraS575k18h18 18 18 127340 0 177940 :=
  ChainAt.split (mid:=88970) (ChainAt.cons partextraS575k18h18_17 (ChainAt.cons partextraS575k18h18_18 (ChainAt.cons partextraS575k18h18_19 (ChainAt.cons partextraS575k18h18_20 (ChainAt.cons partextraS575k18h18_21 (ChainAt.cons partextraS575k18h18_22 (ChainAt.cons partextraS575k18h18_23 (ChainAt.cons partextraS575k18h18_24 (ChainAt.cons partextraS575k18h18_25 (ChainAt.cons partextraS575k18h18_26 (chainextraS575k18h18_27))))))))))) (ChainAt.cons partextraS575k18h18_34 (ChainAt.cons partextraS575k18h18_35 (ChainAt.cons partextraS575k18h18_36 (ChainAt.cons partextraS575k18h18_37 (ChainAt.cons partextraS575k18h18_38 (ChainAt.cons partextraS575k18h18_39 (ChainAt.cons partextraS575k18h18_40 (ChainAt.cons partextraS575k18h18_41 (ChainAt.cons partextraS575k18h18_42 (chainextraS575k18h18_43))))))))))

private theorem chainextraS575k18h18_13 : ChainAt true policyextraS575k18h18 18 18 130307 0 177940 :=
  ChainAt.cons partextraS575k18h18_13 (ChainAt.cons partextraS575k18h18_14 (ChainAt.cons partextraS575k18h18_15 (chainextraS575k18h18_16)))

private theorem partextraS575k18h18_75 : entry true policyextraS575k18h18 18 18 146277 134530 5 1381431 177940 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_76 : entry true policyextraS575k18h18 18 18 134530 125021 5 1284875 177940 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_77 : entry true policyextraS575k18h18 18 18 125021 117337 5 1198611 177940 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_78 : entry true policyextraS575k18h18 18 18 117337 111169 5 1121803 177940 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_79 : entry true policyextraS575k18h18 18 18 111169 105835 5 1054025 177940 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_80 : entry true policyextraS575k18h18 18 18 105835 101244 5 989557 177940 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_81 : entry true policyextraS575k18h18 18 18 101244 96979 5 928243 177940 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_82 : entry true policyextraS575k18h18 18 18 96979 92879 5 864653 177940 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_83 : entry true policyextraS575k18h18 18 18 92879 88598 5 794847 177940 1000000 = true := by
  decide +kernel

private theorem partextraS575k18h18_84 : entry true policyextraS575k18h18 18 18 88598 80934 5 707298 177940 1000000 = true := by
  decide +kernel

private theorem chainextraS575k18h18_85 : ChainAt true policyextraS575k18h18 18 18 80934 177940 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 80934) < 177940)

private theorem chainextraS575k18h18_77 : ChainAt true policyextraS575k18h18 18 18 125021 177940 1000000 :=
  ChainAt.cons partextraS575k18h18_77 (ChainAt.cons partextraS575k18h18_78 (ChainAt.cons partextraS575k18h18_79 (ChainAt.cons partextraS575k18h18_80 (ChainAt.cons partextraS575k18h18_81 (ChainAt.cons partextraS575k18h18_82 (ChainAt.cons partextraS575k18h18_83 (ChainAt.cons partextraS575k18h18_84 (chainextraS575k18h18_85))))))))

private theorem chainextraS575k18h18_10 : ChainAt true policyextraS575k18h18 18 18 146277 0 1000000 :=
  ChainAt.split (mid:=177940) (ChainAt.cons partextraS575k18h18_11 (ChainAt.cons partextraS575k18h18_12 (chainextraS575k18h18_13))) (ChainAt.cons partextraS575k18h18_75 (ChainAt.cons partextraS575k18h18_76 (chainextraS575k18h18_77)))

private theorem coverextraS575k18h18 : Covers true policyextraS575k18h18 18 18 :=
  ChainAt.cons partextraS575k18h18_0 (ChainAt.cons partextraS575k18h18_1 (ChainAt.cons partextraS575k18h18_2 (ChainAt.cons partextraS575k18h18_3 (ChainAt.cons partextraS575k18h18_4 (ChainAt.cons partextraS575k18h18_5 (ChainAt.cons partextraS575k18h18_6 (ChainAt.cons partextraS575k18h18_7 (ChainAt.cons partextraS575k18h18_8 (ChainAt.cons partextraS575k18h18_9 (chainextraS575k18h18_10))))))))))

theorem rangeextraS575k18h18 : Section true 575 603 18 18 :=
  section_of (k:=18) (H:=18) (N:=575) (M:=603) (p:=11304) (u:=102395) (P:=44747) coverextraS575k18h18 tollextraS575k18h18 gainextraS575k18h18
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
