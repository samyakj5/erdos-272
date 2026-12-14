module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 632 to 689, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS632k15h15 : Mid.Policy := ⟨632, 689, 7, 4, 9598, 97591, false⟩

private theorem gainextraS632k15h15 : WorstPoint.Gram.checkGain true 15 37147 632 58 = true := by
  decide +kernel

private theorem tollextraS632k15h15 : WorstPoint.hitToll policyextraS632k15h15 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraS632k15h15_0 : entry true policyextraS632k15h15 15 15 254000 148340 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_1 : entry true policyextraS632k15h15 15 15 148340 123741 3 1543799 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_2 : entry true policyextraS632k15h15 15 15 123741 106913 3 1410275 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_3 : entry true policyextraS632k15h15 15 15 106913 93124 4 1311105 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_4 : entry true policyextraS632k15h15 15 15 93124 82743 4 1223851 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_5 : entry true policyextraS632k15h15 15 15 82743 74869 4 1153805 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_6 : entry true policyextraS632k15h15 15 15 74869 68891 4 1097691 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_7 : entry true policyextraS632k15h15 15 15 68891 64173 4 1053085 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_8 : entry true policyextraS632k15h15 15 15 64173 60628 4 1016497 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_9 : entry true policyextraS632k15h15 15 15 60628 57973 4 988113 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_10 : entry true policyextraS632k15h15 15 15 57973 55917 4 966305 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_11 : entry true policyextraS632k15h15 15 15 55917 54357 4 949073 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_12 : entry true policyextraS632k15h15 15 15 54357 53131 4 935785 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_13 : entry true policyextraS632k15h15 15 15 53131 52234 4 925209 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_14 : entry true policyextraS632k15h15 15 15 52234 51500 4 917393 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_15 : entry true policyextraS632k15h15 15 15 51500 50953 4 910947 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_16 : entry true policyextraS632k15h15 15 15 50953 50521 4 906113 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_17 : entry true policyextraS632k15h15 15 15 50521 50187 4 902277 0 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_19 : entry true policyextraS632k15h15 15 15 50187 46636 4 899301 0 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_20 : entry true policyextraS632k15h15 15 15 46636 44274 4 867017 0 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_21 : entry true policyextraS632k15h15 15 15 44274 42772 4 844857 0 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_22 : entry true policyextraS632k15h15 15 15 42772 41687 4 830457 0 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_23 : entry true policyextraS632k15h15 15 15 41687 40995 4 819897 0 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_24 : entry true policyextraS632k15h15 15 15 40995 40540 4 813091 0 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_25 : entry true policyextraS632k15h15 15 15 40540 40236 4 808583 0 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_27 : entry true policyextraS632k15h15 15 15 40236 38311 4 805559 0 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_28 : entry true policyextraS632k15h15 15 15 38311 36991 4 786129 0 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_29 : entry true policyextraS632k15h15 15 15 36991 36150 4 772523 0 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_30 : entry true policyextraS632k15h15 15 15 36150 35549 4 763729 0 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_31 : entry true policyextraS632k15h15 15 15 35549 35168 4 757379 0 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_32 : entry true policyextraS632k15h15 15 15 35168 34913 4 753327 0 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_34 : entry true policyextraS632k15h15 15 15 34913 33898 4 750603 0 13249 = true := by
  decide +kernel

private theorem partextraS632k15h15_35 : entry true policyextraS632k15h15 15 15 33898 33167 4 739659 0 13249 = true := by
  decide +kernel

private theorem partextraS632k15h15_36 : entry true policyextraS632k15h15 15 15 33167 32698 4 731675 0 13249 = true := by
  decide +kernel

private theorem partextraS632k15h15_37 : entry true policyextraS632k15h15 15 15 32698 32392 4 726505 0 13249 = true := by
  decide +kernel

private theorem partextraS632k15h15_39 : entry true policyextraS632k15h15 15 15 32392 31786 4 723113 0 6624 = true := by
  decide +kernel

private theorem partextraS632k15h15_40 : entry true policyextraS632k15h15 15 15 31786 30862 4 716346 0 6624 = true := by
  decide +kernel

private theorem partextraS632k15h15_41 : entry true policyextraS632k15h15 15 15 30862 28700 4 705904 0 6624 = true := by
  decide +kernel

private theorem partextraS632k15h15_42 : entry true policyextraS632k15h15 15 15 28700 23672 4 680844 0 6624 = true := by
  decide +kernel

private theorem partextraS632k15h15_43 : entry true policyextraS632k15h15 15 15 23672 11690 4 618630 0 6624 = true := by
  decide +kernel

private theorem partextraS632k15h15_44 : entry true policyextraS632k15h15 15 15 11690 0 2 435682 0 6624 = true := by
  decide +kernel

private theorem chainextraS632k15h15_41 : ChainAt true policyextraS632k15h15 15 15 30862 0 6624 :=
  ChainAt.cons partextraS632k15h15_41 (ChainAt.cons partextraS632k15h15_42 (ChainAt.cons partextraS632k15h15_43 (ChainAt.endAt partextraS632k15h15_44)))

private theorem partextraS632k15h15_45 : entry true policyextraS632k15h15 15 15 32392 31512 4 698692 6624 13249 = true := by
  decide +kernel

private theorem partextraS632k15h15_46 : entry true policyextraS632k15h15 15 15 31512 29414 4 688294 6624 13249 = true := by
  decide +kernel

private theorem partextraS632k15h15_47 : entry true policyextraS632k15h15 15 15 29414 24558 4 662830 6624 13249 = true := by
  decide +kernel

private theorem partextraS632k15h15_48 : entry true policyextraS632k15h15 15 15 24558 13011 4 599640 6624 13249 = true := by
  decide +kernel

private theorem partextraS632k15h15_49 : entry true policyextraS632k15h15 15 15 13011 0 2 410606 6624 13249 = true := by
  decide +kernel

private theorem chainextraS632k15h15_47 : ChainAt true policyextraS632k15h15 15 15 29414 6624 13249 :=
  ChainAt.cons partextraS632k15h15_47 (ChainAt.cons partextraS632k15h15_48 (ChainAt.endAt partextraS632k15h15_49))

private theorem chainextraS632k15h15_38 : ChainAt true policyextraS632k15h15 15 15 32392 0 13249 :=
  ChainAt.split (mid:=6624) (ChainAt.cons partextraS632k15h15_39 (ChainAt.cons partextraS632k15h15_40 (chainextraS632k15h15_41))) (ChainAt.cons partextraS632k15h15_45 (ChainAt.cons partextraS632k15h15_46 (chainextraS632k15h15_47)))

private theorem partextraS632k15h15_50 : entry true policyextraS632k15h15 15 15 34913 33674 4 702989 13249 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_51 : entry true policyextraS632k15h15 15 15 33674 32797 4 688103 13249 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_52 : entry true policyextraS632k15h15 15 15 32797 31994 4 677358 13249 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_53 : entry true policyextraS632k15h15 15 15 31994 30149 4 667362 13249 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_54 : entry true policyextraS632k15h15 15 15 30149 25826 4 643778 13249 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_55 : entry true policyextraS632k15h15 15 15 25826 15534 4 584610 13249 26498 = true := by
  decide +kernel

private theorem partextraS632k15h15_56 : entry true policyextraS632k15h15 15 15 15534 0 3 408188 13249 26498 = true := by
  decide +kernel

private theorem chainextraS632k15h15_33 : ChainAt true policyextraS632k15h15 15 15 34913 0 26498 :=
  ChainAt.split (mid:=13249) (ChainAt.cons partextraS632k15h15_34 (ChainAt.cons partextraS632k15h15_35 (ChainAt.cons partextraS632k15h15_36 (ChainAt.cons partextraS632k15h15_37 (chainextraS632k15h15_38))))) (ChainAt.cons partextraS632k15h15_50 (ChainAt.cons partextraS632k15h15_51 (ChainAt.cons partextraS632k15h15_52 (ChainAt.cons partextraS632k15h15_53 (ChainAt.cons partextraS632k15h15_54 (ChainAt.cons partextraS632k15h15_55 (ChainAt.endAt partextraS632k15h15_56)))))))

private theorem chainextraS632k15h15_27 : ChainAt true policyextraS632k15h15 15 15 40236 0 26498 :=
  ChainAt.cons partextraS632k15h15_27 (ChainAt.cons partextraS632k15h15_28 (ChainAt.cons partextraS632k15h15_29 (ChainAt.cons partextraS632k15h15_30 (ChainAt.cons partextraS632k15h15_31 (ChainAt.cons partextraS632k15h15_32 (chainextraS632k15h15_33))))))

private theorem partextraS632k15h15_57 : entry true policyextraS632k15h15 15 15 40236 37935 4 715441 26498 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_58 : entry true policyextraS632k15h15 15 15 37935 36216 4 686899 26498 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_59 : entry true policyextraS632k15h15 15 15 36216 34937 4 664705 26498 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_60 : entry true policyextraS632k15h15 15 15 34937 34046 4 647651 26498 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_61 : entry true policyextraS632k15h15 15 15 34046 33392 5 635473 26498 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_62 : entry true policyextraS632k15h15 15 15 33392 32365 4 626370 26498 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_63 : entry true policyextraS632k15h15 15 15 32365 29976 4 611772 26498 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_64 : entry true policyextraS632k15h15 15 15 29976 24282 4 576236 26498 52996 = true := by
  decide +kernel

private theorem partextraS632k15h15_65 : entry true policyextraS632k15h15 15 15 24282 10073 4 479678 26498 52996 = true := by
  decide +kernel

private theorem chainextraS632k15h15_66 : ChainAt true policyextraS632k15h15 15 15 10073 26498 52996 :=
  ChainAt.close (by decide +kernel : min 52996 (Maple.exteriorCost 10073) < 26498)

private theorem chainextraS632k15h15_57 : ChainAt true policyextraS632k15h15 15 15 40236 26498 52996 :=
  ChainAt.cons partextraS632k15h15_57 (ChainAt.cons partextraS632k15h15_58 (ChainAt.cons partextraS632k15h15_59 (ChainAt.cons partextraS632k15h15_60 (ChainAt.cons partextraS632k15h15_61 (ChainAt.cons partextraS632k15h15_62 (ChainAt.cons partextraS632k15h15_63 (ChainAt.cons partextraS632k15h15_64 (ChainAt.cons partextraS632k15h15_65 (chainextraS632k15h15_66)))))))))

private theorem chainextraS632k15h15_26 : ChainAt true policyextraS632k15h15 15 15 40236 0 52996 :=
  ChainAt.split (mid:=26498) (chainextraS632k15h15_27) (chainextraS632k15h15_57)

private theorem partextraS632k15h15_67 : entry true policyextraS632k15h15 15 15 50187 45705 4 733901 52996 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_68 : entry true policyextraS632k15h15 15 15 45705 41631 4 673593 52996 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_69 : entry true policyextraS632k15h15 15 15 41631 37799 4 612545 52996 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_70 : entry true policyextraS632k15h15 15 15 37799 32999 5 547429 52996 1000000 = true := by
  decide +kernel

private theorem partextraS632k15h15_71 : entry true policyextraS632k15h15 15 15 32999 25500 4 448678 52996 1000000 = true := by
  decide +kernel

private theorem chainextraS632k15h15_72 : ChainAt true policyextraS632k15h15 15 15 25500 52996 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 25500) < 52996)

private theorem chainextraS632k15h15_18 : ChainAt true policyextraS632k15h15 15 15 50187 0 1000000 :=
  ChainAt.split (mid:=52996) (ChainAt.cons partextraS632k15h15_19 (ChainAt.cons partextraS632k15h15_20 (ChainAt.cons partextraS632k15h15_21 (ChainAt.cons partextraS632k15h15_22 (ChainAt.cons partextraS632k15h15_23 (ChainAt.cons partextraS632k15h15_24 (ChainAt.cons partextraS632k15h15_25 (chainextraS632k15h15_26)))))))) (ChainAt.cons partextraS632k15h15_67 (ChainAt.cons partextraS632k15h15_68 (ChainAt.cons partextraS632k15h15_69 (ChainAt.cons partextraS632k15h15_70 (ChainAt.cons partextraS632k15h15_71 (chainextraS632k15h15_72))))))

private theorem chainextraS632k15h15_13 : ChainAt true policyextraS632k15h15 15 15 53131 0 1000000 :=
  ChainAt.cons partextraS632k15h15_13 (ChainAt.cons partextraS632k15h15_14 (ChainAt.cons partextraS632k15h15_15 (ChainAt.cons partextraS632k15h15_16 (ChainAt.cons partextraS632k15h15_17 (chainextraS632k15h15_18)))))

private theorem coverextraS632k15h15 : Covers true policyextraS632k15h15 15 15 :=
  ChainAt.cons partextraS632k15h15_0 (ChainAt.cons partextraS632k15h15_1 (ChainAt.cons partextraS632k15h15_2 (ChainAt.cons partextraS632k15h15_3 (ChainAt.cons partextraS632k15h15_4 (ChainAt.cons partextraS632k15h15_5 (ChainAt.cons partextraS632k15h15_6 (ChainAt.cons partextraS632k15h15_7 (ChainAt.cons partextraS632k15h15_8 (ChainAt.cons partextraS632k15h15_9 (ChainAt.cons partextraS632k15h15_10 (ChainAt.cons partextraS632k15h15_11 (ChainAt.cons partextraS632k15h15_12 (chainextraS632k15h15_13)))))))))))))

theorem rangeextraS632k15h15 : Section true 632 689 15 15 :=
  section_of (p:=9598) (u:=97591) (P:=37147) coverextraS632k15h15 tollextraS632k15h15 gainextraS632k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
