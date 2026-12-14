module

public import Conjectures.Erdos272.PineCrownChain

/-! Refined column bounds for boards 740 to 769, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrownCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyW740k17h17 : Mid.Policy := ⟨740, 769, 8, 5, 8434, 96393, false⟩

private theorem gainW740k17h17 : WorstPoint.Gram.checkGain false 17 37169 740 30 = true := by
  decide +kernel

private theorem tollW740k17h17 : WorstPoint.hitToll policyW740k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partW740k17h17_0 : entry false policyW740k17h17 17 17 254000 136222 4 999 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_1 : entry false policyW740k17h17 17 17 136222 113253 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_2 : entry false policyW740k17h17 17 17 113253 94381 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_3 : entry false policyW740k17h17 17 17 94381 82786 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_4 : entry false policyW740k17h17 17 17 82786 75920 4 1999 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_5 : entry false policyW740k17h17 17 17 75920 68171 4 1141293 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_6 : entry false policyW740k17h17 17 17 68171 62268 4 1052793 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_7 : entry false policyW740k17h17 17 17 62268 57831 4 1000955 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_8 : entry false policyW740k17h17 17 17 57831 54641 4 964725 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_9 : entry false policyW740k17h17 17 17 54641 52384 4 937819 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_10 : entry false policyW740k17h17 17 17 52384 50757 4 918305 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_11 : entry false policyW740k17h17 17 17 50757 49657 4 903975 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_12 : entry false policyW740k17h17 17 17 49657 48860 4 894157 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_13 : entry false policyW740k17h17 17 17 48860 48190 4 886973 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_14 : entry false policyW740k17h17 17 17 48190 47738 4 880891 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_15 : entry false policyW740k17h17 17 17 47738 47413 4 876763 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_16 : entry false policyW740k17h17 17 17 47413 47135 4 873783 0 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_18 : entry false policyW740k17h17 17 17 47135 44209 4 871225 0 49595 = true := by
  decide +kernel

private theorem partW740k17h17_19 : entry false policyW740k17h17 17 17 44209 42427 4 843839 0 49595 = true := by
  decide +kernel

private theorem partW740k17h17_20 : entry false policyW740k17h17 17 17 42427 41329 4 826715 0 49595 = true := by
  decide +kernel

private theorem partW740k17h17_21 : entry false policyW740k17h17 17 17 41329 40636 4 815983 0 49595 = true := by
  decide +kernel

private theorem partW740k17h17_22 : entry false policyW740k17h17 17 17 40636 40261 4 809137 0 49595 = true := by
  decide +kernel

private theorem partW740k17h17_23 : entry false policyW740k17h17 17 17 40261 40010 4 805407 0 49595 = true := by
  decide +kernel

private theorem partW740k17h17_25 : entry false policyW740k17h17 17 17 40010 38381 4 802901 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_26 : entry false policyW740k17h17 17 17 38381 36990 5 786445 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_27 : entry false policyW740k17h17 17 17 36990 35704 5 772113 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_28 : entry false policyW740k17h17 17 17 35704 34532 5 758623 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_29 : entry false policyW740k17h17 17 17 34532 33472 5 746113 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_30 : entry false policyW740k17h17 17 17 33472 32483 5 734617 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_31 : entry false policyW740k17h17 17 17 32483 31596 5 723723 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_32 : entry false policyW740k17h17 17 17 31596 30778 5 713813 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_33 : entry false policyW740k17h17 17 17 30778 30004 5 704549 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_34 : entry false policyW740k17h17 17 17 30004 29115 4 695668 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_35 : entry false policyW740k17h17 17 17 29115 27050 4 685326 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_36 : entry false policyW740k17h17 17 17 27050 22217 4 660676 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_37 : entry false policyW740k17h17 17 17 22217 10505 4 599016 0 24797 = true := by
  decide +kernel

private theorem partW740k17h17_38 : entry false policyW740k17h17 17 17 10505 0 2 412776 0 24797 = true := by
  decide +kernel

private theorem chainW740k17h17_27 : ChainAt false policyW740k17h17 17 17 36990 0 24797 :=
  ChainAt.cons partW740k17h17_27 (ChainAt.cons partW740k17h17_28 (ChainAt.cons partW740k17h17_29 (ChainAt.cons partW740k17h17_30 (ChainAt.cons partW740k17h17_31 (ChainAt.cons partW740k17h17_32 (ChainAt.cons partW740k17h17_33 (ChainAt.cons partW740k17h17_34 (ChainAt.cons partW740k17h17_35 (ChainAt.cons partW740k17h17_36 (ChainAt.cons partW740k17h17_37 (ChainAt.endAt partW740k17h17_38)))))))))))

private theorem partW740k17h17_39 : entry false policyW740k17h17 17 17 40010 39225 5 802901 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_40 : entry false policyW740k17h17 17 17 39225 38490 5 795015 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_41 : entry false policyW740k17h17 17 17 38490 37833 5 787557 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_42 : entry false policyW740k17h17 17 17 37833 37239 5 780831 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_43 : entry false policyW740k17h17 17 17 37239 36569 5 774699 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_44 : entry false policyW740k17h17 17 17 36569 35961 5 767723 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_45 : entry false policyW740k17h17 17 17 35961 35420 5 761337 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_46 : entry false policyW740k17h17 17 17 35420 34941 5 755611 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_47 : entry false policyW740k17h17 17 17 34941 34376 5 750503 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_48 : entry false policyW740k17h17 17 17 34376 33904 5 744433 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_49 : entry false policyW740k17h17 17 17 33904 33464 5 739323 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_50 : entry false policyW740k17h17 17 17 33464 32969 5 734529 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_51 : entry false policyW740k17h17 17 17 32969 32506 5 729097 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_52 : entry false policyW740k17h17 17 17 32506 32075 5 723979 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_53 : entry false policyW740k17h17 17 17 32075 31691 5 719181 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_54 : entry false policyW740k17h17 17 17 31691 31323 5 714881 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_55 : entry false policyW740k17h17 17 17 31323 30919 5 710735 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_56 : entry false policyW740k17h17 17 17 30919 30522 5 706153 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_57 : entry false policyW740k17h17 17 17 30522 30161 5 701623 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_58 : entry false policyW740k17h17 17 17 30161 29594 5 697479 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_59 : entry false policyW740k17h17 17 17 29594 28732 4 690918 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_60 : entry false policyW740k17h17 17 17 28732 26718 4 680822 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_61 : entry false policyW740k17h17 17 17 26718 21927 4 656626 24797 49595 = true := by
  decide +kernel

private theorem partW740k17h17_62 : entry false policyW740k17h17 17 17 21927 9900 4 595112 24797 49595 = true := by
  decide +kernel

private theorem chainW740k17h17_63 : ChainAt false policyW740k17h17 17 17 9900 24797 49595 :=
  ChainAt.close (by decide +kernel : min 49595 (Maple.exteriorCost 9900) < 24797)

private theorem chainW740k17h17_55 : ChainAt false policyW740k17h17 17 17 31323 24797 49595 :=
  ChainAt.cons partW740k17h17_55 (ChainAt.cons partW740k17h17_56 (ChainAt.cons partW740k17h17_57 (ChainAt.cons partW740k17h17_58 (ChainAt.cons partW740k17h17_59 (ChainAt.cons partW740k17h17_60 (ChainAt.cons partW740k17h17_61 (ChainAt.cons partW740k17h17_62 (chainW740k17h17_63))))))))

private theorem chainW740k17h17_41 : ChainAt false policyW740k17h17 17 17 38490 24797 49595 :=
  ChainAt.cons partW740k17h17_41 (ChainAt.cons partW740k17h17_42 (ChainAt.cons partW740k17h17_43 (ChainAt.cons partW740k17h17_44 (ChainAt.cons partW740k17h17_45 (ChainAt.cons partW740k17h17_46 (ChainAt.cons partW740k17h17_47 (ChainAt.cons partW740k17h17_48 (ChainAt.cons partW740k17h17_49 (ChainAt.cons partW740k17h17_50 (ChainAt.cons partW740k17h17_51 (ChainAt.cons partW740k17h17_52 (ChainAt.cons partW740k17h17_53 (ChainAt.cons partW740k17h17_54 (chainW740k17h17_55))))))))))))))

private theorem chainW740k17h17_24 : ChainAt false policyW740k17h17 17 17 40010 0 49595 :=
  ChainAt.split (mid:=24797) (ChainAt.cons partW740k17h17_25 (ChainAt.cons partW740k17h17_26 (chainW740k17h17_27))) (ChainAt.cons partW740k17h17_39 (ChainAt.cons partW740k17h17_40 (chainW740k17h17_41)))

private theorem partW740k17h17_64 : entry false policyW740k17h17 17 17 47135 45781 4 871225 49595 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_65 : entry false policyW740k17h17 17 17 45781 44791 4 858661 49595 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_66 : entry false policyW740k17h17 17 17 44791 44012 4 849357 49595 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_67 : entry false policyW740k17h17 17 17 44012 43308 4 841963 49595 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_68 : entry false policyW740k17h17 17 17 43308 42726 4 835225 49595 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_69 : entry false policyW740k17h17 17 17 42726 42258 4 829613 49595 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_70 : entry false policyW740k17h17 17 17 42258 41916 4 825073 49595 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_71 : entry false policyW740k17h17 17 17 41916 41667 4 821737 49595 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_73 : entry false policyW740k17h17 17 17 41667 40072 5 819301 49595 68363 = true := by
  decide +kernel

private theorem partW740k17h17_74 : entry false policyW740k17h17 17 17 40072 38467 5 803521 49595 68363 = true := by
  decide +kernel

private theorem partW740k17h17_75 : entry false policyW740k17h17 17 17 38467 36851 5 787323 49595 68363 = true := by
  decide +kernel

private theorem partW740k17h17_76 : entry false policyW740k17h17 17 17 36851 35035 5 770667 49595 68363 = true := by
  decide +kernel

private theorem partW740k17h17_77 : entry false policyW740k17h17 17 17 35035 33035 5 751507 49595 68363 = true := by
  decide +kernel

private theorem partW740k17h17_78 : entry false policyW740k17h17 17 17 33035 30860 5 729823 49595 68363 = true := by
  decide +kernel

private theorem partW740k17h17_79 : entry false policyW740k17h17 17 17 30860 27961 5 705483 49595 68363 = true := by
  decide +kernel

private theorem partW740k17h17_80 : entry false policyW740k17h17 17 17 27961 23162 4 671662 49595 68363 = true := by
  decide +kernel

private theorem chainW740k17h17_81 : ChainAt false policyW740k17h17 17 17 23162 49595 68363 :=
  ChainAt.close (by decide +kernel : min 68363 (Maple.exteriorCost 23162) < 49595)

private theorem chainW740k17h17_73 : ChainAt false policyW740k17h17 17 17 41667 49595 68363 :=
  ChainAt.cons partW740k17h17_73 (ChainAt.cons partW740k17h17_74 (ChainAt.cons partW740k17h17_75 (ChainAt.cons partW740k17h17_76 (ChainAt.cons partW740k17h17_77 (ChainAt.cons partW740k17h17_78 (ChainAt.cons partW740k17h17_79 (ChainAt.cons partW740k17h17_80 (chainW740k17h17_81))))))))

private theorem partW740k17h17_82 : entry false policyW740k17h17 17 17 41667 38637 5 819301 68363 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_83 : entry false policyW740k17h17 17 17 38637 34260 5 789053 68363 1000000 = true := by
  decide +kernel

private theorem partW740k17h17_84 : entry false policyW740k17h17 17 17 34260 27909 5 743181 68363 1000000 = true := by
  decide +kernel

private theorem chainW740k17h17_85 : ChainAt false policyW740k17h17 17 17 27909 68363 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 27909) < 68363)

private theorem chainW740k17h17_82 : ChainAt false policyW740k17h17 17 17 41667 68363 1000000 :=
  ChainAt.cons partW740k17h17_82 (ChainAt.cons partW740k17h17_83 (ChainAt.cons partW740k17h17_84 (chainW740k17h17_85)))

private theorem chainW740k17h17_72 : ChainAt false policyW740k17h17 17 17 41667 49595 1000000 :=
  ChainAt.split (mid:=68363) (chainW740k17h17_73) (chainW740k17h17_82)

private theorem chainW740k17h17_17 : ChainAt false policyW740k17h17 17 17 47135 0 1000000 :=
  ChainAt.split (mid:=49595) (ChainAt.cons partW740k17h17_18 (ChainAt.cons partW740k17h17_19 (ChainAt.cons partW740k17h17_20 (ChainAt.cons partW740k17h17_21 (ChainAt.cons partW740k17h17_22 (ChainAt.cons partW740k17h17_23 (chainW740k17h17_24))))))) (ChainAt.cons partW740k17h17_64 (ChainAt.cons partW740k17h17_65 (ChainAt.cons partW740k17h17_66 (ChainAt.cons partW740k17h17_67 (ChainAt.cons partW740k17h17_68 (ChainAt.cons partW740k17h17_69 (ChainAt.cons partW740k17h17_70 (ChainAt.cons partW740k17h17_71 (chainW740k17h17_72)))))))))

private theorem chainW740k17h17_13 : ChainAt false policyW740k17h17 17 17 48860 0 1000000 :=
  ChainAt.cons partW740k17h17_13 (ChainAt.cons partW740k17h17_14 (ChainAt.cons partW740k17h17_15 (ChainAt.cons partW740k17h17_16 (chainW740k17h17_17))))

private theorem coverW740k17h17 : Covers false policyW740k17h17 17 17 :=
  ChainAt.cons partW740k17h17_0 (ChainAt.cons partW740k17h17_1 (ChainAt.cons partW740k17h17_2 (ChainAt.cons partW740k17h17_3 (ChainAt.cons partW740k17h17_4 (ChainAt.cons partW740k17h17_5 (ChainAt.cons partW740k17h17_6 (ChainAt.cons partW740k17h17_7 (ChainAt.cons partW740k17h17_8 (ChainAt.cons partW740k17h17_9 (ChainAt.cons partW740k17h17_10 (ChainAt.cons partW740k17h17_11 (ChainAt.cons partW740k17h17_12 (chainW740k17h17_13)))))))))))))

theorem rangeW740k17h17 : Section false 740 769 17 17 :=
  section_of (p:=8434) (u:=96393) (P:=37169) coverW740k17h17 tollW740k17h17 gainW740k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrownCheck
