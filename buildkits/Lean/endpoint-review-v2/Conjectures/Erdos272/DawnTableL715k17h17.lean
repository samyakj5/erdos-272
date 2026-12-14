module

public import Conjectures.Erdos272.DawnLiteChain

/-! Refined column bounds for boards 715 to 739, witness sizes 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.DawnLiteCheck
open Conjectures.Erdos272.ShortBound.DawnCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL715k17h17 : Mid.Policy := ⟨715, 739, 8, 5, 8711, 99177, false⟩

private theorem gainL715k17h17 : WorstPoint.Gram.checkGain true 16 40403 715 25 = true := by
  decide +kernel

private theorem tollL715k17h17 : WorstPoint.hitToll policyL715k17h17 17 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partL715k17h17_0 : entry false policyL715k17h17 17 17 254000 136796 4 999 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_1 : entry false policyL715k17h17 17 17 136796 112743 4 1482639 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_2 : entry false policyL715k17h17 17 17 112743 92526 4 1346291 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_3 : entry false policyL715k17h17 17 17 92526 79490 4 1219925 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_4 : entry false policyL715k17h17 17 17 79490 71126 4 1130961 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_5 : entry false policyL715k17h17 17 17 71126 65236 4 1069981 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_6 : entry false policyL715k17h17 17 17 65236 60963 4 1024855 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_7 : entry false policyL715k17h17 17 17 60963 57929 4 990829 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_8 : entry false policyL715k17h17 17 17 57929 55775 4 965939 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_9 : entry false policyL715k17h17 17 17 55775 54174 4 947871 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_10 : entry false policyL715k17h17 17 17 54174 53085 4 934215 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_11 : entry false policyL715k17h17 17 17 53085 52345 4 924809 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_12 : entry false policyL715k17h17 17 17 52345 51833 4 918363 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_13 : entry false policyL715k17h17 17 17 51833 51440 4 913877 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_14 : entry false policyL715k17h17 17 17 51440 51166 4 910417 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_15 : entry false policyL715k17h17 17 17 51166 50835 4 907999 0 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_17 : entry false policyL715k17h17 17 17 50835 47676 4 905067 0 53721 = true := by
  decide +kernel

private theorem partL715k17h17_18 : entry false policyL715k17h17 17 17 47676 45902 4 876595 0 53721 = true := by
  decide +kernel

private theorem partL715k17h17_19 : entry false policyL715k17h17 17 17 45902 44742 4 860193 0 53721 = true := by
  decide +kernel

private theorem partL715k17h17_20 : entry false policyL715k17h17 17 17 44742 43984 4 849295 0 53721 = true := by
  decide +kernel

private theorem partL715k17h17_21 : entry false policyL715k17h17 17 17 43984 43567 4 842097 0 53721 = true := by
  decide +kernel

private theorem partL715k17h17_22 : entry false policyL715k17h17 17 17 43567 43323 4 838111 0 53721 = true := by
  decide +kernel

private theorem partL715k17h17_24 : entry false policyL715k17h17 17 17 43323 41635 4 835769 0 26860 = true := by
  decide +kernel

private theorem partL715k17h17_25 : entry false policyL715k17h17 17 17 41635 40563 5 819389 0 26860 = true := by
  decide +kernel

private theorem partL715k17h17_26 : entry false policyL715k17h17 17 17 40563 39123 4 808812 0 26860 = true := by
  decide +kernel

private theorem partL715k17h17_27 : entry false policyL715k17h17 17 17 39123 36094 4 794382 0 26860 = true := by
  decide +kernel

private theorem partL715k17h17_28 : entry false policyL715k17h17 17 17 36094 29581 4 763138 0 26860 = true := by
  decide +kernel

private theorem partL715k17h17_29 : entry false policyL715k17h17 17 17 29581 15305 4 691166 0 26860 = true := by
  decide +kernel

private theorem partL715k17h17_30 : entry false policyL715k17h17 17 17 15305 0 2 498054 0 26860 = true := by
  decide +kernel

private theorem chainL715k17h17_27 : ChainAt false policyL715k17h17 17 17 39123 0 26860 :=
  ChainAt.cons partL715k17h17_27 (ChainAt.cons partL715k17h17_28 (ChainAt.cons partL715k17h17_29 (ChainAt.endAt partL715k17h17_30)))

private theorem partL715k17h17_31 : entry false policyL715k17h17 17 17 43323 42675 4 835769 26860 53721 = true := by
  decide +kernel

private theorem partL715k17h17_32 : entry false policyL715k17h17 17 17 42675 42122 4 829518 26860 53721 = true := by
  decide +kernel

private theorem partL715k17h17_33 : entry false policyL715k17h17 17 17 42122 41007 4 824146 26860 53721 = true := by
  decide +kernel

private theorem partL715k17h17_34 : entry false policyL715k17h17 17 17 41007 38568 4 813208 26860 53721 = true := by
  decide +kernel

private theorem partL715k17h17_35 : entry false policyL715k17h17 17 17 38568 33339 4 788750 26860 53721 = true := by
  decide +kernel

private theorem partL715k17h17_36 : entry false policyL715k17h17 17 17 33339 22041 4 733560 26860 53721 = true := by
  decide +kernel

private theorem partL715k17h17_37 : entry false policyL715k17h17 17 17 22041 0 3 597050 26860 53721 = true := by
  decide +kernel

private theorem chainL715k17h17_34 : ChainAt false policyL715k17h17 17 17 41007 26860 53721 :=
  ChainAt.cons partL715k17h17_34 (ChainAt.cons partL715k17h17_35 (ChainAt.cons partL715k17h17_36 (ChainAt.endAt partL715k17h17_37)))

private theorem chainL715k17h17_23 : ChainAt false policyL715k17h17 17 17 43323 0 53721 :=
  ChainAt.split (mid:=26860) (ChainAt.cons partL715k17h17_24 (ChainAt.cons partL715k17h17_25 (ChainAt.cons partL715k17h17_26 (chainL715k17h17_27)))) (ChainAt.cons partL715k17h17_31 (ChainAt.cons partL715k17h17_32 (ChainAt.cons partL715k17h17_33 (chainL715k17h17_34))))

private theorem partL715k17h17_38 : entry false policyL715k17h17 17 17 50835 49434 4 905067 53721 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_39 : entry false policyL715k17h17 17 17 49434 48423 4 892553 53721 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_40 : entry false policyL715k17h17 17 17 48423 47661 4 883411 53721 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_41 : entry false policyL715k17h17 17 17 47661 47102 4 876457 53721 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_42 : entry false policyL715k17h17 17 17 47102 46656 4 871321 53721 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_43 : entry false policyL715k17h17 17 17 46656 46340 4 867203 53721 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_44 : entry false policyL715k17h17 17 17 46340 45972 4 864271 53721 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_45 : entry false policyL715k17h17 17 17 45972 45681 4 860845 53721 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_47 : entry false policyL715k17h17 17 17 45681 44214 4 858127 53721 74844 = true := by
  decide +kernel

private theorem partL715k17h17_48 : entry false policyL715k17h17 17 17 44214 42932 4 844286 53721 74844 = true := by
  decide +kernel

private theorem partL715k17h17_49 : entry false policyL715k17h17 17 17 42932 40188 4 832002 53721 74844 = true := by
  decide +kernel

private theorem partL715k17h17_50 : entry false policyL715k17h17 17 17 40188 34277 4 805078 53721 74844 = true := by
  decide +kernel

private theorem partL715k17h17_51 : entry false policyL715k17h17 17 17 34277 20778 4 743762 53721 74844 = true := by
  decide +kernel

private theorem chainL715k17h17_52 : ChainAt false policyL715k17h17 17 17 20778 53721 74844 :=
  ChainAt.close (by decide +kernel : min 74844 (Maple.exteriorCost 20778) < 53721)

private theorem chainL715k17h17_48 : ChainAt false policyL715k17h17 17 17 44214 53721 74844 :=
  ChainAt.cons partL715k17h17_48 (ChainAt.cons partL715k17h17_49 (ChainAt.cons partL715k17h17_50 (ChainAt.cons partL715k17h17_51 (chainL715k17h17_52))))

private theorem partL715k17h17_53 : entry false policyL715k17h17 17 17 45681 43149 5 858127 74844 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_54 : entry false policyL715k17h17 17 17 43149 37709 4 834094 74844 1000000 = true := by
  decide +kernel

private theorem partL715k17h17_55 : entry false policyL715k17h17 17 17 37709 24109 4 779954 74844 1000000 = true := by
  decide +kernel

private theorem chainL715k17h17_56 : ChainAt false policyL715k17h17 17 17 24109 74844 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 24109) < 74844)

private theorem chainL715k17h17_54 : ChainAt false policyL715k17h17 17 17 43149 74844 1000000 :=
  ChainAt.cons partL715k17h17_54 (ChainAt.cons partL715k17h17_55 (chainL715k17h17_56))

private theorem chainL715k17h17_46 : ChainAt false policyL715k17h17 17 17 45681 53721 1000000 :=
  ChainAt.split (mid:=74844) (ChainAt.cons partL715k17h17_47 (chainL715k17h17_48)) (ChainAt.cons partL715k17h17_53 (chainL715k17h17_54))

private theorem chainL715k17h17_16 : ChainAt false policyL715k17h17 17 17 50835 0 1000000 :=
  ChainAt.split (mid:=53721) (ChainAt.cons partL715k17h17_17 (ChainAt.cons partL715k17h17_18 (ChainAt.cons partL715k17h17_19 (ChainAt.cons partL715k17h17_20 (ChainAt.cons partL715k17h17_21 (ChainAt.cons partL715k17h17_22 (chainL715k17h17_23))))))) (ChainAt.cons partL715k17h17_38 (ChainAt.cons partL715k17h17_39 (ChainAt.cons partL715k17h17_40 (ChainAt.cons partL715k17h17_41 (ChainAt.cons partL715k17h17_42 (ChainAt.cons partL715k17h17_43 (ChainAt.cons partL715k17h17_44 (ChainAt.cons partL715k17h17_45 (chainL715k17h17_46)))))))))

private theorem chainL715k17h17_13 : ChainAt false policyL715k17h17 17 17 51833 0 1000000 :=
  ChainAt.cons partL715k17h17_13 (ChainAt.cons partL715k17h17_14 (ChainAt.cons partL715k17h17_15 (chainL715k17h17_16)))

private theorem coverL715k17h17 : Covers false policyL715k17h17 17 17 :=
  ChainAt.cons partL715k17h17_0 (ChainAt.cons partL715k17h17_1 (ChainAt.cons partL715k17h17_2 (ChainAt.cons partL715k17h17_3 (ChainAt.cons partL715k17h17_4 (ChainAt.cons partL715k17h17_5 (ChainAt.cons partL715k17h17_6 (ChainAt.cons partL715k17h17_7 (ChainAt.cons partL715k17h17_8 (ChainAt.cons partL715k17h17_9 (ChainAt.cons partL715k17h17_10 (ChainAt.cons partL715k17h17_11 (ChainAt.cons partL715k17h17_12 (chainL715k17h17_13)))))))))))))

theorem rangeL715k17h17 : Section 715 739 17 17 :=
  section_of (p:=8711) (u:=99177) (P:=40403) coverL715k17h17 tollL715k17h17 gainL715k17h17
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.DawnLiteCheck
