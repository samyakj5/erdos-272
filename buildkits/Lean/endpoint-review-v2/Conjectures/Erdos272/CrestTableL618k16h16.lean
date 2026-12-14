module

public import Conjectures.Erdos272.CrestLiteChain

/-! Refined column bounds for boards 618 to 631, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestLiteCheck
open Conjectures.Erdos272.ShortBound.CrestCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyL618k16h16 : Mid.Policy := ⟨618, 631, 8, 5, 9179, 100032, false⟩

private theorem gainL618k16h16 : WorstPoint.Gram.checkGain true 15 36867 618 14 = true := by
  decide +kernel

private theorem tollL618k16h16 : WorstPoint.crestToll policyL618k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL618k16h16_0 : entry false policyL618k16h16 16 16 254000 149954 3 999 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_1 : entry false policyL618k16h16 16 16 149954 126487 3 1552467 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_2 : entry false policyL618k16h16 16 16 126487 113332 4 1426113 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_3 : entry false policyL618k16h16 16 16 113332 97660 4 1350105 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_4 : entry false policyL618k16h16 16 16 97660 86295 4 1253535 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_5 : entry false policyL618k16h16 16 16 86295 78326 4 1178553 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_6 : entry false policyL618k16h16 16 16 78326 72565 4 1122983 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_7 : entry false policyL618k16h16 16 16 72565 68417 4 1081027 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_8 : entry false policyL618k16h16 16 16 68417 65258 4 1049777 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_9 : entry false policyL618k16h16 16 16 65258 63030 4 1025337 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_10 : entry false policyL618k16h16 16 16 63030 61481 4 1007743 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_11 : entry false policyL618k16h16 16 16 61481 60370 4 995327 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_12 : entry false policyL618k16h16 16 16 60370 59586 4 986325 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_13 : entry false policyL618k16h16 16 16 59586 58956 4 979921 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_14 : entry false policyL618k16h16 16 16 58956 58522 4 974747 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_15 : entry false policyL618k16h16 16 16 58522 58197 4 971165 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_16 : entry false policyL618k16h16 16 16 58197 57968 4 968475 0 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_18 : entry false policyL618k16h16 16 16 57968 54192 4 966573 0 61786 = true := by
  decide +kernel

private theorem partL618k16h16_19 : entry false policyL618k16h16 16 16 54192 52023 4 934679 0 61786 = true := by
  decide +kernel

private theorem partL618k16h16_20 : entry false policyL618k16h16 16 16 52023 50639 4 915855 0 61786 = true := by
  decide +kernel

private theorem partL618k16h16_21 : entry false policyL618k16h16 16 16 50639 49863 4 903637 0 61786 = true := by
  decide +kernel

private theorem partL618k16h16_22 : entry false policyL618k16h16 16 16 49863 49429 4 896713 0 61786 = true := by
  decide +kernel

private theorem partL618k16h16_23 : entry false policyL618k16h16 16 16 49429 49189 4 892817 0 61786 = true := by
  decide +kernel

private theorem partL618k16h16_25 : entry false policyL618k16h16 16 16 49189 47119 4 890655 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_26 : entry false policyL618k16h16 16 16 47119 45832 4 871789 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_27 : entry false policyL618k16h16 16 16 45832 45089 4 859849 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_28 : entry false policyL618k16h16 16 16 45089 44659 4 852879 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_29 : entry false policyL618k16h16 16 16 44659 44176 4 911739760556 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_30 : entry false policyL618k16h16 16 16 44176 43356 4 913943758176 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_31 : entry false policyL618k16h16 16 16 43356 41924 4 917689754084 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_32 : entry false policyL618k16h16 16 16 41924 39413 4 924251746776 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_33 : entry false policyL618k16h16 16 16 39413 35084 4 935819733438 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_34 : entry false policyL618k16h16 16 16 35084 27531 4 955945708684 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_35 : entry false policyL618k16h16 16 16 27531 12732 4 667210 0 30893 = true := by
  decide +kernel

private theorem partL618k16h16_36 : entry false policyL618k16h16 16 16 12732 0 2 454856 0 30893 = true := by
  decide +kernel

private theorem chainL618k16h16_27 : ChainAt false policyL618k16h16 16 16 45832 0 30893 :=
  ChainAt.cons partL618k16h16_27 (ChainAt.cons partL618k16h16_28 (ChainAt.cons partL618k16h16_29 (ChainAt.cons partL618k16h16_30 (ChainAt.cons partL618k16h16_31 (ChainAt.cons partL618k16h16_32 (ChainAt.cons partL618k16h16_33 (ChainAt.cons partL618k16h16_34 (ChainAt.cons partL618k16h16_35 (ChainAt.endAt partL618k16h16_36)))))))))

private theorem partL618k16h16_37 : entry false policyL618k16h16 16 16 49189 47058 4 802657 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_38 : entry false policyL618k16h16 16 16 47058 45586 4 779161 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_39 : entry false policyL618k16h16 16 16 45586 44690 4 762471 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_40 : entry false policyL618k16h16 16 16 44690 44122 4 752113 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_41 : entry false policyL618k16h16 16 16 44122 43598 4 793655539116 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_42 : entry false policyL618k16h16 16 16 43598 42674 4 795999535270 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_43 : entry false policyL618k16h16 16 16 42674 41099 4 800137528348 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_44 : entry false policyL618k16h16 16 16 41099 38268 4 807213516138 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_45 : entry false policyL618k16h16 16 16 38268 33149 4 672720 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_46 : entry false policyL618k16h16 16 16 33149 21803 4 601074 30893 61786 = true := by
  decide +kernel

private theorem partL618k16h16_47 : entry false policyL618k16h16 16 16 21803 0 3 390138 30893 61786 = true := by
  decide +kernel

private theorem chainL618k16h16_39 : ChainAt false policyL618k16h16 16 16 45586 30893 61786 :=
  ChainAt.cons partL618k16h16_39 (ChainAt.cons partL618k16h16_40 (ChainAt.cons partL618k16h16_41 (ChainAt.cons partL618k16h16_42 (ChainAt.cons partL618k16h16_43 (ChainAt.cons partL618k16h16_44 (ChainAt.cons partL618k16h16_45 (ChainAt.cons partL618k16h16_46 (ChainAt.endAt partL618k16h16_47))))))))

private theorem chainL618k16h16_24 : ChainAt false policyL618k16h16 16 16 49189 0 61786 :=
  ChainAt.split (mid:=30893) (ChainAt.cons partL618k16h16_25 (ChainAt.cons partL618k16h16_26 (chainL618k16h16_27))) (ChainAt.cons partL618k16h16_37 (ChainAt.cons partL618k16h16_38 (chainL618k16h16_39)))

private theorem partL618k16h16_48 : entry false policyL618k16h16 16 16 57968 53812 4 796763 61786 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_49 : entry false policyL618k16h16 16 16 53812 50434 4 745125 61786 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_50 : entry false policyL618k16h16 16 16 50434 47535 4 699733 61786 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_51 : entry false policyL618k16h16 16 16 47535 44714 5 657689 61786 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_52 : entry false policyL618k16h16 16 16 44714 41042 5 613301 61786 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_53 : entry false policyL618k16h16 16 16 41042 34237 4 548574 61786 1000000 = true := by
  decide +kernel

private theorem partL618k16h16_54 : entry false policyL618k16h16 16 16 34237 16726 4 718891108222 61786 1000000 = true := by
  decide +kernel

private theorem chainL618k16h16_55 : ChainAt false policyL618k16h16 16 16 16726 61786 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 16726) < 61786)

private theorem chainL618k16h16_17 : ChainAt false policyL618k16h16 16 16 57968 0 1000000 :=
  ChainAt.split (mid:=61786) (ChainAt.cons partL618k16h16_18 (ChainAt.cons partL618k16h16_19 (ChainAt.cons partL618k16h16_20 (ChainAt.cons partL618k16h16_21 (ChainAt.cons partL618k16h16_22 (ChainAt.cons partL618k16h16_23 (chainL618k16h16_24))))))) (ChainAt.cons partL618k16h16_48 (ChainAt.cons partL618k16h16_49 (ChainAt.cons partL618k16h16_50 (ChainAt.cons partL618k16h16_51 (ChainAt.cons partL618k16h16_52 (ChainAt.cons partL618k16h16_53 (ChainAt.cons partL618k16h16_54 (chainL618k16h16_55))))))))

private theorem chainL618k16h16_13 : ChainAt false policyL618k16h16 16 16 59586 0 1000000 :=
  ChainAt.cons partL618k16h16_13 (ChainAt.cons partL618k16h16_14 (ChainAt.cons partL618k16h16_15 (ChainAt.cons partL618k16h16_16 (chainL618k16h16_17))))

private theorem coverL618k16h16 : Covers false policyL618k16h16 16 16 :=
  ChainAt.cons partL618k16h16_0 (ChainAt.cons partL618k16h16_1 (ChainAt.cons partL618k16h16_2 (ChainAt.cons partL618k16h16_3 (ChainAt.cons partL618k16h16_4 (ChainAt.cons partL618k16h16_5 (ChainAt.cons partL618k16h16_6 (ChainAt.cons partL618k16h16_7 (ChainAt.cons partL618k16h16_8 (ChainAt.cons partL618k16h16_9 (ChainAt.cons partL618k16h16_10 (ChainAt.cons partL618k16h16_11 (ChainAt.cons partL618k16h16_12 (chainL618k16h16_13)))))))))))))

theorem rangeL618k16h16 : Section 618 631 16 16 :=
  section_of (p:=9179) (u:=100032) (P:=36867) coverL618k16h16 tollL618k16h16 gainL618k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestLiteCheck
