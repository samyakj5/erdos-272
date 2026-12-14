module

public import Conjectures.Erdos272.JetCheck

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 438 to 449, witness sizes 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL438k13h13 : Mid.Policy := ⟨438, 449, 39, 13, 11329, 100502, false⟩

private theorem gainL438k13h13 : WorstPoint.Gram.checkGain true 12 27497 438 12 = true := by
  decide +kernel

private theorem tollL438k13h13 : WorstPoint.crestToll policyL438k13h13 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL438k13h13_1 : entry false policyL438k13h13 13 13 254000 243015 2 1999 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_2 : entry false policyL438k13h13 13 13 243015 240727 2 1976865 0 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_4 : entry false policyL438k13h13 13 13 240727 225004 3 1967559 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_5 : entry false policyL438k13h13 13 13 225004 214964 3 5051907435 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_6 : entry false policyL438k13h13 13 13 214964 207388 3 5051864621 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_7 : entry false policyL438k13h13 13 13 207388 201287 3 5051831647 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_8 : entry false policyL438k13h13 13 13 201287 196678 3 5051804653 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_9 : entry false policyL438k13h13 13 13 196678 191311 3 5049783985 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_10 : entry false policyL438k13h13 13 13 191311 188472 3 5051759617 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_11 : entry false policyL438k13h13 13 13 188472 186412 3 5049746585 0 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_13 : entry false policyL438k13h13 13 13 186412 173136 3 4649736669 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_14 : entry false policyL438k13h13 13 13 173136 159942 3 4649674035 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_15 : entry false policyL438k13h13 13 13 159942 148870 3 4449609159 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_16 : entry false policyL438k13h13 13 13 148870 140150 3 4249552597 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_17 : entry false policyL438k13h13 13 13 140150 132395 3 4249506715 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_18 : entry false policyL438k13h13 13 13 132395 126835 3 4249464695 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_19 : entry false policyL438k13h13 13 13 126835 122118 3 4251433809 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_20 : entry false policyL438k13h13 13 13 122118 112997 3 4251407067 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_21 : entry false policyL438k13h13 13 13 112997 103430 3 4251353853 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_22 : entry false policyL438k13h13 13 13 103430 95752 3 4251295673 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_23 : entry false policyL438k13h13 13 13 95752 90078 3 4251247005 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_24 : entry false policyL438k13h13 13 13 90078 85467 4 4251209771 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_25 : entry false policyL438k13h13 13 13 85467 81395 4 4271178661 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_26 : entry false policyL438k13h13 13 13 81395 78368 4 4271150465 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_27 : entry false policyL438k13h13 13 13 78368 76032 4 4271129043 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_28 : entry false policyL438k13h13 13 13 76032 74058 4 4271112229 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_29 : entry false policyL438k13h13 13 13 74058 72766 4 4271097815 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_30 : entry false policyL438k13h13 13 13 72766 71653 4 4271088279 0 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_32 : entry false policyL438k13h13 13 13 71653 62864 4 4073079797 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_33 : entry false policyL438k13h13 13 13 62864 55924 4 4073011981 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_34 : entry false policyL438k13h13 13 13 55924 50799 4 4072955005 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_35 : entry false policyL438k13h13 13 13 50799 46734 4 4072910619 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_36 : entry false policyL438k13h13 13 13 46734 43483 4 4092873815 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_37 : entry false policyL438k13h13 13 13 43483 41190 4 4092843197 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_38 : entry false policyL438k13h13 13 13 41190 39260 4 4092820907 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_39 : entry false policyL438k13h13 13 13 39260 38022 4 4092801659 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_40 : entry false policyL438k13h13 13 13 38022 37072 4 4092789063 0 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_42 : entry false policyL438k13h13 13 13 37072 31346 4 3892779057 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_43 : entry false policyL438k13h13 13 13 31346 27500 4 3692716887 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_44 : entry false policyL438k13h13 13 13 27500 24774 4 3692672019 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_45 : entry false policyL438k13h13 13 13 24774 21054 4 2842005684637434 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_46 : entry false policyL438k13h13 13 13 21054 12035 4 2032004064587432 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_47 : entry false policyL438k13h13 13 13 12035 0 2 90000180443908 0 31250 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_48 : entry false policyL438k13h13 13 13 37072 31855 4 4094660713 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_49 : entry false policyL438k13h13 13 13 31855 28305 4 4094585003 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_50 : entry false policyL438k13h13 13 13 28305 23185 4 1972003944524210 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_51 : entry false policyL438k13h13 13 13 23185 8643 4 1208002416422074 31250 62500 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL438k13h13_52 : ChainAt false policyL438k13h13 13 13 8643 31250 62500 :=
  ChainAt.close (by decide +kernel : min 62500 (Maple.exteriorCost 8643) < 31250)

private theorem chainL438k13h13_41 : ChainAt false policyL438k13h13 13 13 37072 0 62500 :=
  ChainAt.split (mid:=31250) (ChainAt.cons partL438k13h13_42 (ChainAt.cons partL438k13h13_43 (ChainAt.cons partL438k13h13_44 (ChainAt.cons partL438k13h13_45 (ChainAt.cons partL438k13h13_46 (ChainAt.endAt partL438k13h13_47)))))) (ChainAt.cons partL438k13h13_48 (ChainAt.cons partL438k13h13_49 (ChainAt.cons partL438k13h13_50 (ChainAt.cons partL438k13h13_51 (chainL438k13h13_52)))))

private theorem partL438k13h13_53 : entry false policyL438k13h13 13 13 71653 60899 4 4672948353 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_54 : entry false policyL438k13h13 13 13 60899 52819 4 4672834681 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_55 : entry false policyL438k13h13 13 13 52819 45381 4 4674735283 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_56 : entry false policyL438k13h13 13 13 45381 36427 4 4494626147 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_57 : entry false policyL438k13h13 13 13 36427 24936 4 4094447875 62500 125000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL438k13h13_58 : ChainAt false policyL438k13h13 13 13 24936 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 24936) < 62500)

private theorem chainL438k13h13_31 : ChainAt false policyL438k13h13 13 13 71653 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL438k13h13_32 (ChainAt.cons partL438k13h13_33 (ChainAt.cons partL438k13h13_34 (ChainAt.cons partL438k13h13_35 (ChainAt.cons partL438k13h13_36 (ChainAt.cons partL438k13h13_37 (ChainAt.cons partL438k13h13_38 (ChainAt.cons partL438k13h13_39 (ChainAt.cons partL438k13h13_40 (chainL438k13h13_41)))))))))) (ChainAt.cons partL438k13h13_53 (ChainAt.cons partL438k13h13_54 (ChainAt.cons partL438k13h13_55 (ChainAt.cons partL438k13h13_56 (ChainAt.cons partL438k13h13_57 (chainL438k13h13_58))))))

private theorem chainL438k13h13_27 : ChainAt false policyL438k13h13 13 13 78368 0 125000 :=
  ChainAt.cons partL438k13h13_27 (ChainAt.cons partL438k13h13_28 (ChainAt.cons partL438k13h13_29 (ChainAt.cons partL438k13h13_30 (chainL438k13h13_31))))

private theorem chainL438k13h13_13 : ChainAt false policyL438k13h13 13 13 186412 0 125000 :=
  ChainAt.cons partL438k13h13_13 (ChainAt.cons partL438k13h13_14 (ChainAt.cons partL438k13h13_15 (ChainAt.cons partL438k13h13_16 (ChainAt.cons partL438k13h13_17 (ChainAt.cons partL438k13h13_18 (ChainAt.cons partL438k13h13_19 (ChainAt.cons partL438k13h13_20 (ChainAt.cons partL438k13h13_21 (ChainAt.cons partL438k13h13_22 (ChainAt.cons partL438k13h13_23 (ChainAt.cons partL438k13h13_24 (ChainAt.cons partL438k13h13_25 (ChainAt.cons partL438k13h13_26 (chainL438k13h13_27))))))))))))))

private theorem partL438k13h13_59 : entry false policyL438k13h13 13 13 186412 168119 3 4849689917 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_60 : entry false policyL438k13h13 13 13 168119 151276 3 4651583435 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_61 : entry false policyL438k13h13 13 13 151276 133784 3 4651477403 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_62 : entry false policyL438k13h13 13 13 133784 115389 3 4451356285 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_63 : entry false policyL438k13h13 13 13 115389 102510 3 4651212923 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_64 : entry false policyL438k13h13 13 13 102510 90734 4 4653097903 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_65 : entry false policyL438k13h13 13 13 90734 77105 4 4852976963 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_66 : entry false policyL438k13h13 13 13 77105 60574 4 4874804101 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_67 : entry false policyL438k13h13 13 13 60574 38166 4 4874437877 125000 250000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL438k13h13_68 : ChainAt false policyL438k13h13 13 13 38166 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 38166) < 125000)

private theorem chainL438k13h13_59 : ChainAt false policyL438k13h13 13 13 186412 125000 250000 :=
  ChainAt.cons partL438k13h13_59 (ChainAt.cons partL438k13h13_60 (ChainAt.cons partL438k13h13_61 (ChainAt.cons partL438k13h13_62 (ChainAt.cons partL438k13h13_63 (ChainAt.cons partL438k13h13_64 (ChainAt.cons partL438k13h13_65 (ChainAt.cons partL438k13h13_66 (ChainAt.cons partL438k13h13_67 (chainL438k13h13_68)))))))))

private theorem chainL438k13h13_12 : ChainAt false policyL438k13h13 13 13 186412 0 250000 :=
  ChainAt.split (mid:=125000) (chainL438k13h13_13) (chainL438k13h13_59)

private theorem partL438k13h13_69 : entry false policyL438k13h13 13 13 240727 211653 3 1954703 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_70 : entry false policyL438k13h13 13 13 211653 198793 3 1784239 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_71 : entry false policyL438k13h13 13 13 198793 188752 3 5051706165 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_72 : entry false policyL438k13h13 13 13 188752 179574 3 5051637009 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_73 : entry false policyL438k13h13 13 13 179574 165054 3 5051569855 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_74 : entry false policyL438k13h13 13 13 165054 140927 3 4851453707 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_75 : entry false policyL438k13h13 13 13 140927 126044 3 1215517 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_76 : entry false policyL438k13h13 13 13 126044 109201 4 1021435 250000 500000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL438k13h13_77 : ChainAt false policyL438k13h13 13 13 109201 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 109201) < 250000)

private theorem chainL438k13h13_3 : ChainAt false policyL438k13h13 13 13 240727 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL438k13h13_4 (ChainAt.cons partL438k13h13_5 (ChainAt.cons partL438k13h13_6 (ChainAt.cons partL438k13h13_7 (ChainAt.cons partL438k13h13_8 (ChainAt.cons partL438k13h13_9 (ChainAt.cons partL438k13h13_10 (ChainAt.cons partL438k13h13_11 (chainL438k13h13_12))))))))) (ChainAt.cons partL438k13h13_69 (ChainAt.cons partL438k13h13_70 (ChainAt.cons partL438k13h13_71 (ChainAt.cons partL438k13h13_72 (ChainAt.cons partL438k13h13_73 (ChainAt.cons partL438k13h13_74 (ChainAt.cons partL438k13h13_75 (ChainAt.cons partL438k13h13_76 (chainL438k13h13_77)))))))))

private theorem partL438k13h13_78 : entry false policyL438k13h13 13 13 254000 218768 3 1999 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem partL438k13h13_79 : entry false policyL438k13h13 13 13 218768 181481 3 1712313 500000 1000000 = true := by
  exact Jet.certify (by decide +kernel)

private theorem chainL438k13h13_80 : ChainAt false policyL438k13h13 13 13 181481 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 181481) < 500000)

private theorem chainL438k13h13_0 : ChainAt false policyL438k13h13 13 13 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL438k13h13_1 (ChainAt.cons partL438k13h13_2 (chainL438k13h13_3))) (ChainAt.cons partL438k13h13_78 (ChainAt.cons partL438k13h13_79 (chainL438k13h13_80)))

private theorem coverL438k13h13 : Covers false policyL438k13h13 13 13 :=
  chainL438k13h13_0

theorem rangeL438k13h13 : Section 438 449 13 13 :=
  section_of (N:=438) (M:=449) (k:=13) (H:=13) (p:=11329) (u:=100502) (P:=27497) coverL438k13h13 tollL438k13h13 gainL438k13h13
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
