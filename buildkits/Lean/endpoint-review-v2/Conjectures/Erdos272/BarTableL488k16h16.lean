module

public import Conjectures.Erdos272.BarLiteChain

/-! Refined column bounds for boards 488 to 499, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.BarLiteCheck
open Conjectures.Erdos272.ShortBound.BarCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 80000000

def policyL488k16h16 : Mid.Policy := ⟨488, 499, 36, 16, 11503, 103532, false⟩

private theorem gainL488k16h16 : WorstPoint.Gram.checkGain true 15 36444 488 12 = true := by
  decide +kernel

private theorem tollL488k16h16 : WorstPoint.crestToll policyL488k16h16 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL488k16h16_1 : entry false policyL488k16h16 16 16 254000 237191 4 1999 0 500000 = true := by
  decide +kernel

private theorem partL488k16h16_2 : entry false policyL488k16h16 16 16 237191 228911 4 5853958945 0 500000 = true := by
  decide +kernel

private theorem partL488k16h16_3 : entry false policyL488k16h16 16 16 228911 222452 4 6053924839 0 500000 = true := by
  decide +kernel

private theorem partL488k16h16_4 : entry false policyL488k16h16 16 16 222452 218399 4 5651897245 0 500000 = true := by
  decide +kernel

private theorem partL488k16h16_5 : entry false policyL488k16h16 16 16 218399 216180 4 5651879979 0 500000 = true := by
  decide +kernel

private theorem partL488k16h16_6 : entry false policyL488k16h16 16 16 216180 214777 4 5651870459 0 500000 = true := by
  decide +kernel

private theorem partL488k16h16_8 : entry false policyL488k16h16 16 16 214777 199318 4 5451864213 0 250000 = true := by
  decide +kernel

private theorem partL488k16h16_9 : entry false policyL488k16h16 16 16 199318 189689 4 5251796053 0 250000 = true := by
  decide +kernel

private theorem partL488k16h16_10 : entry false policyL488k16h16 16 16 189689 184086 4 5051752185 0 250000 = true := by
  decide +kernel

private theorem partL488k16h16_11 : entry false policyL488k16h16 16 16 184086 176642 4 5051726261 0 250000 = true := by
  decide +kernel

private theorem partL488k16h16_12 : entry false policyL488k16h16 16 16 176642 171233 4 4851691003 0 250000 = true := by
  decide +kernel

private theorem partL488k16h16_13 : entry false policyL488k16h16 16 16 171233 167736 4 4851665065 0 250000 = true := by
  decide +kernel

private theorem partL488k16h16_14 : entry false policyL488k16h16 16 16 167736 165409 4 4851648075 0 250000 = true := by
  decide +kernel

private theorem partL488k16h16_15 : entry false policyL488k16h16 16 16 165409 163713 4 4851636673 0 250000 = true := by
  decide +kernel

private theorem partL488k16h16_16 : entry false policyL488k16h16 16 16 163713 162437 4 4851628311 0 250000 = true := by
  decide +kernel

private theorem partL488k16h16_18 : entry false policyL488k16h16 16 16 162437 149663 4 4651621791 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_19 : entry false policyL488k16h16 16 16 149663 139616 4 4651557105 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_20 : entry false policyL488k16h16 16 16 139616 131460 4 4651504261 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_21 : entry false policyL488k16h16 16 16 131460 125233 4 4451459749 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_22 : entry false policyL488k16h16 16 16 125233 120758 4 4451424983 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_23 : entry false policyL488k16h16 16 16 120758 112689 4 4653399665 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_24 : entry false policyL488k16h16 16 16 112689 104792 4 4653352421 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_25 : entry false policyL488k16h16 16 16 104792 99073 4 4673304537 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_26 : entry false policyL488k16h16 16 16 99073 95264 4 4673268709 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_27 : entry false policyL488k16h16 16 16 95264 92573 5 4673244269 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_28 : entry false policyL488k16h16 16 16 92573 90574 5 4673226707 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_29 : entry false policyL488k16h16 16 16 90574 88473 5 4673213495 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_30 : entry false policyL488k16h16 16 16 88473 86973 5 4673199451 0 125000 = true := by
  decide +kernel

private theorem partL488k16h16_32 : entry false policyL488k16h16 16 16 86973 78793 5 4475189123 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_33 : entry false policyL488k16h16 16 16 78793 72614 5 4475132279 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_34 : entry false policyL488k16h16 16 16 72614 67834 5 4495087375 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_35 : entry false policyL488k16h16 16 16 67834 64503 5 4495051295 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_36 : entry false policyL488k16h16 16 16 64503 62323 5 4495025393 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_37 : entry false policyL488k16h16 16 16 62323 60661 5 4495008079 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_38 : entry false policyL488k16h16 16 16 60661 59087 4 799975790154 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_39 : entry false policyL488k16h16 16 16 59087 56903 4 806733784046 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_40 : entry false policyL488k16h16 16 16 56903 53513 4 959174 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_41 : entry false policyL488k16h16 16 16 53513 47773 4 930316 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_42 : entry false policyL488k16h16 16 16 47773 37931 4 879282 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_43 : entry false policyL488k16h16 16 16 37931 20869 4 784036 0 62500 = true := by
  decide +kernel

private theorem partL488k16h16_44 : entry false policyL488k16h16 16 16 20869 0 3 582846 0 62500 = true := by
  decide +kernel

private theorem chainL488k16h16_41 : ChainAt false policyL488k16h16 16 16 53513 0 62500 :=
  ChainAt.cons partL488k16h16_41 (ChainAt.cons partL488k16h16_42 (ChainAt.cons partL488k16h16_43 (ChainAt.endAt partL488k16h16_44)))

private theorem partL488k16h16_45 : entry false policyL488k16h16 16 16 86973 76733 5 4875087343 62500 125000 = true := by
  decide +kernel

private theorem partL488k16h16_46 : entry false policyL488k16h16 16 16 76733 68687 5 4894997075 62500 125000 = true := by
  decide +kernel

private theorem partL488k16h16_47 : entry false policyL488k16h16 16 16 68687 63060 5 4894918871 62500 125000 = true := by
  decide +kernel

private theorem partL488k16h16_48 : entry false policyL488k16h16 16 16 63060 59292 5 4894859179 62500 125000 = true := by
  decide +kernel

private theorem partL488k16h16_49 : entry false policyL488k16h16 16 16 59292 56509 5 4894816289 62500 125000 = true := by
  decide +kernel

private theorem partL488k16h16_50 : entry false policyL488k16h16 16 16 56509 52351 4 777896 62500 125000 = true := by
  decide +kernel

private theorem partL488k16h16_51 : entry false policyL488k16h16 16 16 52351 44366 4 724342 62500 125000 = true := by
  decide +kernel

private theorem partL488k16h16_52 : entry false policyL488k16h16 16 16 44366 28710 4 604850 62500 125000 = true := by
  decide +kernel

private theorem chainL488k16h16_53 : ChainAt false policyL488k16h16 16 16 28710 62500 125000 :=
  ChainAt.close (by decide +kernel : min 125000 (Maple.exteriorCost 28710) < 62500)

private theorem chainL488k16h16_31 : ChainAt false policyL488k16h16 16 16 86973 0 125000 :=
  ChainAt.split (mid:=62500) (ChainAt.cons partL488k16h16_32 (ChainAt.cons partL488k16h16_33 (ChainAt.cons partL488k16h16_34 (ChainAt.cons partL488k16h16_35 (ChainAt.cons partL488k16h16_36 (ChainAt.cons partL488k16h16_37 (ChainAt.cons partL488k16h16_38 (ChainAt.cons partL488k16h16_39 (ChainAt.cons partL488k16h16_40 (chainL488k16h16_41)))))))))) (ChainAt.cons partL488k16h16_45 (ChainAt.cons partL488k16h16_46 (ChainAt.cons partL488k16h16_47 (ChainAt.cons partL488k16h16_48 (ChainAt.cons partL488k16h16_49 (ChainAt.cons partL488k16h16_50 (ChainAt.cons partL488k16h16_51 (ChainAt.cons partL488k16h16_52 (chainL488k16h16_53)))))))))

private theorem chainL488k16h16_27 : ChainAt false policyL488k16h16 16 16 95264 0 125000 :=
  ChainAt.cons partL488k16h16_27 (ChainAt.cons partL488k16h16_28 (ChainAt.cons partL488k16h16_29 (ChainAt.cons partL488k16h16_30 (chainL488k16h16_31))))

private theorem partL488k16h16_54 : entry false policyL488k16h16 16 16 162437 145016 4 4851548841 125000 250000 = true := by
  decide +kernel

private theorem partL488k16h16_55 : entry false policyL488k16h16 16 16 145016 124949 4 4851435759 125000 250000 = true := by
  decide +kernel

private theorem partL488k16h16_56 : entry false policyL488k16h16 16 16 124949 109733 4 4853290235 125000 250000 = true := by
  decide +kernel

private theorem partL488k16h16_57 : entry false policyL488k16h16 16 16 109733 99315 4 5055164615 125000 250000 = true := by
  decide +kernel

private theorem partL488k16h16_58 : entry false policyL488k16h16 16 16 99315 88661 5 5075067257 125000 250000 = true := by
  decide +kernel

private theorem partL488k16h16_59 : entry false policyL488k16h16 16 16 88661 76725 5 4874953473 125000 250000 = true := by
  decide +kernel

private theorem partL488k16h16_60 : entry false policyL488k16h16 16 16 76725 63476 5 5074798685 125000 250000 = true := by
  decide +kernel

private theorem partL488k16h16_61 : entry false policyL488k16h16 16 16 63476 47775 5 4896539391 125000 250000 = true := by
  decide +kernel

private theorem chainL488k16h16_62 : ChainAt false policyL488k16h16 16 16 47775 125000 250000 :=
  ChainAt.close (by decide +kernel : min 250000 (Maple.exteriorCost 47775) < 125000)

private theorem chainL488k16h16_17 : ChainAt false policyL488k16h16 16 16 162437 0 250000 :=
  ChainAt.split (mid:=125000) (ChainAt.cons partL488k16h16_18 (ChainAt.cons partL488k16h16_19 (ChainAt.cons partL488k16h16_20 (ChainAt.cons partL488k16h16_21 (ChainAt.cons partL488k16h16_22 (ChainAt.cons partL488k16h16_23 (ChainAt.cons partL488k16h16_24 (ChainAt.cons partL488k16h16_25 (ChainAt.cons partL488k16h16_26 (chainL488k16h16_27)))))))))) (ChainAt.cons partL488k16h16_54 (ChainAt.cons partL488k16h16_55 (ChainAt.cons partL488k16h16_56 (ChainAt.cons partL488k16h16_57 (ChainAt.cons partL488k16h16_58 (ChainAt.cons partL488k16h16_59 (ChainAt.cons partL488k16h16_60 (ChainAt.cons partL488k16h16_61 (chainL488k16h16_62)))))))))

private theorem chainL488k16h16_13 : ChainAt false policyL488k16h16 16 16 171233 0 250000 :=
  ChainAt.cons partL488k16h16_13 (ChainAt.cons partL488k16h16_14 (ChainAt.cons partL488k16h16_15 (ChainAt.cons partL488k16h16_16 (chainL488k16h16_17))))

private theorem partL488k16h16_63 : entry false policyL488k16h16 16 16 214777 194711 4 1803629 250000 500000 = true := by
  decide +kernel

private theorem partL488k16h16_64 : entry false policyL488k16h16 16 16 194711 176501 4 5451678945 250000 500000 = true := by
  decide +kernel

private theorem partL488k16h16_65 : entry false policyL488k16h16 16 16 176501 159402 4 1541349 250000 500000 = true := by
  decide +kernel

private theorem partL488k16h16_66 : entry false policyL488k16h16 16 16 159402 138231 4 1399671 250000 500000 = true := by
  decide +kernel

private theorem partL488k16h16_67 : entry false policyL488k16h16 16 16 138231 116671 4 1184485 250000 500000 = true := by
  decide +kernel

private theorem partL488k16h16_68 : entry false policyL488k16h16 16 16 116671 88993 5 846669 250000 500000 = true := by
  decide +kernel

private theorem chainL488k16h16_69 : ChainAt false policyL488k16h16 16 16 88993 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 88993) < 250000)

private theorem chainL488k16h16_68 : ChainAt false policyL488k16h16 16 16 116671 250000 500000 :=
  ChainAt.cons partL488k16h16_68 (chainL488k16h16_69)

private theorem chainL488k16h16_7 : ChainAt false policyL488k16h16 16 16 214777 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL488k16h16_8 (ChainAt.cons partL488k16h16_9 (ChainAt.cons partL488k16h16_10 (ChainAt.cons partL488k16h16_11 (ChainAt.cons partL488k16h16_12 (chainL488k16h16_13)))))) (ChainAt.cons partL488k16h16_63 (ChainAt.cons partL488k16h16_64 (ChainAt.cons partL488k16h16_65 (ChainAt.cons partL488k16h16_66 (ChainAt.cons partL488k16h16_67 (chainL488k16h16_68))))))

private theorem partL488k16h16_70 : entry false policyL488k16h16 16 16 254000 213974 4 1999 500000 1000000 = true := by
  decide +kernel

private theorem partL488k16h16_71 : entry false policyL488k16h16 16 16 213974 167457 4 1655835 500000 1000000 = true := by
  decide +kernel

private theorem chainL488k16h16_72 : ChainAt false policyL488k16h16 16 16 167457 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 167457) < 500000)

private theorem chainL488k16h16_0 : ChainAt false policyL488k16h16 16 16 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL488k16h16_1 (ChainAt.cons partL488k16h16_2 (ChainAt.cons partL488k16h16_3 (ChainAt.cons partL488k16h16_4 (ChainAt.cons partL488k16h16_5 (ChainAt.cons partL488k16h16_6 (chainL488k16h16_7))))))) (ChainAt.cons partL488k16h16_70 (ChainAt.cons partL488k16h16_71 (chainL488k16h16_72)))

private theorem coverL488k16h16 : Covers false policyL488k16h16 16 16 :=
  chainL488k16h16_0

theorem rangeL488k16h16 : Section 488 499 16 16 :=
  section_of (N:=488) (M:=499) (k:=16) (H:=16) (p:=11503) (u:=103532) (P:=36444) coverL488k16h16 tollL488k16h16 gainL488k16h16
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.BarLiteCheck
