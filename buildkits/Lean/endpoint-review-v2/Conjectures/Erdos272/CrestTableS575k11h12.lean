module

public import Conjectures.Erdos272.CrestChain

/-! Refined column bounds for boards 575 to 631, witness sizes 11 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CrestCheck


set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyS575k11h12 : Mid.Policy := ⟨575, 631, 8, 5, 9192, 93757, false⟩

private theorem gainS575k11h12 : WorstPoint.Gram.checkGain true 11 24780 575 57 = true := by
  decide +kernel

private theorem tollS575k11h12 : WorstPoint.crestToll policyS575k11h12 13 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partS575k11h12_0 : entry true policyS575k11h12 11 12 254000 143821 2 999 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_1 : entry true policyS575k11h12 11 12 143821 118406 2 1520461 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_2 : entry true policyS575k11h12 11 12 118406 100938 2 1379919 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_3 : entry true policyS575k11h12 11 12 100938 90596 2 1274341 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_4 : entry true policyS575k11h12 11 12 90596 83716 3 1207479 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_5 : entry true policyS575k11h12 11 12 83716 77560 3 1160861 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_6 : entry true policyS575k11h12 11 12 77560 72183 3 1117495 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_7 : entry true policyS575k11h12 11 12 72183 67481 3 1078187 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_8 : entry true policyS575k11h12 11 12 67481 63504 3 1042597 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_9 : entry true policyS575k11h12 11 12 63504 59891 3 1011513 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_10 : entry true policyS575k11h12 11 12 59891 56532 3 982417 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_11 : entry true policyS575k11h12 11 12 56532 53661 3 954571 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_12 : entry true policyS575k11h12 11 12 53661 51165 3 930105 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_13 : entry true policyS575k11h12 11 12 51165 48957 3 908299 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_14 : entry true policyS575k11h12 11 12 48957 47095 3 888561 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_15 : entry true policyS575k11h12 11 12 47095 45391 3 871567 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_16 : entry true policyS575k11h12 11 12 45391 43946 3 855719 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_17 : entry true policyS575k11h12 11 12 43946 42606 3 842045 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_18 : entry true policyS575k11h12 11 12 42606 41446 3 829161 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_19 : entry true policyS575k11h12 11 12 41446 40336 3 817843 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_20 : entry true policyS575k11h12 11 12 40336 39340 3 806865 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_21 : entry true policyS575k11h12 11 12 39340 38464 3 796885 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_22 : entry true policyS575k11h12 11 12 38464 37706 3 788001 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_23 : entry true policyS575k11h12 11 12 37706 36965 3 780233 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_24 : entry true policyS575k11h12 11 12 36965 36277 3 772563 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_25 : entry true policyS575k11h12 11 12 36277 35682 3 765373 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_26 : entry true policyS575k11h12 11 12 35682 35153 3 759099 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_27 : entry true policyS575k11h12 11 12 35153 34655 3 753477 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_28 : entry true policyS575k11h12 11 12 34655 34224 3 748147 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_29 : entry true policyS575k11h12 11 12 34224 33727 3 743501 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_30 : entry true policyS575k11h12 11 12 33727 33265 3 738109 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_31 : entry true policyS575k11h12 11 12 33265 32883 3 733059 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_32 : entry true policyS575k11h12 11 12 32883 32548 3 728859 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_33 : entry true policyS575k11h12 11 12 32548 32222 3 725155 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_34 : entry true policyS575k11h12 11 12 32222 31926 3 721531 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_35 : entry true policyS575k11h12 11 12 31926 31645 3 718225 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_36 : entry true policyS575k11h12 11 12 31645 31386 3 715073 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_37 : entry true policyS575k11h12 11 12 31386 31157 3 712155 0 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_39 : entry true policyS575k11h12 11 12 31157 28485 3 709565 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_40 : entry true policyS575k11h12 11 12 28485 26391 3 678611 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_41 : entry true policyS575k11h12 11 12 26391 24767 3 653325 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_42 : entry true policyS575k11h12 11 12 24767 23467 3 633013 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_43 : entry true policyS575k11h12 11 12 23467 22450 3 616269 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_44 : entry true policyS575k11h12 11 12 22450 21659 3 602845 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_45 : entry true policyS575k11h12 11 12 21659 21011 3 592191 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_46 : entry true policyS575k11h12 11 12 21011 20522 3 583319 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_47 : entry true policyS575k11h12 11 12 20522 20136 3 576533 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_48 : entry true policyS575k11h12 11 12 20136 19852 3 571117 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_49 : entry true policyS575k11h12 11 12 19852 19607 3 567101 0 32194 = true := by
  decide +kernel

private theorem partS575k11h12_51 : entry true policyS575k11h12 11 12 19607 18161 3 563611 0 16097 = true := by
  decide +kernel

private theorem partS575k11h12_52 : entry true policyS575k11h12 11 12 18161 17021 3 542563 0 16097 = true := by
  decide +kernel

private theorem partS575k11h12_53 : entry true policyS575k11h12 11 12 17021 15846 4 525371 0 16097 = true := by
  decide +kernel

private theorem partS575k11h12_54 : entry true policyS575k11h12 11 12 15846 14209 4 507035 0 16097 = true := by
  decide +kernel

private theorem partS575k11h12_55 : entry true policyS575k11h12 11 12 14209 11900 4 480319 0 16097 = true := by
  decide +kernel

private theorem partS575k11h12_56 : entry true policyS575k11h12 11 12 11900 8704 4 439861 0 16097 = true := by
  decide +kernel

private theorem partS575k11h12_57 : entry true policyS575k11h12 11 12 8704 4535 4 376693 0 16097 = true := by
  decide +kernel

private theorem partS575k11h12_58 : entry true policyS575k11h12 11 12 4535 0 2 272880 0 16097 = true := by
  decide +kernel

private theorem chainS575k11h12_55 : ChainAt true policyS575k11h12 11 12 14209 0 16097 :=
  ChainAt.cons partS575k11h12_55 (ChainAt.cons partS575k11h12_56 (ChainAt.cons partS575k11h12_57 (ChainAt.endAt partS575k11h12_58)))

private theorem partS575k11h12_59 : entry true policyS575k11h12 11 12 19607 16672 4 466951 16097 32194 = true := by
  decide +kernel

private theorem partS575k11h12_60 : entry true policyS575k11h12 11 12 16672 12067 4 408549 16097 32194 = true := by
  decide +kernel

private theorem partS575k11h12_61 : entry true policyS575k11h12 11 12 12067 4357 4 291309 16097 32194 = true := by
  decide +kernel

private theorem chainS575k11h12_62 : ChainAt true policyS575k11h12 11 12 4357 16097 32194 :=
  ChainAt.close (by decide +kernel : min 32194 (Maple.exteriorCost 4357) < 16097)

private theorem chainS575k11h12_50 : ChainAt true policyS575k11h12 11 12 19607 0 32194 :=
  ChainAt.split (mid:=16097) (ChainAt.cons partS575k11h12_51 (ChainAt.cons partS575k11h12_52 (ChainAt.cons partS575k11h12_53 (ChainAt.cons partS575k11h12_54 (chainS575k11h12_55))))) (ChainAt.cons partS575k11h12_59 (ChainAt.cons partS575k11h12_60 (ChainAt.cons partS575k11h12_61 (chainS575k11h12_62))))

private theorem chainS575k11h12_41 : ChainAt true policyS575k11h12 11 12 26391 0 32194 :=
  ChainAt.cons partS575k11h12_41 (ChainAt.cons partS575k11h12_42 (ChainAt.cons partS575k11h12_43 (ChainAt.cons partS575k11h12_44 (ChainAt.cons partS575k11h12_45 (ChainAt.cons partS575k11h12_46 (ChainAt.cons partS575k11h12_47 (ChainAt.cons partS575k11h12_48 (ChainAt.cons partS575k11h12_49 (chainS575k11h12_50)))))))))

private theorem partS575k11h12_63 : entry true policyS575k11h12 11 12 31157 27578 3 562981 32194 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_64 : entry true policyS575k11h12 11 12 27578 23735 3 501307 32194 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_65 : entry true policyS575k11h12 11 12 23735 18342 4 423363 32194 1000000 = true := by
  decide +kernel

private theorem partS575k11h12_66 : entry true policyS575k11h12 11 12 18342 7408 4 268065 32194 1000000 = true := by
  decide +kernel

private theorem chainS575k11h12_67 : ChainAt true policyS575k11h12 11 12 7408 32194 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 7408) < 32194)

private theorem chainS575k11h12_65 : ChainAt true policyS575k11h12 11 12 23735 32194 1000000 :=
  ChainAt.cons partS575k11h12_65 (ChainAt.cons partS575k11h12_66 (chainS575k11h12_67))

private theorem chainS575k11h12_38 : ChainAt true policyS575k11h12 11 12 31157 0 1000000 :=
  ChainAt.split (mid:=32194) (ChainAt.cons partS575k11h12_39 (ChainAt.cons partS575k11h12_40 (chainS575k11h12_41))) (ChainAt.cons partS575k11h12_63 (ChainAt.cons partS575k11h12_64 (chainS575k11h12_65)))

private theorem chainS575k11h12_27 : ChainAt true policyS575k11h12 11 12 35153 0 1000000 :=
  ChainAt.cons partS575k11h12_27 (ChainAt.cons partS575k11h12_28 (ChainAt.cons partS575k11h12_29 (ChainAt.cons partS575k11h12_30 (ChainAt.cons partS575k11h12_31 (ChainAt.cons partS575k11h12_32 (ChainAt.cons partS575k11h12_33 (ChainAt.cons partS575k11h12_34 (ChainAt.cons partS575k11h12_35 (ChainAt.cons partS575k11h12_36 (ChainAt.cons partS575k11h12_37 (chainS575k11h12_38)))))))))))

private theorem chainS575k11h12_13 : ChainAt true policyS575k11h12 11 12 51165 0 1000000 :=
  ChainAt.cons partS575k11h12_13 (ChainAt.cons partS575k11h12_14 (ChainAt.cons partS575k11h12_15 (ChainAt.cons partS575k11h12_16 (ChainAt.cons partS575k11h12_17 (ChainAt.cons partS575k11h12_18 (ChainAt.cons partS575k11h12_19 (ChainAt.cons partS575k11h12_20 (ChainAt.cons partS575k11h12_21 (ChainAt.cons partS575k11h12_22 (ChainAt.cons partS575k11h12_23 (ChainAt.cons partS575k11h12_24 (ChainAt.cons partS575k11h12_25 (ChainAt.cons partS575k11h12_26 (chainS575k11h12_27))))))))))))))

private theorem coverS575k11h12 : Covers true policyS575k11h12 11 12 :=
  ChainAt.cons partS575k11h12_0 (ChainAt.cons partS575k11h12_1 (ChainAt.cons partS575k11h12_2 (ChainAt.cons partS575k11h12_3 (ChainAt.cons partS575k11h12_4 (ChainAt.cons partS575k11h12_5 (ChainAt.cons partS575k11h12_6 (ChainAt.cons partS575k11h12_7 (ChainAt.cons partS575k11h12_8 (ChainAt.cons partS575k11h12_9 (ChainAt.cons partS575k11h12_10 (ChainAt.cons partS575k11h12_11 (ChainAt.cons partS575k11h12_12 (chainS575k11h12_13)))))))))))))

theorem rangeS575k11h12 : Section true 575 631 11 12 :=
  section_of (p:=9192) (u:=93757) (P:=24780) coverS575k11h12 tollS575k11h12 gainS575k11h12
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.CrestCheck
