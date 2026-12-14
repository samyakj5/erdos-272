module

public import Conjectures.Erdos272.RiseExtraLiteChain

/-! Refined column bounds for boards 661 to 689, witness sizes 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL661k16h16 : Mid.Policy := ⟨661, 689, 7, 4, 9017, 98952, false⟩

private theorem gainextraL661k16h16 : WorstPoint.Gram.checkGain true 15 37147 661 29 = true := by
  decide +kernel

private theorem tollextraL661k16h16 : WorstPoint.hitToll policyextraL661k16h16 16 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraL661k16h16_0 : entry false policyextraL661k16h16 16 16 254000 144790 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_1 : entry false policyextraL661k16h16 16 16 144790 120702 3 1525253 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_2 : entry false policyextraL661k16h16 16 16 120702 102212 4 1392889 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_3 : entry false policyextraL661k16h16 16 16 102212 87502 4 1282027 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_4 : entry false policyextraL661k16h16 16 16 87502 76753 4 1186431 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_5 : entry false policyextraL661k16h16 16 16 76753 68684 4 1111375 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_6 : entry false policyextraL661k16h16 16 16 68684 62740 4 1051507 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_7 : entry false policyextraL661k16h16 16 16 62740 58462 4 1005121 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_8 : entry false policyextraL661k16h16 16 16 58462 55246 4 970359 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_9 : entry false policyextraL661k16h16 16 16 55246 52870 4 943381 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_10 : entry false policyextraL661k16h16 16 16 52870 51200 4 922941 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_11 : entry false policyextraL661k16h16 16 16 51200 49919 4 908299 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_12 : entry false policyextraL661k16h16 16 16 49919 48965 4 896905 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_13 : entry false policyextraL661k16h16 16 16 48965 48188 4 888323 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_14 : entry false policyextraL661k16h16 16 16 48188 47543 4 881273 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_15 : entry false policyextraL661k16h16 16 16 47543 47099 4 875377 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_16 : entry false policyextraL661k16h16 16 16 47099 46795 4 871295 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_17 : entry false policyextraL661k16h16 16 16 46795 46573 4 868489 0 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_19 : entry false policyextraL661k16h16 16 16 46573 43482 4 866433 0 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_20 : entry false policyextraL661k16h16 16 16 43482 41451 4 837295 0 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_21 : entry false policyextraL661k16h16 16 16 41451 40252 4 817583 0 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_22 : entry false policyextraL661k16h16 16 16 40252 39486 4 805719 0 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_23 : entry false policyextraL661k16h16 16 16 39486 39032 4 798045 0 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_24 : entry false policyextraL661k16h16 16 16 39032 38763 4 793463 0 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_25 : entry false policyextraL661k16h16 16 16 38763 38435 4 790735 0 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_27 : entry false policyextraL661k16h16 16 16 38435 36755 4 787395 0 24485 = true := by
  decide +kernel

private theorem partextraL661k16h16_28 : entry false policyextraL661k16h16 16 16 36755 35716 4 770065 0 24485 = true := by
  decide +kernel

private theorem partextraL661k16h16_29 : entry false policyextraL661k16h16 16 16 35716 35002 4 759149 0 24485 = true := by
  decide +kernel

private theorem partextraL661k16h16_30 : entry false policyextraL661k16h16 16 16 35002 34537 4 751554 0 24485 = true := by
  decide +kernel

private theorem partextraL661k16h16_31 : entry false policyextraL661k16h16 16 16 34537 33512 4 746566 0 24485 = true := by
  decide +kernel

private theorem partextraL661k16h16_32 : entry false policyextraL661k16h16 16 16 33512 31178 4 735452 0 24485 = true := by
  decide +kernel

private theorem partextraL661k16h16_33 : entry false policyextraL661k16h16 16 16 31178 25855 4 709492 0 24485 = true := by
  decide +kernel

private theorem partextraL661k16h16_34 : entry false policyextraL661k16h16 16 16 25855 13557 4 646380 0 24485 = true := by
  decide +kernel

private theorem partextraL661k16h16_35 : entry false policyextraL661k16h16 16 16 13557 0 2 468940 0 24485 = true := by
  decide +kernel

private theorem chainextraL661k16h16_27 : ChainAt false policyextraL661k16h16 16 16 38435 0 24485 :=
  ChainAt.cons partextraL661k16h16_27 (ChainAt.cons partextraL661k16h16_28 (ChainAt.cons partextraL661k16h16_29 (ChainAt.cons partextraL661k16h16_30 (ChainAt.cons partextraL661k16h16_31 (ChainAt.cons partextraL661k16h16_32 (ChainAt.cons partextraL661k16h16_33 (ChainAt.cons partextraL661k16h16_34 (ChainAt.endAt partextraL661k16h16_35))))))))

private theorem partextraL661k16h16_36 : entry false policyextraL661k16h16 16 16 38435 36358 4 701385 24485 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_37 : entry false policyextraL661k16h16 16 16 36358 34471 5 675265 24485 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_38 : entry false policyextraL661k16h16 16 16 34471 30237 4 650548 24485 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_39 : entry false policyextraL661k16h16 16 16 30237 20297 4 590976 24485 48971 = true := by
  decide +kernel

private theorem partextraL661k16h16_40 : entry false policyextraL661k16h16 16 16 20297 0 3 414484 24485 48971 = true := by
  decide +kernel

private theorem chainextraL661k16h16_36 : ChainAt false policyextraL661k16h16 16 16 38435 24485 48971 :=
  ChainAt.cons partextraL661k16h16_36 (ChainAt.cons partextraL661k16h16_37 (ChainAt.cons partextraL661k16h16_38 (ChainAt.cons partextraL661k16h16_39 (ChainAt.endAt partextraL661k16h16_40))))

private theorem chainextraL661k16h16_26 : ChainAt false policyextraL661k16h16 16 16 38435 0 48971 :=
  ChainAt.split (mid:=24485) (chainextraL661k16h16_27) (chainextraL661k16h16_36)

private theorem partextraL661k16h16_41 : entry false policyextraL661k16h16 16 16 46573 42570 4 703633 48971 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_42 : entry false policyextraL661k16h16 16 16 42570 39027 4 647903 48971 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_43 : entry false policyextraL661k16h16 16 16 39027 34676 5 593339 48971 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_44 : entry false policyextraL661k16h16 16 16 34676 26157 4 516644 48971 1000000 = true := by
  decide +kernel

private theorem partextraL661k16h16_45 : entry false policyextraL661k16h16 16 16 26157 3072 4 291764 48971 1000000 = true := by
  decide +kernel

private theorem chainextraL661k16h16_46 : ChainAt false policyextraL661k16h16 16 16 3072 48971 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 3072) < 48971)

private theorem chainextraL661k16h16_18 : ChainAt false policyextraL661k16h16 16 16 46573 0 1000000 :=
  ChainAt.split (mid:=48971) (ChainAt.cons partextraL661k16h16_19 (ChainAt.cons partextraL661k16h16_20 (ChainAt.cons partextraL661k16h16_21 (ChainAt.cons partextraL661k16h16_22 (ChainAt.cons partextraL661k16h16_23 (ChainAt.cons partextraL661k16h16_24 (ChainAt.cons partextraL661k16h16_25 (chainextraL661k16h16_26)))))))) (ChainAt.cons partextraL661k16h16_41 (ChainAt.cons partextraL661k16h16_42 (ChainAt.cons partextraL661k16h16_43 (ChainAt.cons partextraL661k16h16_44 (ChainAt.cons partextraL661k16h16_45 (chainextraL661k16h16_46))))))

private theorem chainextraL661k16h16_13 : ChainAt false policyextraL661k16h16 16 16 48965 0 1000000 :=
  ChainAt.cons partextraL661k16h16_13 (ChainAt.cons partextraL661k16h16_14 (ChainAt.cons partextraL661k16h16_15 (ChainAt.cons partextraL661k16h16_16 (ChainAt.cons partextraL661k16h16_17 (chainextraL661k16h16_18)))))

private theorem coverextraL661k16h16 : Covers false policyextraL661k16h16 16 16 :=
  ChainAt.cons partextraL661k16h16_0 (ChainAt.cons partextraL661k16h16_1 (ChainAt.cons partextraL661k16h16_2 (ChainAt.cons partextraL661k16h16_3 (ChainAt.cons partextraL661k16h16_4 (ChainAt.cons partextraL661k16h16_5 (ChainAt.cons partextraL661k16h16_6 (ChainAt.cons partextraL661k16h16_7 (ChainAt.cons partextraL661k16h16_8 (ChainAt.cons partextraL661k16h16_9 (ChainAt.cons partextraL661k16h16_10 (ChainAt.cons partextraL661k16h16_11 (ChainAt.cons partextraL661k16h16_12 (chainextraL661k16h16_13)))))))))))))

theorem rangeextraL661k16h16 : Section 661 689 16 16 :=
  section_of (p:=9017) (u:=98952) (P:=37147) coverextraL661k16h16 tollextraL661k16h16 gainextraL661k16h16
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraLiteCheck
