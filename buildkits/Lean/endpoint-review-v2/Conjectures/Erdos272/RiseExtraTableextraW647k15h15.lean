module

public import Conjectures.Erdos272.RiseExtraChain

/-! Refined column bounds for boards 647 to 660, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.RiseExtraCheck
open Conjectures.Erdos272.ShortBound.RiseCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraW647k15h15 : Mid.Policy := ⟨647, 660, 7, 4, 8887, 96059, false⟩

private theorem gainextraW647k15h15 : WorstPoint.Gram.checkGain false 15 31757 647 14 = true := by
  decide +kernel

private theorem tollextraW647k15h15 : WorstPoint.hitToll policyextraW647k15h15 15 := by
  unfold WorstPoint.hitToll
  decide +kernel

private theorem partextraW647k15h15_0 : entry false policyextraW647k15h15 15 15 254000 141154 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_1 : entry false policyextraW647k15h15 15 15 141154 115152 3 1506021 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_2 : entry false policyextraW647k15h15 15 15 115152 94748 3 1360565 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_3 : entry false policyextraW647k15h15 15 15 94748 82175 4 1234449 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_4 : entry false policyextraW647k15h15 15 15 82175 72140 4 1149849 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_5 : entry false policyextraW647k15h15 15 15 72140 64288 4 1077557 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_6 : entry false policyextraW647k15h15 15 15 64288 57980 4 1017405 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_7 : entry false policyextraW647k15h15 15 15 57980 52775 4 966363 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_8 : entry false policyextraW647k15h15 15 15 52775 48637 4 922115 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_9 : entry false policyextraW647k15h15 15 15 48637 45242 4 885353 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_10 : entry false policyextraW647k15h15 15 15 45242 42393 4 854009 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_11 : entry false policyextraW647k15h15 15 15 42393 39964 4 826785 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_12 : entry false policyextraW647k15h15 15 15 39964 37948 4 802841 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_13 : entry false policyextraW647k15h15 15 15 37948 36242 4 782411 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_14 : entry false policyextraW647k15h15 15 15 36242 34799 4 764695 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_15 : entry false policyextraW647k15h15 15 15 34799 33449 4 749381 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_16 : entry false policyextraW647k15h15 15 15 33449 32344 4 734765 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_17 : entry false policyextraW647k15h15 15 15 32344 31387 4 722579 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_18 : entry false policyextraW647k15h15 15 15 31387 30609 4 711857 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_19 : entry false policyextraW647k15h15 15 15 30609 29923 4 703019 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_20 : entry false policyextraW647k15h15 15 15 29923 29340 4 695133 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_21 : entry false policyextraW647k15h15 15 15 29340 28844 4 688359 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_22 : entry false policyextraW647k15h15 15 15 28844 28375 4 682543 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_23 : entry false policyextraW647k15h15 15 15 28375 27985 4 676997 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_24 : entry false policyextraW647k15h15 15 15 27985 27674 4 672351 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_25 : entry false policyextraW647k15h15 15 15 27674 27382 4 668623 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_26 : entry false policyextraW647k15h15 15 15 27382 27160 4 665103 0 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_28 : entry false policyextraW647k15h15 15 15 27160 25173 4 662413 0 27941 = true := by
  decide +kernel

private theorem partextraW647k15h15_29 : entry false policyextraW647k15h15 15 15 25173 23672 4 637843 0 27941 = true := by
  decide +kernel

private theorem partextraW647k15h15_30 : entry false policyextraW647k15h15 15 15 23672 20095 4 618630 0 27941 = true := by
  decide +kernel

private theorem partextraW647k15h15_31 : entry false policyextraW647k15h15 15 15 20095 10775 4 570228 0 27941 = true := by
  decide +kernel

private theorem partextraW647k15h15_32 : entry false policyextraW647k15h15 15 15 10775 0 2 418412 0 27941 = true := by
  decide +kernel

private theorem partextraW647k15h15_33 : entry false policyextraW647k15h15 15 15 27160 22003 4 521852 27941 1000000 = true := by
  decide +kernel

private theorem partextraW647k15h15_34 : entry false policyextraW647k15h15 15 15 22003 7025 4 421910 27941 1000000 = true := by
  decide +kernel

private theorem chainextraW647k15h15_35 : ChainAt false policyextraW647k15h15 15 15 7025 27941 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 7025) < 27941)

private theorem chainextraW647k15h15_27 : ChainAt false policyextraW647k15h15 15 15 27160 0 1000000 :=
  ChainAt.split (mid:=27941) (ChainAt.cons partextraW647k15h15_28 (ChainAt.cons partextraW647k15h15_29 (ChainAt.cons partextraW647k15h15_30 (ChainAt.cons partextraW647k15h15_31 (ChainAt.endAt partextraW647k15h15_32))))) (ChainAt.cons partextraW647k15h15_33 (ChainAt.cons partextraW647k15h15_34 (chainextraW647k15h15_35)))

private theorem chainextraW647k15h15_13 : ChainAt false policyextraW647k15h15 15 15 37948 0 1000000 :=
  ChainAt.cons partextraW647k15h15_13 (ChainAt.cons partextraW647k15h15_14 (ChainAt.cons partextraW647k15h15_15 (ChainAt.cons partextraW647k15h15_16 (ChainAt.cons partextraW647k15h15_17 (ChainAt.cons partextraW647k15h15_18 (ChainAt.cons partextraW647k15h15_19 (ChainAt.cons partextraW647k15h15_20 (ChainAt.cons partextraW647k15h15_21 (ChainAt.cons partextraW647k15h15_22 (ChainAt.cons partextraW647k15h15_23 (ChainAt.cons partextraW647k15h15_24 (ChainAt.cons partextraW647k15h15_25 (ChainAt.cons partextraW647k15h15_26 (chainextraW647k15h15_27))))))))))))))

private theorem coverextraW647k15h15 : Covers false policyextraW647k15h15 15 15 :=
  ChainAt.cons partextraW647k15h15_0 (ChainAt.cons partextraW647k15h15_1 (ChainAt.cons partextraW647k15h15_2 (ChainAt.cons partextraW647k15h15_3 (ChainAt.cons partextraW647k15h15_4 (ChainAt.cons partextraW647k15h15_5 (ChainAt.cons partextraW647k15h15_6 (ChainAt.cons partextraW647k15h15_7 (ChainAt.cons partextraW647k15h15_8 (ChainAt.cons partextraW647k15h15_9 (ChainAt.cons partextraW647k15h15_10 (ChainAt.cons partextraW647k15h15_11 (ChainAt.cons partextraW647k15h15_12 (chainextraW647k15h15_13)))))))))))))

theorem rangeextraW647k15h15 : Section false 647 660 15 15 :=
  section_of (p:=8887) (u:=96059) (P:=31757) coverextraW647k15h15 tollextraW647k15h15 gainextraW647k15h15
    (by decide) (by decide)

end Conjectures.Erdos272.ShortBound.RiseExtraCheck
