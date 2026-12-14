module

public import Conjectures.Erdos272.SpurExtraChain

/-! Refined column bounds for boards 604 to 631, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraS604k15h15 : Mid.Policy := ⟨604, 631, 29, 15, 9569, 98546, false⟩

private theorem gainextraS604k15h15 : WorstPoint.Gram.checkGain true 15 36867 604 28 = true := by
  decide +kernel

private theorem tollextraS604k15h15 : WorstPoint.crestToll policyextraS604k15h15 16 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraS604k15h15_0 : entry true policyextraS604k15h15 15 15 254000 150652 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_1 : entry true policyextraS604k15h15 15 15 150652 125942 3 1556559 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_2 : entry true policyextraS604k15h15 15 15 125942 112963 4 1423535 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_3 : entry true policyextraS604k15h15 15 15 112963 94717 4 1348401 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_4 : entry true policyextraS604k15h15 15 15 94717 80899 4 1235047 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_5 : entry true policyextraS604k15h15 15 15 80899 71194 4 1141711 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_6 : entry true policyextraS604k15h15 15 15 71194 64345 4 1071291 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_7 : entry true policyextraS604k15h15 15 15 64345 59633 4 1018655 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_8 : entry true policyextraS604k15h15 15 15 59633 56265 4 980797 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_9 : entry true policyextraS604k15h15 15 15 56265 53901 4 952811 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_10 : entry true policyextraS604k15h15 15 15 53901 52268 4 932665 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_11 : entry true policyextraS604k15h15 15 15 52268 51024 4 918489 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_12 : entry true policyextraS604k15h15 15 15 51024 50216 4 907541 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_13 : entry true policyextraS604k15h15 15 15 50216 49678 4 900359 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_14 : entry true policyextraS604k15h15 15 15 49678 49323 4 895545 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_15 : entry true policyextraS604k15h15 15 15 49323 48995 4 892353 0 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_17 : entry true policyextraS604k15h15 15 15 48995 45462 5 889395 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_18 : entry true policyextraS604k15h15 15 15 45462 42677 5 856875 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_19 : entry true policyextraS604k15h15 15 15 42677 40515 5 830339 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_20 : entry true policyextraS604k15h15 15 15 40515 38678 5 809135 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_21 : entry true policyextraS604k15h15 15 15 38678 37235 5 790671 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_22 : entry true policyextraS604k15h15 15 15 37235 35881 5 775857 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_23 : entry true policyextraS604k15h15 15 15 35881 34120 4 761692 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_24 : entry true policyextraS604k15h15 15 15 34120 30236 4 742864 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_25 : entry true policyextraS604k15h15 15 15 30236 21763 4 699542 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_26 : entry true policyextraS604k15h15 15 15 21763 2452 4 594092 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_27 : entry true policyextraS604k15h15 15 15 2452 0 2 202072 0 51664 = true := by
  decide +kernel

private theorem partextraS604k15h15_28 : entry true policyextraS604k15h15 15 15 48995 44091 5 724813 51664 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_29 : entry true policyextraS604k15h15 15 15 44091 38787 5 657621 51664 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_30 : entry true policyextraS604k15h15 15 15 38787 32836 5 574189 51664 1000000 = true := by
  decide +kernel

private theorem partextraS604k15h15_31 : entry true policyextraS604k15h15 15 15 32836 18604 4 457672 51664 1000000 = true := by
  decide +kernel

private theorem chainextraS604k15h15_32 : ChainAt true policyextraS604k15h15 15 15 18604 51664 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 18604) < 51664)

private theorem chainextraS604k15h15_16 : ChainAt true policyextraS604k15h15 15 15 48995 0 1000000 :=
  ChainAt.split (mid:=51664) (ChainAt.cons partextraS604k15h15_17 (ChainAt.cons partextraS604k15h15_18 (ChainAt.cons partextraS604k15h15_19 (ChainAt.cons partextraS604k15h15_20 (ChainAt.cons partextraS604k15h15_21 (ChainAt.cons partextraS604k15h15_22 (ChainAt.cons partextraS604k15h15_23 (ChainAt.cons partextraS604k15h15_24 (ChainAt.cons partextraS604k15h15_25 (ChainAt.cons partextraS604k15h15_26 (ChainAt.endAt partextraS604k15h15_27))))))))))) (ChainAt.cons partextraS604k15h15_28 (ChainAt.cons partextraS604k15h15_29 (ChainAt.cons partextraS604k15h15_30 (ChainAt.cons partextraS604k15h15_31 (chainextraS604k15h15_32)))))

private theorem chainextraS604k15h15_13 : ChainAt true policyextraS604k15h15 15 15 50216 0 1000000 :=
  ChainAt.cons partextraS604k15h15_13 (ChainAt.cons partextraS604k15h15_14 (ChainAt.cons partextraS604k15h15_15 (chainextraS604k15h15_16)))

private theorem coverextraS604k15h15 : Covers true policyextraS604k15h15 15 15 :=
  ChainAt.cons partextraS604k15h15_0 (ChainAt.cons partextraS604k15h15_1 (ChainAt.cons partextraS604k15h15_2 (ChainAt.cons partextraS604k15h15_3 (ChainAt.cons partextraS604k15h15_4 (ChainAt.cons partextraS604k15h15_5 (ChainAt.cons partextraS604k15h15_6 (ChainAt.cons partextraS604k15h15_7 (ChainAt.cons partextraS604k15h15_8 (ChainAt.cons partextraS604k15h15_9 (ChainAt.cons partextraS604k15h15_10 (ChainAt.cons partextraS604k15h15_11 (ChainAt.cons partextraS604k15h15_12 (chainextraS604k15h15_13)))))))))))))

theorem rangeextraS604k15h15 : Section true 604 631 15 15 :=
  section_of (k:=15) (H:=15) (N:=604) (M:=631) (p:=9569) (u:=98546) (P:=36867) coverextraS604k15h15 tollextraS604k15h15 gainextraS604k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraCheck
