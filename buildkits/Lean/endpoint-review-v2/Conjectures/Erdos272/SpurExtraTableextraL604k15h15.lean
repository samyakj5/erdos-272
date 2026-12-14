module

public import Conjectures.Erdos272.SpurExtraLiteChain

/-! Refined column bounds for boards 604 to 631, witness sizes 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
open Conjectures.Erdos272.ShortBound.SpurCheck (entry ChainAt Covers)

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

def policyextraL604k15h15 : Mid.Policy := ⟨604, 631, 29, 15, 9331, 98896, false⟩

private theorem gainextraL604k15h15 : WorstPoint.Gram.checkGain true 14 34000 604 28 = true := by
  decide +kernel

private theorem tollextraL604k15h15 : WorstPoint.crestToll policyextraL604k15h15 15 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partextraL604k15h15_0 : entry false policyextraL604k15h15 15 15 254000 152372 3 999 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_1 : entry false policyextraL604k15h15 15 15 152372 127740 3 1565397 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_2 : entry false policyextraL604k15h15 15 15 127740 115260 3 1433631 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_3 : entry false policyextraL604k15h15 15 15 115260 99881 4 1362001 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_4 : entry false policyextraL604k15h15 15 15 99881 87296 4 1268161 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_5 : entry false policyextraL604k15h15 15 15 87296 77307 4 1185837 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_6 : entry false policyextraL604k15h15 15 15 77307 69564 4 1116167 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_7 : entry false policyextraL604k15h15 15 15 69564 63740 4 1059001 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_8 : entry false policyextraL604k15h15 15 15 63740 59365 4 1013873 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_9 : entry false policyextraL604k15h15 15 15 59365 55979 4 978599 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_10 : entry false policyextraL604k15h15 15 15 55979 53399 4 950397 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_11 : entry false policyextraL604k15h15 15 15 53399 51364 4 928331 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_12 : entry false policyextraL604k15h15 15 15 51364 49818 4 910547 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_13 : entry false policyextraL604k15h15 15 15 49818 48718 4 896799 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_14 : entry false policyextraL604k15h15 15 15 48718 47757 4 886889 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_15 : entry false policyextraL604k15h15 15 15 47757 46909 4 878137 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_16 : entry false policyextraL604k15h15 15 15 46909 46257 4 870341 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_17 : entry false policyextraL604k15h15 15 15 46257 45777 4 864299 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_18 : entry false policyextraL604k15h15 15 15 45777 45419 4 859825 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_19 : entry false policyextraL604k15h15 15 15 45419 45160 4 856471 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_20 : entry false policyextraL604k15h15 15 15 45160 44853 4 854037 0 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_22 : entry false policyextraL604k15h15 15 15 44853 41582 4 851143 0 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_23 : entry false policyextraL604k15h15 15 15 41582 39472 4 819669 0 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_24 : entry false policyextraL604k15h15 15 15 39472 38012 4 798705 0 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_25 : entry false policyextraL604k15h15 15 15 38012 37056 4 783869 0 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_26 : entry false policyextraL604k15h15 15 15 37056 36504 4 773999 0 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_27 : entry false policyextraL604k15h15 15 15 36504 35979 4 768243 0 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_28 : entry false policyextraL604k15h15 15 15 35979 35642 4 762727 0 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_30 : entry false policyextraL604k15h15 15 15 35642 33735 5 759165 0 23534 = true := by
  decide +kernel

private theorem partextraL604k15h15_31 : entry false policyextraL604k15h15 15 15 33735 31990 5 738685 0 23534 = true := by
  decide +kernel

private theorem partextraL604k15h15_32 : entry false policyextraL604k15h15 15 15 31990 30379 5 719431 0 23534 = true := by
  decide +kernel

private theorem partextraL604k15h15_33 : entry false policyextraL604k15h15 15 15 30379 28443 4 975211676394 0 23534 = true := by
  decide +kernel

private theorem partextraL604k15h15_34 : entry false policyextraL604k15h15 15 15 28443 24588 4 984393662996 0 23534 = true := by
  decide +kernel

private theorem partextraL604k15h15_35 : entry false policyextraL604k15h15 15 15 24588 16780 4 1002827634050 0 23534 = true := by
  decide +kernel

private theorem partextraL604k15h15_36 : entry false policyextraL604k15h15 15 15 16780 0 3 522152 0 23534 = true := by
  decide +kernel

private theorem partextraL604k15h15_37 : entry false policyextraL604k15h15 15 15 35642 32972 5 670921 23534 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_38 : entry false policyextraL604k15h15 15 15 32972 30373 5 635447 23534 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_39 : entry false policyextraL604k15h15 15 15 30373 27328 4 882199480908 23534 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_40 : entry false policyextraL604k15h15 15 15 27328 20331 4 552258 23534 47069 = true := by
  decide +kernel

private theorem partextraL604k15h15_41 : entry false policyextraL604k15h15 15 15 20331 1856 4 424216 23534 47069 = true := by
  decide +kernel

private theorem chainextraL604k15h15_42 : ChainAt false policyextraL604k15h15 15 15 1856 23534 47069 :=
  ChainAt.close (by decide +kernel : min 47069 (Maple.exteriorCost 1856) < 23534)

private theorem chainextraL604k15h15_29 : ChainAt false policyextraL604k15h15 15 15 35642 0 47069 :=
  ChainAt.split (mid:=23534) (ChainAt.cons partextraL604k15h15_30 (ChainAt.cons partextraL604k15h15_31 (ChainAt.cons partextraL604k15h15_32 (ChainAt.cons partextraL604k15h15_33 (ChainAt.cons partextraL604k15h15_34 (ChainAt.cons partextraL604k15h15_35 (ChainAt.endAt partextraL604k15h15_36))))))) (ChainAt.cons partextraL604k15h15_37 (ChainAt.cons partextraL604k15h15_38 (ChainAt.cons partextraL604k15h15_39 (ChainAt.cons partextraL604k15h15_40 (ChainAt.cons partextraL604k15h15_41 (chainextraL604k15h15_42))))))

private theorem chainextraL604k15h15_27 : ChainAt false policyextraL604k15h15 15 15 36504 0 47069 :=
  ChainAt.cons partextraL604k15h15_27 (ChainAt.cons partextraL604k15h15_28 (chainextraL604k15h15_29))

private theorem partextraL604k15h15_43 : entry false policyextraL604k15h15 15 15 44853 41100 4 689713 47069 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_44 : entry false policyextraL604k15h15 15 15 41100 37799 5 636573 47069 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_45 : entry false policyextraL604k15h15 15 15 37799 33712 5 585063 47069 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_46 : entry false policyextraL604k15h15 15 15 33712 28489 5 512509 47069 1000000 = true := by
  decide +kernel

private theorem partextraL604k15h15_47 : entry false policyextraL604k15h15 15 15 28489 16893 4 395012 47069 1000000 = true := by
  decide +kernel

private theorem chainextraL604k15h15_48 : ChainAt false policyextraL604k15h15 15 15 16893 47069 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 16893) < 47069)

private theorem chainextraL604k15h15_21 : ChainAt false policyextraL604k15h15 15 15 44853 0 1000000 :=
  ChainAt.split (mid:=47069) (ChainAt.cons partextraL604k15h15_22 (ChainAt.cons partextraL604k15h15_23 (ChainAt.cons partextraL604k15h15_24 (ChainAt.cons partextraL604k15h15_25 (ChainAt.cons partextraL604k15h15_26 (chainextraL604k15h15_27)))))) (ChainAt.cons partextraL604k15h15_43 (ChainAt.cons partextraL604k15h15_44 (ChainAt.cons partextraL604k15h15_45 (ChainAt.cons partextraL604k15h15_46 (ChainAt.cons partextraL604k15h15_47 (chainextraL604k15h15_48))))))

private theorem chainextraL604k15h15_13 : ChainAt false policyextraL604k15h15 15 15 49818 0 1000000 :=
  ChainAt.cons partextraL604k15h15_13 (ChainAt.cons partextraL604k15h15_14 (ChainAt.cons partextraL604k15h15_15 (ChainAt.cons partextraL604k15h15_16 (ChainAt.cons partextraL604k15h15_17 (ChainAt.cons partextraL604k15h15_18 (ChainAt.cons partextraL604k15h15_19 (ChainAt.cons partextraL604k15h15_20 (chainextraL604k15h15_21))))))))

private theorem coverextraL604k15h15 : Covers false policyextraL604k15h15 15 15 :=
  ChainAt.cons partextraL604k15h15_0 (ChainAt.cons partextraL604k15h15_1 (ChainAt.cons partextraL604k15h15_2 (ChainAt.cons partextraL604k15h15_3 (ChainAt.cons partextraL604k15h15_4 (ChainAt.cons partextraL604k15h15_5 (ChainAt.cons partextraL604k15h15_6 (ChainAt.cons partextraL604k15h15_7 (ChainAt.cons partextraL604k15h15_8 (ChainAt.cons partextraL604k15h15_9 (ChainAt.cons partextraL604k15h15_10 (ChainAt.cons partextraL604k15h15_11 (ChainAt.cons partextraL604k15h15_12 (chainextraL604k15h15_13)))))))))))))

theorem rangeextraL604k15h15 : Section 604 631 15 15 :=
  section_of (k:=15) (H:=15) (N:=604) (M:=631) (p:=9331) (u:=98896) (P:=34000) coverextraL604k15h15 tollextraL604k15h15 gainextraL604k15h15
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.SpurExtraLiteCheck
