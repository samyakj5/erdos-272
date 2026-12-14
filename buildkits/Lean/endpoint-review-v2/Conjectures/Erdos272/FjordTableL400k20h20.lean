module

public import Conjectures.Erdos272.FjordLiteChain

/-! Refined column bounds for boards 400 to 449, witness sizes 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.FjordLiteCheck
open Conjectures.Erdos272.ShortBound.FjordCheck (entry ChainAt Covers)

set_option maxRecDepth 60000
set_option maxHeartbeats 110000000

def policyL400k20h20 : Mid.Policy := ⟨400, 449, 39, 20, 17138, 110794, false⟩

private theorem gainL400k20h20 : WorstPoint.Gram.checkGain true 19 45981 400 50 = true := by
  decide +kernel

private theorem tollL400k20h20 : WorstPoint.crestToll policyL400k20h20 20 := by
  unfold WorstPoint.crestToll
  decide +kernel

private theorem partL400k20h20_1 : entry false policyL400k20h20 20 20 254000 235367 5 8622017244008622 0 500000 = true := by
  decide +kernel

private theorem partL400k20h20_2 : entry false policyL400k20h20 20 20 235367 230870 5 8620017241954206 0 500000 = true := by
  decide +kernel

private theorem partL400k20h20_3 : entry false policyL400k20h20 20 20 230870 228946 5 8620017241935578 0 500000 = true := by
  decide +kernel

private theorem partL400k20h20_4 : entry false policyL400k20h20 20 20 228946 227384 5 8620017241927554 0 500000 = true := by
  decide +kernel

private theorem partL400k20h20_6 : entry false policyL400k20h20 20 20 227384 223080 5 15136091761989016 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_7 : entry false policyL400k20h20 20 20 223080 215111 5 14696104131983688 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_8 : entry false policyL400k20h20 20 20 215111 207565 5 13882127217973538 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_9 : entry false policyL400k20h20 20 20 207565 199869 5 13180149437963630 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_10 : entry false policyL400k20h20 20 20 199869 192785 5 12586172571953254 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_11 : entry false policyL400k20h20 20 20 192785 187354 5 12042194079943328 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_12 : entry false policyL400k20h20 20 20 187354 181657 5 11624210707935460 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_13 : entry false policyL400k20h20 20 20 181657 172370 5 11188228287926948 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_14 : entry false policyL400k20h20 20 20 172370 162625 5 10482257255912472 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_15 : entry false policyL400k20h20 20 20 162625 152649 5 9746288075896400 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_16 : entry false policyL400k20h20 20 20 152649 142592 5 8994320085878904 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_17 : entry false policyL400k20h20 20 20 142592 131705 5 8244352859860070 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_18 : entry false policyL400k20h20 20 20 131705 122364 4 8274451201899574 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_19 : entry false policyL400k20h20 20 20 122364 104715 4 6984013969411208 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_20 : entry false policyL400k20h20 20 20 104715 78611 4 4884009769304272 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_21 : entry false policyL400k20h20 20 20 78611 43200 5 3332006665129840 0 250000 = true := by
  decide +kernel

private theorem partL400k20h20_22 : entry false policyL400k20h20 20 20 43200 0 4 1436002872837822 0 250000 = true := by
  decide +kernel

private theorem chainL400k20h20_13 : ChainAt false policyL400k20h20 20 20 181657 0 250000 :=
  ChainAt.cons partL400k20h20_13 (ChainAt.cons partL400k20h20_14 (ChainAt.cons partL400k20h20_15 (ChainAt.cons partL400k20h20_16 (ChainAt.cons partL400k20h20_17 (ChainAt.cons partL400k20h20_18 (ChainAt.cons partL400k20h20_19 (ChainAt.cons partL400k20h20_20 (ChainAt.cons partL400k20h20_21 (ChainAt.endAt partL400k20h20_22)))))))))

private theorem partL400k20h20_23 : entry false policyL400k20h20 20 20 227384 202133 5 8620017241887718 250000 500000 = true := by
  decide +kernel

private theorem partL400k20h20_24 : entry false policyL400k20h20 20 20 202133 189518 5 7756015513731004 250000 500000 = true := by
  decide +kernel

private theorem partL400k20h20_25 : entry false policyL400k20h20 20 20 189518 176044 5 6948013897644330 250000 500000 = true := by
  decide +kernel

private theorem partL400k20h20_26 : entry false policyL400k20h20 20 20 176044 152878 5 6762013525544576 250000 500000 = true := by
  decide +kernel

private theorem partL400k20h20_27 : entry false policyL400k20h20 20 20 152878 119278 5 6246012493345542 250000 500000 = true := by
  decide +kernel

private theorem partL400k20h20_28 : entry false policyL400k20h20 20 20 119278 68808 5 4734009468907790 250000 500000 = true := by
  decide +kernel

private theorem chainL400k20h20_29 : ChainAt false policyL400k20h20 20 20 68808 250000 500000 :=
  ChainAt.close (by decide +kernel : min 500000 (Maple.exteriorCost 68808) < 250000)

private theorem chainL400k20h20_5 : ChainAt false policyL400k20h20 20 20 227384 0 500000 :=
  ChainAt.split (mid:=250000) (ChainAt.cons partL400k20h20_6 (ChainAt.cons partL400k20h20_7 (ChainAt.cons partL400k20h20_8 (ChainAt.cons partL400k20h20_9 (ChainAt.cons partL400k20h20_10 (ChainAt.cons partL400k20h20_11 (ChainAt.cons partL400k20h20_12 (chainL400k20h20_13)))))))) (ChainAt.cons partL400k20h20_23 (ChainAt.cons partL400k20h20_24 (ChainAt.cons partL400k20h20_25 (ChainAt.cons partL400k20h20_26 (ChainAt.cons partL400k20h20_27 (ChainAt.cons partL400k20h20_28 (chainL400k20h20_29)))))))

private theorem partL400k20h20_30 : entry false policyL400k20h20 20 20 254000 222302 5 1000 500000 1000000 = true := by
  decide +kernel

private theorem partL400k20h20_31 : entry false policyL400k20h20 20 20 222302 187646 5 4958009917756170 500000 1000000 = true := by
  decide +kernel

private theorem partL400k20h20_32 : entry false policyL400k20h20 20 20 187646 127552 5 5462010925058796 500000 1000000 = true := by
  decide +kernel

private theorem chainL400k20h20_33 : ChainAt false policyL400k20h20 20 20 127552 500000 1000000 :=
  ChainAt.close (by decide +kernel : min 1000000 (Maple.exteriorCost 127552) < 500000)

private theorem chainL400k20h20_0 : ChainAt false policyL400k20h20 20 20 254000 0 1000000 :=
  ChainAt.split (mid:=500000) (ChainAt.cons partL400k20h20_1 (ChainAt.cons partL400k20h20_2 (ChainAt.cons partL400k20h20_3 (ChainAt.cons partL400k20h20_4 (chainL400k20h20_5))))) (ChainAt.cons partL400k20h20_30 (ChainAt.cons partL400k20h20_31 (ChainAt.cons partL400k20h20_32 (chainL400k20h20_33))))

private theorem coverL400k20h20 : Covers false policyL400k20h20 20 20 :=
  chainL400k20h20_0

theorem rangeL400k20h20 : Section 400 449 20 20 :=
  section_of (N:=400) (M:=449) (k:=20) (H:=20) (p:=17138) (u:=110794) (P:=45981) coverL400k20h20 tollL400k20h20 gainL400k20h20
    (by decide +kernel) (by decide +kernel)

end Conjectures.Erdos272.ShortBound.FjordLiteCheck
