module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1319 with witness sizes from 16 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k16 : Mid.Policy := ⟨1200, 1319, 7, 5, 14567, 92514, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k16 : WorstPoint.checkGains 16 39569 1200 120 = true := by decide +kernel

theorem cBoth1200k16_16 : Covers policyBoth1200k16 16 16 := by
  refine ⟨[(113320,1,2),
    (93707,2,4),
    (88821,2,4),
    (74758,2,6),
    (69342,3,6),
    (57092,3,9),
    (51930,3,9),
    (46615,3,14),
    (38162,3,21),
    (33484,3,21),
    (28611,3,32),
    (25303,3,32),
    (23524,3,32),
    (20868,3,32),
    (17281,3,32),
    (12995,4,32),
    (8070,4,21),
    (2052,4,21),
    (0,2,9)],?_⟩
  decide +kernel

private theorem partBoth1200k16_17_0 : entry policyBoth1200k16 17 17 254000 139986 1 2 = true := by decide +kernel

private theorem partBoth1200k16_17_1 : entry policyBoth1200k16 17 17 139986 110196 2 4 = true := by decide +kernel

private theorem partBoth1200k16_17_2 : entry policyBoth1200k16 17 17 110196 100631 2 4 = true := by decide +kernel

private theorem partBoth1200k16_17_3 : entry policyBoth1200k16 17 17 100631 95836 3 4 = true := by decide +kernel

private theorem partBoth1200k16_17_4 : entry policyBoth1200k16 17 17 95836 77366 3 6 = true := by decide +kernel

private theorem partBoth1200k16_17_5 : entry policyBoth1200k16 17 17 77366 72079 3 6 = true := by decide +kernel

private theorem partBoth1200k16_17_6 : entry policyBoth1200k16 17 17 72079 61211 3 9 = true := by decide +kernel

private theorem partBoth1200k16_17_7 : entry policyBoth1200k16 17 17 61211 57066 3 9 = true := by decide +kernel

private theorem partBoth1200k16_17_8 : entry policyBoth1200k16 17 17 57066 48710 3 21 = true := by decide +kernel

private theorem partBoth1200k16_17_9 : entry policyBoth1200k16 17 17 48710 44265 3 21 = true := by decide +kernel

private theorem partBoth1200k16_17_10 : entry policyBoth1200k16 17 17 44265 40773 3 21 = true := by decide +kernel

private theorem partBoth1200k16_17_11 : entry policyBoth1200k16 17 17 40773 37119 3 32 = true := by decide +kernel

private theorem partBoth1200k16_17_12 : entry policyBoth1200k16 17 17 37119 35414 3 32 = true := by decide +kernel

private theorem partBoth1200k16_17_13 : entry policyBoth1200k16 17 17 35414 32503 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_14 : entry policyBoth1200k16 17 17 32503 30624 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_15 : entry policyBoth1200k16 17 17 30624 28882 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_16 : entry policyBoth1200k16 17 17 28882 27692 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_17 : entry policyBoth1200k16 17 17 27692 26194 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_18 : entry policyBoth1200k16 17 17 26194 25152 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_19 : entry policyBoth1200k16 17 17 25152 24477 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_20 : entry policyBoth1200k16 17 17 24477 23983 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_21 : entry policyBoth1200k16 17 17 23983 22447 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_22 : entry policyBoth1200k16 17 17 22447 21370 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_23 : entry policyBoth1200k16 17 17 21370 19229 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_24 : entry policyBoth1200k16 17 17 19229 17512 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_25 : entry policyBoth1200k16 17 17 17512 14570 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_26 : entry policyBoth1200k16 17 17 14570 11974 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_27 : entry policyBoth1200k16 17 17 11974 8598 4 21 = true := by decide +kernel

private theorem partBoth1200k16_17_28 : entry policyBoth1200k16 17 17 8598 1763 4 32 = true := by decide +kernel

private theorem partBoth1200k16_17_29 : entry policyBoth1200k16 17 17 1763 0 1 2 = true := by decide +kernel

theorem cBoth1200k16_17 : Covers policyBoth1200k16 17 17 :=
  ChainAt.cons partBoth1200k16_17_0 (ChainAt.cons partBoth1200k16_17_1 (ChainAt.cons partBoth1200k16_17_2 (ChainAt.cons partBoth1200k16_17_3 (ChainAt.cons partBoth1200k16_17_4 (ChainAt.cons partBoth1200k16_17_5 (ChainAt.cons partBoth1200k16_17_6 (ChainAt.cons partBoth1200k16_17_7 (ChainAt.cons partBoth1200k16_17_8 (ChainAt.cons partBoth1200k16_17_9 (ChainAt.cons partBoth1200k16_17_10 (ChainAt.cons partBoth1200k16_17_11 (ChainAt.cons partBoth1200k16_17_12 (ChainAt.cons partBoth1200k16_17_13 (ChainAt.cons partBoth1200k16_17_14 (ChainAt.cons partBoth1200k16_17_15 (ChainAt.cons partBoth1200k16_17_16 (ChainAt.cons partBoth1200k16_17_17 (ChainAt.cons partBoth1200k16_17_18 (ChainAt.cons partBoth1200k16_17_19 (ChainAt.cons partBoth1200k16_17_20 (ChainAt.cons partBoth1200k16_17_21 (ChainAt.cons partBoth1200k16_17_22 (ChainAt.cons partBoth1200k16_17_23 (ChainAt.cons partBoth1200k16_17_24 (ChainAt.cons partBoth1200k16_17_25 (ChainAt.cons partBoth1200k16_17_26 (ChainAt.cons partBoth1200k16_17_27 (ChainAt.cons partBoth1200k16_17_28 (ChainAt.endAt partBoth1200k16_17_29)))))))))))))))))))))))))))))

theorem tableBoth1200k16 : Table policyBoth1200k16 16 17 := by
  intro h hh hm
  by_cases h16 : h ≤ 16
  · exact ⟨_,_,by omega,h16,cBoth1200k16_16⟩
  exact ⟨_,_,by omega,by omega,cBoth1200k16_17⟩

end Conjectures.Erdos272.ShortBound.Slope
