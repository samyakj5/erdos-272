module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1151 through 1199 with witness sizes from 21 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1151k21 : Mid.Policy := ⟨1151, 1199, 7, 5, 9318, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSoloCell1151k21_21 : Covers policySoloCell1151k21 21 22 := by
  refine ⟨[(105901,1,1),
    (59109,2,1),
    (34399,3,1),
    (23322,3,1),
    (12077,4,1),
    (2051,4,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem cSoloCell1151k21_23 : Covers policySoloCell1151k21 23 23 := by
  refine ⟨[(131966,1,1),
    (81700,2,1),
    (63467,2,1),
    (40719,3,1),
    (25300,4,1),
    (16208,4,1),
    (9374,4,1),
    (0,3,0)],?_⟩
  decide +kernel

private theorem partSoloCell1151k21_24_0 : entry policySoloCell1151k21 24 24 254000 159768 1 1 = true := by decide +kernel

private theorem partSoloCell1151k21_24_1 : entry policySoloCell1151k21 24 24 159768 95735 2 1 = true := by decide +kernel

private theorem partSoloCell1151k21_24_2 : entry policySoloCell1151k21 24 24 95735 59352 3 1 = true := by decide +kernel

private theorem partSoloCell1151k21_24_3 : entry policySoloCell1151k21 24 24 59352 39657 4 1 = true := by decide +kernel

private theorem partSoloCell1151k21_24_4 : entry policySoloCell1151k21 24 24 39657 30340 4 1 = true := by decide +kernel

private theorem partSoloCell1151k21_24_5 : entry policySoloCell1151k21 24 24 30340 23129 5 1 = true := by decide +kernel

private theorem partSoloCell1151k21_24_6 : entry policySoloCell1151k21 24 24 23129 17423 5 1 = true := by decide +kernel

private theorem partSoloCell1151k21_24_7 : entry policySoloCell1151k21 24 24 17423 13367 4 0 = true := by decide +kernel

private theorem partSoloCell1151k21_24_8 : entry policySoloCell1151k21 24 24 13367 3513 4 0 = true := by decide +kernel

private theorem partSoloCell1151k21_24_9 : entry policySoloCell1151k21 24 24 3513 0 2 0 = true := by decide +kernel

theorem cSoloCell1151k21_24 : Covers policySoloCell1151k21 24 24 :=
  ChainAt.cons partSoloCell1151k21_24_0 (ChainAt.cons partSoloCell1151k21_24_1 (ChainAt.cons partSoloCell1151k21_24_2 (ChainAt.cons partSoloCell1151k21_24_3 (ChainAt.cons partSoloCell1151k21_24_4 (ChainAt.cons partSoloCell1151k21_24_5 (ChainAt.cons partSoloCell1151k21_24_6 (ChainAt.cons partSoloCell1151k21_24_7 (ChainAt.cons partSoloCell1151k21_24_8 (ChainAt.endAt partSoloCell1151k21_24_9)))))))))

theorem tableSoloCell1151k21 : Table policySoloCell1151k21 21 24 := by
  intro h hh hm
  by_cases h21 : h ≤ 22
  · exact ⟨_,_,by omega,h21,cSoloCell1151k21_21⟩
  by_cases h23 : h ≤ 23
  · exact ⟨_,_,by omega,h23,cSoloCell1151k21_23⟩
  exact ⟨_,_,by omega,by omega,cSoloCell1151k21_24⟩

end Conjectures.Erdos272.ShortBound.Ascent
