module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 12 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k12 : Mid.Policy := ⟨1100, 1199, 7, 5, 8646, 90916, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k12 : WorstPoint.checkGains 12 28778 1100 100 = true := by decide +kernel

theorem cBoth1100k12_12 : Covers policyBoth1100k12 12 12 := by
  refine ⟨[(33630,1,1),
    (13718,2,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem cBoth1100k12_13 : Covers policyBoth1100k12 13 13 := by
  refine ⟨[(56357,1,1),
    (32464,2,1),
    (19440,2,1),
    (10713,2,1),
    (3127,2,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem cBoth1100k12_14 : Covers policyBoth1100k12 14 14 := by
  refine ⟨[(79994,1,1),
    (49044,2,1),
    (36142,2,1),
    (29740,2,1),
    (21170,3,1),
    (12925,3,1),
    (2739,3,1),
    (0,2,0)],?_⟩
  decide +kernel

private theorem partBoth1100k12_15_0 : entry policyBoth1100k12 15 15 254000 106357 1 1 = true := by decide +kernel

private theorem partBoth1100k12_15_1 : entry policyBoth1100k12 15 15 106357 66792 2 1 = true := by decide +kernel

private theorem partBoth1100k12_15_2 : entry policyBoth1100k12 15 15 66792 53142 2 1 = true := by decide +kernel

private theorem partBoth1100k12_15_3 : entry policyBoth1100k12 15 15 53142 40781 3 1 = true := by decide +kernel

private theorem partBoth1100k12_15_4 : entry policyBoth1100k12 15 15 40781 31966 3 1 = true := by decide +kernel

private theorem partBoth1100k12_15_5 : entry policyBoth1100k12 15 15 31966 25366 3 1 = true := by decide +kernel

private theorem partBoth1100k12_15_6 : entry policyBoth1100k12 15 15 25366 20711 3 1 = true := by decide +kernel

private theorem partBoth1100k12_15_7 : entry policyBoth1100k12 15 15 20711 16303 3 1 = true := by decide +kernel

private theorem partBoth1100k12_15_8 : entry policyBoth1100k12 15 15 16303 10529 3 1 = true := by decide +kernel

private theorem partBoth1100k12_15_9 : entry policyBoth1100k12 15 15 10529 4095 3 1 = true := by decide +kernel

private theorem partBoth1100k12_15_10 : entry policyBoth1100k12 15 15 4095 0 2 0 = true := by decide +kernel

theorem cBoth1100k12_15 : Covers policyBoth1100k12 15 15 :=
  ChainAt.cons partBoth1100k12_15_0 (ChainAt.cons partBoth1100k12_15_1 (ChainAt.cons partBoth1100k12_15_2 (ChainAt.cons partBoth1100k12_15_3 (ChainAt.cons partBoth1100k12_15_4 (ChainAt.cons partBoth1100k12_15_5 (ChainAt.cons partBoth1100k12_15_6 (ChainAt.cons partBoth1100k12_15_7 (ChainAt.cons partBoth1100k12_15_8 (ChainAt.cons partBoth1100k12_15_9 (ChainAt.endAt partBoth1100k12_15_10))))))))))

theorem tableBoth1100k12 : Table policyBoth1100k12 12 15 := by
  intro h hh hm
  by_cases h12 : h ≤ 12
  · exact ⟨_,_,by omega,h12,cBoth1100k12_12⟩
  by_cases h13 : h ≤ 13
  · exact ⟨_,_,by omega,h13,cBoth1100k12_13⟩
  by_cases h14 : h ≤ 14
  · exact ⟨_,_,by omega,h14,cBoth1100k12_14⟩
  exact ⟨_,_,by omega,by omega,cBoth1100k12_15⟩

end Conjectures.Erdos272.ShortBound.Ascent
