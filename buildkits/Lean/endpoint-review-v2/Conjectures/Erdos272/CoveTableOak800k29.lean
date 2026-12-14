module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 29 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak800k29 : Mid.Policy := ⟨800, 849, 3, 2, 11030, 94700, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partOak800k29_29_0 : entry policyOak800k29 29 30 254000 189656 2 1 = true := by decide +kernel

private theorem partOak800k29_29_1 : entry policyOak800k29 29 30 189656 146223 3 1 = true := by decide +kernel

private theorem partOak800k29_29_2 : entry policyOak800k29 29 30 146223 123498 4 1 = true := by decide +kernel

private theorem partOak800k29_29_3 : entry policyOak800k29 29 30 123498 106978 5 1 = true := by decide +kernel

private theorem partOak800k29_29_4 : entry policyOak800k29 29 30 106978 90916 5 998 = true := by decide +kernel

private theorem partOak800k29_29_5 : entry policyOak800k29 29 30 90916 79478 5 0 = true := by decide +kernel

private theorem partOak800k29_29_6 : entry policyOak800k29 29 30 79478 68658 5 0 = true := by decide +kernel

private theorem partOak800k29_29_7 : entry policyOak800k29 29 30 68658 57893 5 0 = true := by decide +kernel

private theorem partOak800k29_29_8 : entry policyOak800k29 29 30 57893 47030 5 0 = true := by decide +kernel

private theorem partOak800k29_29_9 : entry policyOak800k29 29 30 47030 38033 4 0 = true := by decide +kernel

private theorem partOak800k29_29_10 : entry policyOak800k29 29 30 38033 27059 4 0 = true := by decide +kernel

private theorem partOak800k29_29_11 : entry policyOak800k29 29 30 27059 11767 4 0 = true := by decide +kernel

private theorem partOak800k29_29_12 : entry policyOak800k29 29 30 11767 0 2 0 = true := by decide +kernel

theorem cOak800k29_29 : Covers policyOak800k29 29 30 :=
  ChainAt.cons partOak800k29_29_0 (ChainAt.cons partOak800k29_29_1 (ChainAt.cons partOak800k29_29_2 (ChainAt.cons partOak800k29_29_3 (ChainAt.cons partOak800k29_29_4 (ChainAt.cons partOak800k29_29_5 (ChainAt.cons partOak800k29_29_6 (ChainAt.cons partOak800k29_29_7 (ChainAt.cons partOak800k29_29_8 (ChainAt.cons partOak800k29_29_9 (ChainAt.cons partOak800k29_29_10 (ChainAt.cons partOak800k29_29_11 (ChainAt.endAt partOak800k29_29_12))))))))))))

theorem cOak800k29_31 : Covers policyOak800k29 31 32 := by
  refine ⟨[(177091,3,1),
    (137719,5,1),
    (124768,5,0),
    (109570,5,0),
    (87973,5,0),
    (69171,5,0),
    (56450,4,0),
    (43512,4,0),
    (29416,4,0),
    (12081,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak800k29 : Table policyOak800k29 29 32 := by
  intro h hh hm
  by_cases h29 : h ≤ 30
  · exact ⟨_,_,by omega,h29,cOak800k29_29⟩
  exact ⟨_,_,by omega,by omega,cOak800k29_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
