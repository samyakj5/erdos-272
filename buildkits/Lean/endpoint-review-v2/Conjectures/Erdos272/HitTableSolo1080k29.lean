module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1080 through 1099 with witness sizes from 29 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policySolo1080k29 : Mid.Policy := ⟨1080, 1099, 8, 5, 8271, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partSolo1080k29_29_0 : entry policySolo1080k29 29 32 254000 140800 2 1 = true := by decide +kernel

private theorem partSolo1080k29_29_1 : entry policySolo1080k29 29 32 140800 102710 3 1 = true := by decide +kernel

private theorem partSolo1080k29_29_2 : entry policySolo1080k29 29 32 102710 72982 4 1 = true := by decide +kernel

private theorem partSolo1080k29_29_3 : entry policySolo1080k29 29 32 72982 57440 5 1 = true := by decide +kernel

private theorem partSolo1080k29_29_4 : entry policySolo1080k29 29 32 57440 51230 5 1 = true := by decide +kernel

private theorem partSolo1080k29_29_5 : entry policySolo1080k29 29 32 51230 47197 5 0 = true := by decide +kernel

private theorem partSolo1080k29_29_6 : entry policySolo1080k29 29 32 47197 42446 5 0 = true := by decide +kernel

private theorem partSolo1080k29_29_7 : entry policySolo1080k29 29 32 42446 36548 5 0 = true := by decide +kernel

private theorem partSolo1080k29_29_8 : entry policySolo1080k29 29 32 36548 28984 5 0 = true := by decide +kernel

private theorem partSolo1080k29_29_9 : entry policySolo1080k29 29 32 28984 21196 4 0 = true := by decide +kernel

private theorem partSolo1080k29_29_10 : entry policySolo1080k29 29 32 21196 8934 4 0 = true := by decide +kernel

private theorem partSolo1080k29_29_11 : entry policySolo1080k29 29 32 8934 0 2 0 = true := by decide +kernel

theorem cSolo1080k29_29 : Covers policySolo1080k29 29 32 :=
  ChainAt.cons partSolo1080k29_29_0 (ChainAt.cons partSolo1080k29_29_1 (ChainAt.cons partSolo1080k29_29_2 (ChainAt.cons partSolo1080k29_29_3 (ChainAt.cons partSolo1080k29_29_4 (ChainAt.cons partSolo1080k29_29_5 (ChainAt.cons partSolo1080k29_29_6 (ChainAt.cons partSolo1080k29_29_7 (ChainAt.cons partSolo1080k29_29_8 (ChainAt.cons partSolo1080k29_29_9 (ChainAt.cons partSolo1080k29_29_10 (ChainAt.endAt partSolo1080k29_29_11)))))))))))

theorem cSolo1080k29_33 : Covers policySolo1080k29 33 33 := by
  refine ⟨[(153783,2,1),
    (109301,3,1),
    (77715,4,1),
    (58454,5,0),
    (45370,4,0),
    (31193,4,0),
    (13858,4,0),
    (6078,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSolo1080k29 : Table policySolo1080k29 29 33 := by
  intro h hh hm
  by_cases h29 : h ≤ 32
  · exact ⟨_,_,by omega,h29,cSolo1080k29_29⟩
  exact ⟨_,_,by omega,by omega,cSolo1080k29_33⟩

end Conjectures.Erdos272.ShortBound.HitCheck
