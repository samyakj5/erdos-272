module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 775 with witness sizes from 25 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear740k25 : Mid.Policy := ⟨740, 775, 2, 1, 11726, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear740k25_25 : Covers policyPear740k25 25 26 := by
  refine ⟨[(115150,1,1),
    (72301,2,1),
    (56971,2,998),
    (38759,3,998),
    (26417,4,998),
    (19990,4,998),
    (12938,5,998),
    (7419,4,0),
    (3055,2,0),
    (0,2,0)],?_⟩
  decide +kernel

private theorem partPear740k25_27_0 : entry policyPear740k25 27 28 254000 148933 1 1 = true := by decide +kernel

private theorem partPear740k25_27_1 : entry policyPear740k25 27 28 148933 96740 2 1 = true := by decide +kernel

private theorem partPear740k25_27_2 : entry policyPear740k25 27 28 96740 60840 3 998 = true := by decide +kernel

private theorem partPear740k25_27_3 : entry policyPear740k25 27 28 60840 44312 4 998 = true := by decide +kernel

private theorem partPear740k25_27_4 : entry policyPear740k25 27 28 44312 38157 4 998 = true := by decide +kernel

private theorem partPear740k25_27_5 : entry policyPear740k25 27 28 38157 32497 5 998 = true := by decide +kernel

private theorem partPear740k25_27_6 : entry policyPear740k25 27 28 32497 28989 5 998 = true := by decide +kernel

private theorem partPear740k25_27_7 : entry policyPear740k25 27 28 28989 26847 5 998 = true := by decide +kernel

private theorem partPear740k25_27_8 : entry policyPear740k25 27 28 26847 25386 5 998 = true := by decide +kernel

private theorem partPear740k25_27_9 : entry policyPear740k25 27 28 25386 24240 6 998 = true := by decide +kernel

private theorem partPear740k25_27_10 : entry policyPear740k25 27 28 24240 22782 5 0 = true := by decide +kernel

private theorem partPear740k25_27_11 : entry policyPear740k25 27 28 22782 21208 4 0 = true := by decide +kernel

private theorem partPear740k25_27_12 : entry policyPear740k25 27 28 21208 18276 4 0 = true := by decide +kernel

private theorem partPear740k25_27_13 : entry policyPear740k25 27 28 18276 13826 4 0 = true := by decide +kernel

private theorem partPear740k25_27_14 : entry policyPear740k25 27 28 13826 6004 4 0 = true := by decide +kernel

private theorem partPear740k25_27_15 : entry policyPear740k25 27 28 6004 0 2 0 = true := by decide +kernel

theorem cPear740k25_27 : Covers policyPear740k25 27 28 :=
  ChainAt.cons partPear740k25_27_0 (ChainAt.cons partPear740k25_27_1 (ChainAt.cons partPear740k25_27_2 (ChainAt.cons partPear740k25_27_3 (ChainAt.cons partPear740k25_27_4 (ChainAt.cons partPear740k25_27_5 (ChainAt.cons partPear740k25_27_6 (ChainAt.cons partPear740k25_27_7 (ChainAt.cons partPear740k25_27_8 (ChainAt.cons partPear740k25_27_9 (ChainAt.cons partPear740k25_27_10 (ChainAt.cons partPear740k25_27_11 (ChainAt.cons partPear740k25_27_12 (ChainAt.cons partPear740k25_27_13 (ChainAt.cons partPear740k25_27_14 (ChainAt.endAt partPear740k25_27_15)))))))))))))))

private theorem partPear740k25_29_0 : entry policyPear740k25 29 29 254000 184069 1 1 = true := by decide +kernel

private theorem partPear740k25_29_1 : entry policyPear740k25 29 29 184069 114571 2 1 = true := by decide +kernel

private theorem partPear740k25_29_2 : entry policyPear740k25 29 29 114571 83204 3 1 = true := by decide +kernel

private theorem partPear740k25_29_3 : entry policyPear740k25 29 29 83204 59180 4 998 = true := by decide +kernel

private theorem partPear740k25_29_4 : entry policyPear740k25 29 29 59180 48465 5 998 = true := by decide +kernel

private theorem partPear740k25_29_5 : entry policyPear740k25 29 29 48465 43577 5 998 = true := by decide +kernel

private theorem partPear740k25_29_6 : entry policyPear740k25 29 29 43577 41185 5 998 = true := by decide +kernel

private theorem partPear740k25_29_7 : entry policyPear740k25 29 29 41185 39812 5 0 = true := by decide +kernel

private theorem partPear740k25_29_8 : entry policyPear740k25 29 29 39812 37895 5 0 = true := by decide +kernel

private theorem partPear740k25_29_9 : entry policyPear740k25 29 29 37895 35865 5 0 = true := by decide +kernel

private theorem partPear740k25_29_10 : entry policyPear740k25 29 29 35865 33209 5 0 = true := by decide +kernel

private theorem partPear740k25_29_11 : entry policyPear740k25 29 29 33209 29891 5 0 = true := by decide +kernel

private theorem partPear740k25_29_12 : entry policyPear740k25 29 29 29891 25602 5 0 = true := by decide +kernel

private theorem partPear740k25_29_13 : entry policyPear740k25 29 29 25602 20849 4 0 = true := by decide +kernel

private theorem partPear740k25_29_14 : entry policyPear740k25 29 29 20849 13843 4 0 = true := by decide +kernel

private theorem partPear740k25_29_15 : entry policyPear740k25 29 29 13843 5060 3 0 = true := by decide +kernel

private theorem partPear740k25_29_16 : entry policyPear740k25 29 29 5060 0 2 0 = true := by decide +kernel

theorem cPear740k25_29 : Covers policyPear740k25 29 29 :=
  ChainAt.cons partPear740k25_29_0 (ChainAt.cons partPear740k25_29_1 (ChainAt.cons partPear740k25_29_2 (ChainAt.cons partPear740k25_29_3 (ChainAt.cons partPear740k25_29_4 (ChainAt.cons partPear740k25_29_5 (ChainAt.cons partPear740k25_29_6 (ChainAt.cons partPear740k25_29_7 (ChainAt.cons partPear740k25_29_8 (ChainAt.cons partPear740k25_29_9 (ChainAt.cons partPear740k25_29_10 (ChainAt.cons partPear740k25_29_11 (ChainAt.cons partPear740k25_29_12 (ChainAt.cons partPear740k25_29_13 (ChainAt.cons partPear740k25_29_14 (ChainAt.cons partPear740k25_29_15 (ChainAt.endAt partPear740k25_29_16))))))))))))))))

theorem cPear740k25_30 : Covers policyPear740k25 30 30 := by
  refine ⟨[(185420,1,1),
    (114525,2,1),
    (81453,3,1),
    (58701,4,998),
    (48308,5,998),
    (43750,5,998),
    (40517,5,0),
    (36799,5,0),
    (32563,5,0),
    (27610,5,0),
    (22212,4,0),
    (14788,4,0),
    (7045,3,0),
    (0,2,0)],?_⟩
  decide +kernel

private theorem partPear740k25_31_0 : entry policyPear740k25 31 31 254000 223257 1 1 = true := by decide +kernel

private theorem partPear740k25_31_1 : entry policyPear740k25 31 31 223257 132414 2 1 = true := by decide +kernel

private theorem partPear740k25_31_2 : entry policyPear740k25 31 31 132414 104179 3 1 = true := by decide +kernel

private theorem partPear740k25_31_3 : entry policyPear740k25 31 31 104179 75039 4 998 = true := by decide +kernel

private theorem partPear740k25_31_4 : entry policyPear740k25 31 31 75039 62116 5 998 = true := by decide +kernel

private theorem partPear740k25_31_5 : entry policyPear740k25 31 31 62116 56810 5 0 = true := by decide +kernel

private theorem partPear740k25_31_6 : entry policyPear740k25 31 31 56810 51718 5 0 = true := by decide +kernel

private theorem partPear740k25_31_7 : entry policyPear740k25 31 31 51718 46711 5 0 = true := by decide +kernel

private theorem partPear740k25_31_8 : entry policyPear740k25 31 31 46711 41560 5 0 = true := by decide +kernel

private theorem partPear740k25_31_9 : entry policyPear740k25 31 31 41560 36252 5 0 = true := by decide +kernel

private theorem partPear740k25_31_10 : entry policyPear740k25 31 31 36252 30059 5 0 = true := by decide +kernel

private theorem partPear740k25_31_11 : entry policyPear740k25 31 31 30059 24642 4 0 = true := by decide +kernel

private theorem partPear740k25_31_12 : entry policyPear740k25 31 31 24642 16974 4 0 = true := by decide +kernel

private theorem partPear740k25_31_13 : entry policyPear740k25 31 31 16974 7192 4 0 = true := by decide +kernel

private theorem partPear740k25_31_14 : entry policyPear740k25 31 31 7192 0 2 0 = true := by decide +kernel

theorem cPear740k25_31 : Covers policyPear740k25 31 31 :=
  ChainAt.cons partPear740k25_31_0 (ChainAt.cons partPear740k25_31_1 (ChainAt.cons partPear740k25_31_2 (ChainAt.cons partPear740k25_31_3 (ChainAt.cons partPear740k25_31_4 (ChainAt.cons partPear740k25_31_5 (ChainAt.cons partPear740k25_31_6 (ChainAt.cons partPear740k25_31_7 (ChainAt.cons partPear740k25_31_8 (ChainAt.cons partPear740k25_31_9 (ChainAt.cons partPear740k25_31_10 (ChainAt.cons partPear740k25_31_11 (ChainAt.cons partPear740k25_31_12 (ChainAt.cons partPear740k25_31_13 (ChainAt.endAt partPear740k25_31_14))))))))))))))

theorem tablePear740k25 : Table policyPear740k25 25 31 := by
  intro h hh hm
  by_cases h25 : h ≤ 26
  · exact ⟨_,_,by omega,h25,cPear740k25_25⟩
  by_cases h27 : h ≤ 28
  · exact ⟨_,_,by omega,h27,cPear740k25_27⟩
  by_cases h29 : h ≤ 29
  · exact ⟨_,_,by omega,h29,cPear740k25_29⟩
  by_cases h30 : h ≤ 30
  · exact ⟨_,_,by omega,h30,cPear740k25_30⟩
  exact ⟨_,_,by omega,by omega,cPear740k25_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck
