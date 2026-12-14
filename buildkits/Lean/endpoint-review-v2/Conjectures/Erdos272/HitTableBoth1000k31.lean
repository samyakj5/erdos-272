module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 31 to 53. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k31 : Mid.Policy := ⟨1000, 1099, 8, 5, 11091, 99377, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k31 : WorstPoint.checkGains 31 64008 1000 100 = true := by decide +kernel

theorem cBoth1000k31_31 : Covers policyBoth1000k31 31 36 := by
  refine ⟨[(180536,4,2),
    (160142,6,2),
    (148898,5,2),
    (140210,5,2),
    (134238,5,2),
    (130145,5,2),
    (127290,5,2),
    (125326,5,2),
    (104587,5,4),
    (99390,5,2),
    (94998,5,2),
    (91321,5,2),
    (88231,5,2),
    (85532,5,2),
    (83294,5,2),
    (57089,4,4),
    (29441,4,4),
    (3112,3,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1000k31_37 : Covers policyBoth1000k31 37 43 := by
  refine ⟨[(129149,4,2),
    (90147,4,2),
    (54451,4,2),
    (31977,3,2),
    (9961,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1000k31_44 : Covers policyBoth1000k31 44 51 := by
  refine ⟨[(109253,3,2),
    (50960,3,2),
    (6304,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1000k31_52 : Covers policyBoth1000k31 52 53 := by
  refine ⟨[(113898,2,2),
    (28988,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableBoth1000k31 : Table policyBoth1000k31 31 53 := by
  intro h hh hm
  by_cases h31 : h ≤ 36
  · exact ⟨_,_,by omega,h31,cBoth1000k31_31⟩
  by_cases h37 : h ≤ 43
  · exact ⟨_,_,by omega,h37,cBoth1000k31_37⟩
  by_cases h44 : h ≤ 51
  · exact ⟨_,_,by omega,h44,cBoth1000k31_44⟩
  exact ⟨_,_,by omega,by omega,cBoth1000k31_52⟩

end Conjectures.Erdos272.ShortBound.HitCheck
