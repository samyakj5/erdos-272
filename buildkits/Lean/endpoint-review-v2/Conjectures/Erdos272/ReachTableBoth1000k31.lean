module

public import Conjectures.Erdos272.ReachCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1499 with witness sizes from 31 to 89. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1000k31 : Mid.Policy := ⟨1000, 1499, 0, 0, 18034, 95807, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k31 : WorstPoint.checkGains 31 64008 1000 500 = true := by decide +kernel

theorem cBoth1000k31_31 : Covers policyBoth1000k31 31 36 := by
  refine ⟨[(207749,5,2),
    (202187,6,2),
    (182228,6,4),
    (176675,6,4),
    (166899,6,6),
    (161273,6,6),
    (150978,6,9),
    (143380,6,9),
    (134382,6,14),
    (127686,6,14),
    (122533,6,14),
    (111065,6,14),
    (100349,6,9),
    (89489,6,9),
    (79926,5,9),
    (74880,5,6),
    (71211,5,4),
    (67003,5,4),
    (62359,5,4),
    (57192,5,4),
    (51464,5,4),
    (45173,5,4),
    (38158,5,4),
    (30088,5,4),
    (20944,4,4),
    (10600,3,4),
    (0,2,4)],?_⟩
  decide +kernel

theorem cBoth1000k31_37 : Covers policyBoth1000k31 37 43 := by
  refine ⟨[(164790,4,2),
    (131369,6,2),
    (110567,6,2),
    (91321,5,2),
    (76063,5,2),
    (63587,5,2),
    (53921,5,2),
    (46428,5,2),
    (41170,4,2),
    (36262,4,2),
    (31562,4,2),
    (26930,4,2),
    (23043,3,2),
    (17919,3,2),
    (10776,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1000k31_44 : Covers policyBoth1000k31 44 51 := by
  refine ⟨[(119004,4,2),
    (70568,4,2),
    (34377,4,2),
    (9955,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1000k31_52 : Covers policyBoth1000k31 52 60 := by
  refine ⟨[(104784,3,2),
    (45540,3,2),
    (1407,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1000k31_61 : Covers policyBoth1000k31 61 71 := by
  refine ⟨[(73584,3,2),
    (3909,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1000k31_72 : Covers policyBoth1000k31 72 84 := by
  refine ⟨[(80916,2,2),
    (7693,2,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1000k31_85 : Covers policyBoth1000k31 85 89 := by
  refine ⟨[(53065,2,2),
    (3444,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableBoth1000k31 : Table policyBoth1000k31 31 89 := by
  intro h hh hm
  by_cases h31 : h ≤ 36
  · exact ⟨_,_,by omega,h31,cBoth1000k31_31⟩
  by_cases h37 : h ≤ 43
  · exact ⟨_,_,by omega,h37,cBoth1000k31_37⟩
  by_cases h44 : h ≤ 51
  · exact ⟨_,_,by omega,h44,cBoth1000k31_44⟩
  by_cases h52 : h ≤ 60
  · exact ⟨_,_,by omega,h52,cBoth1000k31_52⟩
  by_cases h61 : h ≤ 71
  · exact ⟨_,_,by omega,h61,cBoth1000k31_61⟩
  by_cases h72 : h ≤ 84
  · exact ⟨_,_,by omega,h72,cBoth1000k31_72⟩
  exact ⟨_,_,by omega,by omega,cBoth1000k31_85⟩

end Conjectures.Erdos272.ShortBound.Reach
