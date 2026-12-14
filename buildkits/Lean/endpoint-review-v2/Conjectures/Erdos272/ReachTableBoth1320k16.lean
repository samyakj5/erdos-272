module

public import Conjectures.Erdos272.ReachCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1499 with witness sizes from 16 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k16 : Mid.Policy := ⟨1320, 1499, 0, 0, 13662, 92005, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k16 : WorstPoint.checkGains 16 41208 1320 180 = true := by decide +kernel

theorem cBoth1320k16_16 : Covers policyBoth1320k16 16 16 := by
  refine ⟨[(102692,1,2),
    (88403,2,4),
    (80037,2,4),
    (78202,2,4),
    (69744,2,6),
    (65563,3,6),
    (52939,3,9),
    (47858,3,9),
    (37931,3,21),
    (31576,3,21),
    (26231,3,21),
    (23394,3,21),
    (19067,3,32),
    (14354,3,32),
    (10257,3,21),
    (3973,4,21),
    (967,3,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBoth1320k16_17 : Covers policyBoth1320k16 17 17 := by
  refine ⟨[(127692,1,2),
    (105869,2,4),
    (96236,2,4),
    (92272,3,4),
    (73855,3,6),
    (68725,3,6),
    (57039,3,9),
    (52811,3,9),
    (47632,3,14),
    (40468,3,21),
    (34944,3,32),
    (31907,3,32),
    (28438,4,32),
    (26122,4,32),
    (23865,4,32),
    (21186,4,32),
    (17948,4,32),
    (13895,4,32),
    (9696,4,21),
    (5105,4,21),
    (286,4,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableBoth1320k16 : Table policyBoth1320k16 16 17 := by
  intro h hh hm
  by_cases h16 : h ≤ 16
  · exact ⟨_,_,by omega,h16,cBoth1320k16_16⟩
  exact ⟨_,_,by omega,by omega,cBoth1320k16_17⟩

end Conjectures.Erdos272.ShortBound.Reach
