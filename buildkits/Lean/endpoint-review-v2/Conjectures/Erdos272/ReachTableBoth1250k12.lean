module

public import Conjectures.Erdos272.ReachCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1250 through 1499 with witness sizes from 12 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1250k12 : Mid.Policy := ⟨1250, 1499, 0, 0, 14428, 90034, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1250k12 : WorstPoint.checkGains 12 29392 1250 250 = true := by decide +kernel

theorem cBoth1250k12_12 : Covers policyBoth1250k12 12 12 := by
  refine ⟨[(25966,1,2),
    (19735,2,9),
    (16493,2,9),
    (9939,2,14),
    (4906,2,14),
    (1105,2,14),
    (0,2,14)],?_⟩
  decide +kernel

theorem cBoth1250k12_13 : Covers policyBoth1250k12 13 13 := by
  refine ⟨[(45966,1,2),
    (43534,2,6),
    (36693,2,9),
    (29443,2,9),
    (26299,2,9),
    (20179,2,21),
    (12951,2,32),
    (7734,2,21),
    (0,3,21)],?_⟩
  decide +kernel

theorem cBoth1250k12_14 : Covers policyBoth1250k12 14 14 := by
  refine ⟨[(67566,1,2),
    (61209,2,6),
    (58721,2,6),
    (48436,2,9),
    (44350,2,9),
    (41058,2,14),
    (34861,2,21),
    (30652,2,32),
    (28057,2,32),
    (24749,3,21),
    (21352,3,32),
    (17062,3,32),
    (11411,3,32),
    (5139,3,21),
    (0,3,21)],?_⟩
  decide +kernel

theorem cBoth1250k12_15 : Covers policyBoth1250k12 15 15 := by
  refine ⟨[(90766,1,2),
    (86879,2,4),
    (80923,2,4),
    (79495,2,4),
    (70199,2,6),
    (67863,2,6),
    (57826,2,9),
    (55235,2,9),
    (49132,2,21),
    (42358,3,21),
    (37513,3,21),
    (32417,3,32),
    (28945,3,32),
    (26180,3,32),
    (24530,3,32),
    (23580,3,32),
    (23044,3,32),
    (20872,3,32),
    (19436,3,32),
    (16334,3,32),
    (13862,3,32),
    (11107,3,21),
    (8361,3,21),
    (2575,3,32),
    (135,3,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableBoth1250k12 : Table policyBoth1250k12 12 15 := by
  intro h hh hm
  by_cases h12 : h ≤ 12
  · exact ⟨_,_,by omega,h12,cBoth1250k12_12⟩
  by_cases h13 : h ≤ 13
  · exact ⟨_,_,by omega,h13,cBoth1250k12_13⟩
  by_cases h14 : h ≤ 14
  · exact ⟨_,_,by omega,h14,cBoth1250k12_14⟩
  exact ⟨_,_,by omega,by omega,cBoth1250k12_15⟩

end Conjectures.Erdos272.ShortBound.Reach
