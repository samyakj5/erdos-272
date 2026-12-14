module

public import Conjectures.Erdos272.MillCheck

/-! Kernel certificate for the upper covering estimate on 2000 to 2199 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mill
open Mid (Policy)

def policyK30 : Policy := ⟨2000, 2199, 36000, 173000, 13900, 94500, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem cK30_30 : Covers policyK30 30 30 := by
  refine ⟨[(120959,5,3),
    (94256,6,5),
    (78435,6,10),
    (69394,6,16),
    (64253,6,21),
    (58655,7,35),
    (55587,7,39),
    (53400,7,44),
    (51829,6,44),
    (49503,6,44),
    (47424,6,39),
    (45115,6,35),
    (41496,6,44),
    (36638,5,35),
    (32294,5,16),
    (25785,5,10),
    (10623,5,14),
    (0,2,10)],?_⟩
  decide +kernel

theorem cK30_31 : Covers policyK30 31 32 := by
  refine ⟨[(131489,5,3),
    (109122,6,5),
    (92919,6,9),
    (81746,7,16),
    (76122,7,21),
    (71353,7,39),
    (68617,6,44),
    (66486,6,44),
    (64137,6,44),
    (61748,6,44),
    (59545,6,44),
    (56660,6,44),
    (53270,6,35),
    (48982,6,31),
    (44720,5,21),
    (38744,5,16),
    (32372,5,9),
    (20758,5,10),
    (827,4,12),
    (0,1,2)],?_⟩
  decide +kernel

theorem cK30_33 : Covers policyK30 33 41 := by
  refine ⟨[(176948,7,3),
    (153780,8,9),
    (144328,7,10),
    (136061,7,16),
    (129680,7,16),
    (123473,7,21),
    (114878,7,21),
    (107892,6,16),
    (99514,6,21),
    (92580,6,16),
    (85407,6,16),
    (78201,6,16),
    (68934,6,21),
    (60780,6,14),
    (52372,5,12),
    (44103,5,7),
    (31828,5,8),
    (11164,5,10),
    (0,3,4)],?_⟩
  decide +kernel

theorem cK30_42 : Covers policyK30 42 50 := by
  refine ⟨[(118277,6,3),
    (75104,6,3),
    (33748,5,5),
    (0,4,5)],?_⟩
  decide +kernel

theorem cK30_51 : Covers policyK30 51 87 := by
  refine ⟨[(91856,6,2),
    (23183,5,4),
    (0,3,2)],?_⟩
  decide +kernel

theorem tableK30 : Table policyK30 30 87 := by
  intro h hh hm
  by_cases h30 : h ≤ 30
  · exact ⟨_,_,by omega,h30,cK30_30⟩
  by_cases h31 : h ≤ 32
  · exact ⟨_,_,by omega,h31,cK30_31⟩
  by_cases h33 : h ≤ 41
  · exact ⟨_,_,by omega,h33,cK30_33⟩
  by_cases h42 : h ≤ 50
  · exact ⟨_,_,by omega,h42,cK30_42⟩
  exact ⟨_,_,by omega, by omega,cK30_51⟩

end ShortBound.Mill

end
end Conjectures.Erdos272
