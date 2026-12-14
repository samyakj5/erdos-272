module

public import Conjectures.Erdos272.ReduceFineCheck

/-! Kernel certificate for the upper covering estimate on 2400 to 2999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Finer
open Mid (Policy)

def policyBroad : Policy := ⟨2400, 2999, 35000, 157000, 13000, 90700, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 14000000

theorem cBroad_24 : Covers policyBroad 24 25 := by
  refine ⟨[(107814,2,5),
    (70095,3,7),
    (53421,4,8),
    (41846,4,14),
    (33759,5,14),
    (27816,5,16),
    (24159,5,14),
    (19990,5,12),
    (14596,5,14),
    (10500,5,14),
    (6680,6,14),
    (391,4,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBroad_26 : Covers policyBroad 26 27 := by
  refine ⟨[(98774,3,5),
    (69054,4,7),
    (50473,5,14),
    (42277,5,14),
    (37543,5,14),
    (32747,6,16),
    (28655,6,18),
    (23786,6,21),
    (20918,6,21),
    (17979,6,14),
    (15675,6,14),
    (13792,6,14),
    (11219,5,14),
    (5761,5,14),
    (86,3,8),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBroad_28 : Covers policyBroad 28 29 := by
  refine ⟨[(112339,4,3),
    (76192,5,6),
    (59401,5,12),
    (51511,6,12),
    (43988,6,18),
    (38833,6,21),
    (34027,6,27),
    (29979,6,31),
    (26586,6,35),
    (23565,6,39),
    (21177,6,27),
    (18758,5,16),
    (15845,5,14),
    (10544,5,14),
    (448,4,12),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBroad_30 : Covers policyBroad 30 31 := by
  refine ⟨[(118715,4,3),
    (85718,5,5),
    (64606,6,12),
    (56606,6,14),
    (49991,6,21),
    (44889,7,24),
    (41009,7,27),
    (37424,7,35),
    (34545,7,39),
    (31821,6,44),
    (29482,6,21),
    (26131,6,24),
    (23238,6,12),
    (17310,6,14),
    (6413,5,14),
    (0,3,5)],?_⟩
  decide +kernel

theorem cBroad_32 : Covers policyBroad 32 33 := by
  refine ⟨[(116112,5,3),
    (86677,6,5),
    (70081,6,12),
    (61845,7,14),
    (54772,7,24),
    (49449,7,35),
    (46293,6,35),
    (42492,6,35),
    (38931,6,24),
    (34757,6,18),
    (30002,6,18),
    (25085,5,12),
    (14471,5,14),
    (146,4,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBroad_34 : Covers policyBroad 34 38 := by
  refine ⟨[(133816,6,3),
    (113453,7,5),
    (98744,7,9),
    (88861,8,16),
    (83594,7,21),
    (78519,7,27),
    (74553,7,24),
    (70835,7,27),
    (67122,7,27),
    (63441,7,31),
    (59828,7,31),
    (56517,7,27),
    (52377,7,35),
    (48326,6,27),
    (43298,6,21),
    (38105,6,14),
    (31135,6,9),
    (18686,5,12),
    (1688,4,10),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBroad_39 : Covers policyBroad 39 47 := by
  refine ⟨[(156557,6,3),
    (133124,7,5),
    (119017,7,5),
    (103877,7,5),
    (84287,7,9),
    (71498,7,4),
    (56146,6,5),
    (38051,6,6),
    (15560,5,8),
    (0,4,4)],?_⟩
  decide +kernel

theorem cBroad_48 : Covers policyBroad 48 119 := by
  refine ⟨[(108181,6,3),
    (58784,7,3),
    (17861,5,5),
    (0,3,3)],?_⟩
  decide +kernel

theorem tableBroad : Table policyBroad 24 119 := by
  intro h hh hm
  by_cases h24 : h ≤ 25
  · exact ⟨_,_,by omega,h24,cBroad_24⟩
  by_cases h26 : h ≤ 27
  · exact ⟨_,_,by omega,h26,cBroad_26⟩
  by_cases h28 : h ≤ 29
  · exact ⟨_,_,by omega,h28,cBroad_28⟩
  by_cases h30 : h ≤ 31
  · exact ⟨_,_,by omega,h30,cBroad_30⟩
  by_cases h32 : h ≤ 33
  · exact ⟨_,_,by omega,h32,cBroad_32⟩
  by_cases h34 : h ≤ 38
  · exact ⟨_,_,by omega,h34,cBroad_34⟩
  by_cases h39 : h ≤ 47
  · exact ⟨_,_,by omega,h39,cBroad_39⟩
  exact ⟨_,_,by omega, by omega,cBroad_48⟩

end ShortBound.Finer

end
end Conjectures.Erdos272
