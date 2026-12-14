module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1760 to 1799 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy176030 : Policy := ⟨1760, 1799, 26710, 197000, 15000, 96111, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c176030_30 : Covers policy176030 30 30 := by
  refine ⟨[(130048,5,3),
    (101182,6,9),
    (89124,6,9),
    (80650,6,16),
    (74076,7,24),
    (69581,7,35),
    (67250,7,39),
    (66010,5,44),
    (64260,6,39),
    (61891,5,44),
    (58819,5,44),
    (55971,5,24),
    (51805,5,27),
    (45780,5,27),
    (39791,5,14),
    (31927,5,9),
    (18485,4,12),
    (0,4,8)],?_⟩
  decide +kernel

theorem c176030_31 : Covers policy176030 31 36 := by
  refine ⟨[(164311,6,3),
    (140358,7,9),
    (133224,7,14),
    (128472,8,24),
    (125470,8,44),
    (124683,6,44),
    (121224,6,39),
    (118262,6,27),
    (114266,6,31),
    (110428,6,27),
    (106502,6,27),
    (102246,6,31),
    (97841,6,31),
    (93385,6,31),
    (89215,6,27),
    (84784,6,27),
    (80321,6,27),
    (75352,6,27),
    (69782,6,27),
    (64947,5,21),
    (59626,5,16),
    (51769,5,18),
    (41940,5,14),
    (31370,5,8),
    (13096,4,12),
    (0,3,5)],?_⟩
  decide +kernel

theorem c176030_37 : Covers policy176030 37 45 := by
  refine ⟨[(138998,6,3),
    (106200,5,5),
    (77947,5,5),
    (52635,5,4),
    (23508,5,5),
    (0,4,4)],?_⟩
  decide +kernel

theorem c176030_46 : Covers policy176030 46 71 := by
  refine ⟨[(95002,5,3),
    (32163,5,4),
    (0,3,3)],?_⟩
  decide +kernel

theorem table176030 : Table policy176030 30 71 := by
  intro h hh hm
  by_cases h30 : h ≤ 30
  · exact ⟨_,_,by omega,h30,c176030_30⟩
  by_cases h31 : h ≤ 36
  · exact ⟨_,_,by omega,h31,c176030_31⟩
  by_cases h37 : h ≤ 45
  · exact ⟨_,_,by omega,h37,c176030_37⟩
  exact ⟨_,_,by omega,by omega,c176030_46⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

