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

def policy176024 : Policy := ⟨1760, 1799, 26710, 197000, 15000, 94412, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c176024_24 : Covers policy176024 24 24 := by
  refine ⟨[(88282,4,1),
    (61009,5,1),
    (48848,5,1),
    (41621,5,1),
    (36786,5,1),
    (32971,5,1),
    (29768,5,1),
    (26541,6,1),
    (22882,6,1),
    (18729,6,1),
    (14131,6,1),
    (1756,4,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem c176024_25 : Covers policy176024 25 25 := by
  refine ⟨[(92165,4,1),
    (64531,5,1),
    (52957,5,1),
    (47070,5,1),
    (42767,6,1),
    (39583,6,1),
    (36935,6,1),
    (34225,6,1),
    (32173,6,1),
    (29877,6,1),
    (27894,6,1),
    (26055,6,1),
    (24243,6,1),
    (22148,6,1),
    (18705,5,1),
    (9659,4,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem table176024 : Table policy176024 24 25 := by
  intro h hh hm
  by_cases h24 : h ≤ 24
  · exact ⟨_,_,by omega,h24,c176024_24⟩
  exact ⟨_,_,by omega,by omega,c176024_25⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

