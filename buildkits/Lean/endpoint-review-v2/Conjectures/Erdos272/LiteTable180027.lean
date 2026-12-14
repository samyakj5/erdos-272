module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1800 to 1849 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy180027 : Policy := ⟨1800, 1849, 26500, 192000, 15000, 95000, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem c180027_27 : Covers policy180027 27 27 := by
  refine ⟨[(92063,5,1),
    (66647,6,1),
    (55676,6,1),
    (49591,6,1),
    (45673,6,1),
    (42965,6,1),
    (41085,6,1),
    (39482,6,1),
    (38238,6,1),
    (37623,6,1),
    (37314,6,1),
    (36642,6,1),
    (36310,6,1),
    (35610,6,1),
    (35242,6,1),
    (34877,5,1),
    (34268,5,1),
    (32936,5,1),
    (30314,5,1),
    (25102,5,1),
    (13926,5,1),
    (0,3,1)],?_⟩
  decide +kernel

theorem table180027 : Table policy180027 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega, by omega,c180027_27⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
