module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1770 to 1779 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy177027 : Policy := ⟨1770, 1779, 26710, 197000, 15000, 95439, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c177027_27 : Covers policy177027 27 27 := by
  refine ⟨[(91279,5,1),
    (65723,6,1),
    (54673,6,1),
    (48717,6,1),
    (45293,6,1),
    (42626,6,1),
    (40447,6,1),
    (38981,6,1),
    (38298,6,1),
    (37430,6,1),
    (35797,5,1),
    (33134,5,1),
    (27752,5,1),
    (17114,5,1),
    (103,3,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem table177027 : Table policy177027 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,c177027_27⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

