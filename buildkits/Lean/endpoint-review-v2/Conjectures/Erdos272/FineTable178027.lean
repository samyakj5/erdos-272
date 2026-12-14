module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1780 to 1799 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy178027 : Policy := ⟨1780, 1799, 26710, 197000, 15000, 95387, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c178027_27 : Covers policy178027 27 27 := by
  refine ⟨[(91168,5,1),
    (65625,6,1),
    (54741,6,1),
    (48727,6,1),
    (45038,6,1),
    (42274,6,1),
    (40027,6,1),
    (38529,6,1),
    (37811,6,1),
    (36931,6,1),
    (35659,5,1),
    (33585,5,1),
    (29168,5,1),
    (20572,5,1),
    (2047,5,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem table178027 : Table policy178027 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,c178027_27⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

