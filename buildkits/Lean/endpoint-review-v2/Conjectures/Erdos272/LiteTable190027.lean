module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1900 to 1999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy190027 : Policy := ⟨1900, 1999, 26500, 192000, 15000, 94500, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem c190027_27 : Covers policy190027 27 27 := by
  refine ⟨[(89002,5,1),
    (63169,5,1),
    (51411,6,1),
    (44409,6,1),
    (39606,6,1),
    (35967,6,1),
    (32932,6,1),
    (30313,6,1),
    (27823,6,1),
    (24282,5,1),
    (16222,5,1),
    (0,4,1)],?_⟩
  decide +kernel

theorem c190027_28 : Covers policy190027 28 28 := by
  refine ⟨[(91514,5,1),
    (65245,6,1),
    (54190,6,1),
    (48153,6,1),
    (44041,6,1),
    (41387,6,1),
    (39664,7,1),
    (37923,7,1),
    (36607,7,1),
    (35449,7,1),
    (33619,5,1),
    (30258,5,1),
    (23286,5,1),
    (8963,5,1),
    (0,2,1)],?_⟩
  decide +kernel

theorem c190027_29 : Covers policy190027 29 29 := by
  refine ⟨[(94847,5,1),
    (68632,6,1),
    (58305,6,1),
    (52819,7,1),
    (49248,7,1),
    (46561,7,1),
    (44533,7,1),
    (43032,6,1),
    (41444,6,1),
    (38398,5,1),
    (32935,5,1),
    (23085,5,1),
    (3591,5,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem table190027 : Table policy190027 27 29 := by
  intro h hh hm
  by_cases h27 : h ≤ 27
  · exact ⟨_,_,by omega,h27,c190027_27⟩
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,c190027_28⟩
  exact ⟨_,_,by omega, by omega,c190027_29⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
