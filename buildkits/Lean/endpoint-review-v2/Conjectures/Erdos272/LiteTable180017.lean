module

public import Conjectures.Erdos272.LiteCheck

/-! Kernel certificate for the upper covering estimate on 1800 to 1999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Lite
open Mid (Policy)

def policy180017 : Policy := ⟨1800, 1999, 26500, 192000, 15000, 91400, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem c180017_17 : Covers policy180017 17 17 := by
  refine ⟨[(73981,1,2),
    (47978,2,9),
    (37768,2,12),
    (30030,3,9),
    (23479,3,10),
    (15376,3,14),
    (8846,3,14),
    (3401,3,14),
    (0,3,14)],?_⟩
  decide +kernel

theorem c180017_18 : Covers policy180017 18 18 := by
  refine ⟨[(93941,1,2),
    (61525,2,7),
    (48714,2,12),
    (38226,3,14),
    (32462,3,9),
    (27743,3,10),
    (23130,3,12),
    (18325,3,14),
    (14637,3,14),
    (10556,4,14),
    (6544,4,14),
    (2310,4,14),
    (202,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem c180017_19 : Covers policy180017 19 19 := by
  refine ⟨[(91703,2,5),
    (67381,2,8),
    (51696,3,10),
    (44560,3,12),
    (37074,3,16),
    (31749,3,18),
    (27949,4,18),
    (23304,4,21),
    (20161,4,21),
    (16674,4,14),
    (13506,4,14),
    (10623,4,14),
    (7995,4,14),
    (5462,4,14),
    (3008,4,14),
    (1069,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem c180017_20 : Covers policy180017 20 20 := by
  refine ⟨[(98819,2,5),
    (66579,3,10),
    (55484,3,10),
    (48741,3,16),
    (43316,4,18),
    (38044,4,21),
    (32890,4,24),
    (29184,4,24),
    (25579,4,21),
    (21270,4,24),
    (18388,4,24),
    (15345,4,16),
    (12564,4,16),
    (10037,4,16),
    (7764,4,16),
    (4821,5,16),
    (1426,5,16),
    (0,1,2)],?_⟩
  decide +kernel

theorem table180017 : Table policy180017 17 20 := by
  intro h hh hm
  by_cases h17 : h ≤ 17
  · exact ⟨_,_,by omega,h17,c180017_17⟩
  by_cases h18 : h ≤ 18
  · exact ⟨_,_,by omega,h18,c180017_18⟩
  by_cases h19 : h ≤ 19
  · exact ⟨_,_,by omega,h19,c180017_19⟩
  exact ⟨_,_,by omega, by omega,c180017_20⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
