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

def policyLone : Policy := ⟨1800, 1999, 26500, 192000, 15000, 84400, true⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem cLone_2 : Covers policyLone 2 22 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cLone_23 : Covers policyLone 23 29 := by
  refine ⟨[(43487,1,2),
    (18727,2,9),
    (606,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cLone_30 : Covers policyLone 30 35 := by
  refine ⟨[(76554,2,3),
    (41036,3,5),
    (21005,4,9),
    (7323,4,14),
    (0,4,14)],?_⟩
  decide +kernel

theorem cLone_36 : Covers policyLone 36 41 := by
  refine ⟨[(84710,3,3),
    (51381,5,4),
    (34164,5,7),
    (21325,6,10),
    (11846,6,14),
    (4,4,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cLone_42 : Covers policyLone 42 50 := by
  refine ⟨[(106622,4,3),
    (78302,7,3),
    (65345,7,4),
    (53950,6,10),
    (45884,6,7),
    (37110,6,8),
    (27445,5,10),
    (16555,5,10),
    (3177,4,12),
    (0,1,2)],?_⟩
  decide +kernel

theorem cLone_51 : Covers policyLone 51 79 := by
  refine ⟨[(132050,5,3),
    (94419,6,5),
    (73356,5,4),
    (54320,6,5),
    (37082,6,7),
    (23329,5,9),
    (10241,5,10),
    (0,4,8)],?_⟩
  decide +kernel

theorem tableLone : Table policyLone 2 79 := by
  intro h hh hm
  by_cases h2 : h ≤ 22
  · exact ⟨_,_,by omega,h2,cLone_2⟩
  by_cases h23 : h ≤ 29
  · exact ⟨_,_,by omega,h23,cLone_23⟩
  by_cases h30 : h ≤ 35
  · exact ⟨_,_,by omega,h30,cLone_30⟩
  by_cases h36 : h ≤ 41
  · exact ⟨_,_,by omega,h36,cLone_36⟩
  by_cases h42 : h ≤ 50
  · exact ⟨_,_,by omega,h42,cLone_42⟩
  exact ⟨_,_,by omega, by omega,cLone_51⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
