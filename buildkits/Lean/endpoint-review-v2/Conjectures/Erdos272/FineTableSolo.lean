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

def policySolo : Policy := ⟨1760, 1799, 26710, 197000, 15000, 84000, true⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem cSolo_2 : Covers policySolo 2 22 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSolo_23 : Covers policySolo 23 25 := by
  refine ⟨[(14209,1,2),
    (0,2,7)],?_⟩
  decide +kernel

theorem cSolo_26 : Covers policySolo 26 29 := by
  refine ⟨[(46817,1,2),
    (18831,2,8),
    (0,3,12)],?_⟩
  decide +kernel

theorem cSolo_30 : Covers policySolo 30 35 := by
  refine ⟨[(79395,2,3),
    (43736,3,7),
    (25197,4,8),
    (11343,4,14),
    (551,5,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo_36 : Covers policySolo 36 41 := by
  refine ⟨[(87580,3,3),
    (54294,5,4),
    (39277,5,6),
    (26872,6,9),
    (18051,6,12),
    (9613,4,14),
    (0,4,9)],?_⟩
  decide +kernel

theorem cSolo_42 : Covers policySolo 42 50 := by
  refine ⟨[(110041,4,3),
    (81418,7,3),
    (68885,7,4),
    (56190,6,10),
    (47260,5,7),
    (37856,5,8),
    (26543,5,10),
    (14243,5,10),
    (403,4,10),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo_51 : Covers policySolo 51 71 := by
  refine ⟨[(126758,5,3),
    (95001,6,3),
    (70549,5,4),
    (50288,6,5),
    (34010,5,7),
    (18977,5,9),
    (6353,4,10),
    (0,3,5)],?_⟩
  decide +kernel

theorem tableSolo : Table policySolo 2 71 := by
  intro h hh hm
  by_cases h2 : h ≤ 22
  · exact ⟨_,_,by omega,h2,cSolo_2⟩
  by_cases h23 : h ≤ 25
  · exact ⟨_,_,by omega,h23,cSolo_23⟩
  by_cases h26 : h ≤ 29
  · exact ⟨_,_,by omega,h26,cSolo_26⟩
  by_cases h30 : h ≤ 35
  · exact ⟨_,_,by omega,h30,cSolo_30⟩
  by_cases h36 : h ≤ 41
  · exact ⟨_,_,by omega,h36,cSolo_36⟩
  by_cases h42 : h ≤ 50
  · exact ⟨_,_,by omega,h42,cSolo_42⟩
  exact ⟨_,_,by omega,by omega,cSolo_51⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

