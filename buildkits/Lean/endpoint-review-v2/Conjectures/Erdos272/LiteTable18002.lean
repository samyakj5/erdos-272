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

def policy18002 : Policy := ⟨1800, 1999, 26500, 192000, 15000, 84100, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem c18002_2 : Covers policy18002 2 12 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem c18002_13 : Covers policy18002 13 13 := by
  refine ⟨[(12848,1,2),
    (917,2,14),
    (0,2,10)],?_⟩
  decide +kernel

theorem c18002_14 : Covers policy18002 14 14 := by
  refine ⟨[(28245,1,2),
    (16048,2,12),
    (7369,2,14),
    (1743,2,14),
    (0,2,14)],?_⟩
  decide +kernel

theorem c18002_15 : Covers policy18002 15 15 := by
  refine ⟨[(44783,1,2),
    (31264,2,14),
    (24442,2,10),
    (17884,2,14),
    (13858,2,14),
    (10430,3,14),
    (6852,3,14),
    (3018,3,14),
    (0,3,14)],?_⟩
  decide +kernel

theorem c18002_16 : Covers policy18002 16 16 := by
  refine ⟨[(62462,1,2),
    (44530,2,10),
    (36936,2,14),
    (32373,2,10),
    (27869,2,21),
    (23548,3,21),
    (20621,3,14),
    (18172,3,14),
    (15893,3,14),
    (13945,3,14),
    (12276,3,14),
    (10767,3,14),
    (9187,3,14),
    (7635,3,14),
    (6186,3,14),
    (4689,3,14),
    (3200,3,14),
    (1748,3,14),
    (192,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem table18002 : Table policy18002 2 16 := by
  intro h hh hm
  by_cases h2 : h ≤ 12
  · exact ⟨_,_,by omega,h2,c18002_2⟩
  by_cases h13 : h ≤ 13
  · exact ⟨_,_,by omega,h13,c18002_13⟩
  by_cases h14 : h ≤ 14
  · exact ⟨_,_,by omega,h14,c18002_14⟩
  by_cases h15 : h ≤ 15
  · exact ⟨_,_,by omega,h15,c18002_15⟩
  exact ⟨_,_,by omega, by omega,c18002_16⟩

end ShortBound.Lite

end
end Conjectures.Erdos272
