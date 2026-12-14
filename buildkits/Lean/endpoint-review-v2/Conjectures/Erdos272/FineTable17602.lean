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

def policy17602 : Policy := ⟨1760, 1799, 26710, 197000, 15000, 84000, false⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 18000000

theorem c17602_2 : Covers policy17602 2 11 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem c17602_12 : Covers policy17602 12 12 := by
  refine ⟨[(587,1,2),
    (0,2,10)],?_⟩
  decide +kernel

theorem c17602_13 : Covers policy17602 13 13 := by
  refine ⟨[(15171,1,2),
    (3780,2,14),
    (0,2,12)],?_⟩
  decide +kernel

theorem c17602_14 : Covers policy17602 14 14 := by
  refine ⟨[(30922,1,2),
    (21590,2,10),
    (12358,2,14),
    (6472,2,14),
    (2660,2,14),
    (73,2,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem c17602_15 : Covers policy17602 15 15 := by
  refine ⟨[(47839,1,2),
    (34084,2,14),
    (27327,2,10),
    (22117,2,12),
    (18040,2,14),
    (15641,2,14),
    (13558,3,14),
    (11436,3,14),
    (9179,3,14),
    (6767,3,14),
    (4120,3,14),
    (1182,3,14),
    (0,3,14)],?_⟩
  decide +kernel

theorem c17602_16 : Covers policy17602 16 16 := by
  refine ⟨[(65923,1,2),
    (47308,2,10),
    (39813,2,14),
    (34793,2,18),
    (30824,2,21),
    (26730,3,21),
    (22383,3,24),
    (19243,3,24),
    (16697,3,16),
    (14277,3,16),
    (11926,3,16),
    (9669,3,16),
    (7550,3,16),
    (5431,3,16),
    (3310,3,16),
    (1060,3,16),
    (0,2,16)],?_⟩
  decide +kernel

theorem table17602 : Table policy17602 2 16 := by
  intro h hh hm
  by_cases h2 : h ≤ 11
  · exact ⟨_,_,by omega,h2,c17602_2⟩
  by_cases h12 : h ≤ 12
  · exact ⟨_,_,by omega,h12,c17602_12⟩
  by_cases h13 : h ≤ 13
  · exact ⟨_,_,by omega,h13,c17602_13⟩
  by_cases h14 : h ≤ 14
  · exact ⟨_,_,by omega,h14,c17602_14⟩
  by_cases h15 : h ≤ 15
  · exact ⟨_,_,by omega,h15,c17602_15⟩
  exact ⟨_,_,by omega,by omega,c17602_16⟩

end ShortBound.Lite
end
end Conjectures.Erdos272

