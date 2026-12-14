module

public import Conjectures.Erdos272.MillCheck

/-! Kernel certificate for the upper covering estimate on 2000 to 2199 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mill
open Mid (Policy)

def policyK2 : Policy := ⟨2000, 2199, 36000, 173000, 13900, 84200, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem cK2_2 : Covers policyK2 2 12 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cK2_13 : Covers policyK2 13 14 := by
  refine ⟨[(17846,1,2),
    (6710,2,14),
    (0,2,14)],?_⟩
  decide +kernel

theorem cK2_15 : Covers policyK2 15 15 := by
  refine ⟨[(32868,1,2),
    (19099,2,10),
    (8457,2,14),
    (2446,2,14),
    (0,3,12)],?_⟩
  decide +kernel

theorem cK2_16 : Covers policyK2 16 16 := by
  refine ⟨[(48926,1,2),
    (30765,2,14),
    (21237,2,12),
    (15366,2,14),
    (8861,3,14),
    (2797,3,14),
    (0,3,14)],?_⟩
  decide +kernel

theorem cK2_17 : Covers policyK2 17 17 := by
  refine ⟨[(66020,1,2),
    (43465,2,10),
    (35287,2,14),
    (30917,2,10),
    (26054,3,10),
    (20875,3,12),
    (15618,3,14),
    (11442,3,14),
    (7974,3,14),
    (4849,3,14),
    (1967,3,14),
    (0,3,14)],?_⟩
  decide +kernel

theorem tableK2 : Table policyK2 2 17 := by
  intro h hh hm
  by_cases h2 : h ≤ 12
  · exact ⟨_,_,by omega,h2,cK2_2⟩
  by_cases h13 : h ≤ 14
  · exact ⟨_,_,by omega,h13,cK2_13⟩
  by_cases h15 : h ≤ 15
  · exact ⟨_,_,by omega,h15,cK2_15⟩
  by_cases h16 : h ≤ 16
  · exact ⟨_,_,by omega,h16,cK2_16⟩
  exact ⟨_,_,by omega, by omega,cK2_17⟩

end ShortBound.Mill

end
end Conjectures.Erdos272
