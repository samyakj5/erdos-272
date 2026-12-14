module

public import Conjectures.Erdos272.GirthMiddle

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Girth
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q V A U t : ℕ} {S T : Block} {G : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 50000000


theorem at37 : fairCheck 37 6 463 37 = true := by decide +kernel

theorem at38 : fairCheck 38 6 475 25 = true := by decide +kernel

theorem at39 : fairCheck 39 6 488 12 = true := by decide +kernel

variable {F : Family} {c u : ℤ} {Y B : Block}

theorem bridge450 (w : Witness F n c B) (r : Second F c u Y) (hn : 450 ≤ n) (hu : n ≤ 499)
    (hk : Y.card ≤ B.card) (hh : 10000*B.card ≤ 800*n) (hl : 37 ≤ B.card)
    (hm : 6 ≤ Y.card) : F.card ≤ szabo n := by
  apply bridge w hn hu (by omega) (by omega) _ (r.regular_cap w (by decide : 2 ≤ (6:ℕ)) hm hk)
  by_cases e37 : B.card = 37
  · rw [e37]
    exact fair_sound at37 (by omega) (by omega)
  by_cases e38 : B.card = 38
  · rw [e38]
    exact fair_sound at38 (by omega) (by omega)
  by_cases e39 : B.card = 39
  · rw [e39]
    exact fair_sound at39 (by omega) (by omega)
  omega

end Girth
end
end Conjectures.Erdos272
