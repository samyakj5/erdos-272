module

public import Conjectures.Erdos272.GroveMiddle

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Grove
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q V A U t : ℕ} {S T : Block} {G : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 50000000


theorem at38 : fairCheck 38 12 500 75 = true := by decide +kernel

theorem at39 : fairCheck 39 6 500 75 = true := by decide +kernel

theorem at40 : fairCheck 40 5 507 68 = true := by decide +kernel

theorem at41 : fairCheck 41 5 519 56 = true := by decide +kernel

theorem at42 : fairCheck 42 5 532 43 = true := by decide +kernel

theorem at43 : fairCheck 43 5 545 30 = true := by decide +kernel

theorem at44 : fairCheck 44 5 557 18 = true := by decide +kernel

theorem at45 : fairCheck 45 5 570 5 = true := by decide +kernel

variable {F : Family} {c u : ℤ} {Y B : Block}

theorem bridge500 (w : Witness F n c B) (r : Second F c u Y) (hn : 500 ≤ n) (hu : n ≤ 574)
    (hk : Y.card ≤ B.card) (hh : 10000*B.card ≤ 790*n) (hl : 38 ≤ B.card)
    (h₁ : B.card = 38 → 12 ≤ Y.card) (h₂ : B.card = 39 → 6 ≤ Y.card)
    (hm : 5 ≤ Y.card) : F.card ≤ szabo n := by
  by_cases e38 : B.card = 38
  · apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (12:ℕ)) (by omega) hk)
    rw [e38]
    exact fair_sound at38 (by omega) (by omega)
  by_cases e39 : B.card = 39
  · apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (6:ℕ)) (by omega) hk)
    rw [e39]
    exact fair_sound at39 (by omega) (by omega)
  by_cases e40 : B.card = 40
  · apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (5:ℕ)) (by omega) hk)
    rw [e40]
    exact fair_sound at40 (by omega) (by omega)
  by_cases e41 : B.card = 41
  · apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (5:ℕ)) (by omega) hk)
    rw [e41]
    exact fair_sound at41 (by omega) (by omega)
  by_cases e42 : B.card = 42
  · apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (5:ℕ)) (by omega) hk)
    rw [e42]
    exact fair_sound at42 (by omega) (by omega)
  by_cases e43 : B.card = 43
  · apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (5:ℕ)) (by omega) hk)
    rw [e43]
    exact fair_sound at43 (by omega) (by omega)
  by_cases e44 : B.card = 44
  · apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (5:ℕ)) (by omega) hk)
    rw [e44]
    exact fair_sound at44 (by omega) (by omega)
  by_cases e45 : B.card = 45
  · apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (5:ℕ)) (by omega) hk)
    rw [e45]
    exact fair_sound at45 (by omega) (by omega)
  omega

end Grove
end
end Conjectures.Erdos272

