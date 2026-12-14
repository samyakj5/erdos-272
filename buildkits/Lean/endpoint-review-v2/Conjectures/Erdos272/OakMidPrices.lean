module

public import Conjectures.Erdos272.OakMiddle

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Oak
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q V A U t : ℕ} {S T : Block} {G : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 50000000


theorem at37 : fairCheck 37 25 575 4 = true := by decide +kernel

theorem at38 : fairCheck 38 15 575 19 = true := by decide +kernel

theorem at39 : fairCheck 39 10 575 35 = true := by decide +kernel

theorem at40 : fairCheck 40 6 575 50 = true := by decide +kernel

theorem at41 : fairCheck 41 3 575 57 = true := by decide +kernel

theorem at42 : fairCheck 42 3 575 57 = true := by decide +kernel

theorem at43 : fairCheck 43 3 575 57 = true := by decide +kernel

theorem at44 : fairCheck 44 3 575 57 = true := by decide +kernel

theorem at45 : fairCheck 45 3 575 57 = true := by decide +kernel

theorem at46 : fairCheck 46 3 583 49 = true := by decide +kernel

theorem at47 : fairCheck 47 3 595 37 = true := by decide +kernel

theorem at48 : fairCheck 48 3 608 24 = true := by decide +kernel

theorem at49 : fairCheck 49 3 621 11 = true := by decide +kernel

variable {F : Family} {c u : ℤ} {Y B : Block}

theorem middle575 (w : Witness F n c B) (r : Second F c u Y) (hn : 575 ≤ n) (hu : n ≤ 631)
    (htwo : 2 ≤ Y.card) (hk : Y.card ≤ B.card)
    (hl : 640*n < 10000*B.card) (hh : 10000*B.card ≤ 790*n)
    (thorn : 5 ≤ Y.card → B.card ≤ 40 →
      (B.card = 37 → Y.card ≤ 24) → (B.card = 38 → Y.card ≤ 14) →
      (B.card = 39 → Y.card ≤ 9) → (B.card = 40 → Y.card ≤ 5) → F.card ≤ szabo n) :
    F.card ≤ szabo n := by
  by_cases hs : B.card ≤ 40 ∧ Y.card ≤ 4
  · exact little w r hn hu (by omega) htwo hs.1
      (Nat.pow_le_pow_left (show Y.card-1 ≤ 3 by omega) 2)
      (few_sound few40 hn (by omega))
  by_cases e37 : B.card = 37
  · by_cases hy : Y.card < 25
    · exact thorn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (25:ℕ)) (le_of_not_gt hy) hk)
    rw [e37]
    exact fair_sound at37 (by omega) (by omega)
  by_cases e38 : B.card = 38
  · by_cases hy : Y.card < 15
    · exact thorn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (15:ℕ)) (le_of_not_gt hy) hk)
    rw [e38]
    exact fair_sound at38 (by omega) (by omega)
  by_cases e39 : B.card = 39
  · by_cases hy : Y.card < 10
    · exact thorn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (10:ℕ)) (le_of_not_gt hy) hk)
    rw [e39]
    exact fair_sound at39 (by omega) (by omega)
  by_cases e40 : B.card = 40
  · by_cases hy : Y.card < 6
    · exact thorn (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    apply bridge w hn hu (by omega) _ (r.regular_cap w (by decide : 2 ≤ (6:ℕ)) (le_of_not_gt hy) hk)
    rw [e40]
    exact fair_sound at40 (by omega) (by omega)
  by_cases e41 : B.card = 41
  · apply bridge w hn hu (by omega) _ (w.bare_mill_cap)
    rw [e41]
    exact fair_sound at41 (by omega) (by omega)
  by_cases e42 : B.card = 42
  · apply bridge w hn hu (by omega) _ (w.bare_mill_cap)
    rw [e42]
    exact fair_sound at42 (by omega) (by omega)
  by_cases e43 : B.card = 43
  · apply bridge w hn hu (by omega) _ (w.bare_mill_cap)
    rw [e43]
    exact fair_sound at43 (by omega) (by omega)
  by_cases e44 : B.card = 44
  · apply bridge w hn hu (by omega) _ (w.bare_mill_cap)
    rw [e44]
    exact fair_sound at44 (by omega) (by omega)
  by_cases e45 : B.card = 45
  · apply bridge w hn hu (by omega) _ (w.bare_mill_cap)
    rw [e45]
    exact fair_sound at45 (by omega) (by omega)
  by_cases e46 : B.card = 46
  · apply bridge w hn hu (by omega) _ (w.bare_mill_cap)
    rw [e46]
    exact fair_sound at46 (by omega) (by omega)
  by_cases e47 : B.card = 47
  · apply bridge w hn hu (by omega) _ (w.bare_mill_cap)
    rw [e47]
    exact fair_sound at47 (by omega) (by omega)
  by_cases e48 : B.card = 48
  · apply bridge w hn hu (by omega) _ (w.bare_mill_cap)
    rw [e48]
    exact fair_sound at48 (by omega) (by omega)
  by_cases e49 : B.card = 49
  · apply bridge w hn hu (by omega) _ (w.bare_mill_cap)
    rw [e49]
    exact fair_sound at49 (by omega) (by omega)
  omega
end Oak
end
end Conjectures.Erdos272
