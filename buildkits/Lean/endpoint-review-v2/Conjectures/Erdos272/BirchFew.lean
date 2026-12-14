module

public import Conjectures.Erdos272.BirchWin

/-! Numerical certificates covering all witness sizes above the step-one cutoff. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators
open scoped Classical
open ShortBound Holes CloseRows

namespace Birch
open WorstPoint
open Dominant ReserveGrid
variable {n h b s i N R Q V A U t : ℕ} {S T : Block} {G : Family} {a : ℤ}

set_option maxRecDepth 42000
set_option maxHeartbeats 26000000



abbrev few (n h u : ℕ) : Prop :=
  1678*n^2 + 4000*((n-1).choose 2 + h + u*n) ≤ 4000*(szabo n + (n-1-h).choose 2)

def fewCheck (h u N : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => decide (few (N+j) h u) && fewCheck h u N j

theorem few_sound {u j : ℕ} (hc : fewCheck h u N j = true) (hn : N ≤ n) (hu : n < N+j) :
    few n h u := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [fewCheck,Bool.and_eq_true] at hc
    by_cases he : n = N+j
    · subst n; exact of_decide_eq_true hc.1
    exact ih hc.2 (by omega)

theorem few8 : fewCheck 8 9 300 69 = true := by decide +kernel

set_option maxHeartbeats 140000000 in
theorem credit : acornReg 3 300 1678 69 = true := by decide +kernel

variable {F : Family} {c u : ℤ} {Y B : Block} {v : ℕ}

theorem little (w : Witness F n c B) (r : Second F c u Y) (hn : 300 ≤ n) (hu : n ≤ 368)
    (hlt : Y.card < B.card) (htwo : 2 ≤ Y.card) (hh : B.card ≤ h)
    (hy : (Y.card-1)^2 ≤ v) (hv : few n h v) : F.card ≤ szabo n := by
  have h1 := w.bare_mill_cap
  have h2' := acornReg_sound credit hn (show n < 300+69 by omega)
  have h2 := (r.small_away w hlt).trans (Nat.mul_le_mul_right n hy)
  have h3 := w.tiny_large (by omega)
  have h4 := PairRay.rooted w.good w.inside w.point w.misses
  have h5 := Nat.choose_le_choose 2 (show n-1-h ≤ n-1-B.card by omega)
  have h6 := w.divide
  unfold few at hv
  omega

end Birch
end
end Conjectures.Erdos272


