module

public import LeanNext.PairDiscard
public import LeanNext.TripleEnd

/-!
The direct A(n) comparison in pairs.tex 651–656. We first prove the
criterion using the actual discard saving and, optionally, the span
of specified leaves. A uniform range of avoidance minima is then
discharged by integer arithmetic, without reserving any pairs.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarNumerics
open Finset WorstPoint
open scoped Classical

variable {n m σ : ℕ} {F : Family} {c : ℤ} {W L : Block}

def Cut (n m : ℕ) : Prop :=
  TripleEnd.apCost n ≤ (n - 1) / 4 + (n - 1 - m).choose 2 + PairDiscard.saving n m

/-- The only information needed about the short rooted rows is the
discarded-row estimate. The regular rows are counted by A(n). -/
theorem direct_saved (w : Witness F n c W) (high : 3 ≤ W.card)
    (discard : (tiny (through F c)).card + (crooked (avoids F c)).card + σ ≤ n)
    (test : TripleEnd.apCost n ≤ (n - 1) / 4 + (n - 1 - W.card).choose 2 + σ) :
    F.card ≤ szabo n := by
  have hsub : tiny F ⊆ tiny (through F c) := by
    intro S hs
    obtain ⟨hs, hsmall⟩ := mem_tiny.mp hs
    refine mem_tiny.mpr ⟨mem_through.mpr ⟨hs, ?_⟩, hsmall⟩
    by_contra h
    have := w.lower S (mem_avoids.mpr ⟨hs, h⟩)
    omega
  have hfamily := PairAggregate.family_count
    (show (tiny F).card + (crooked (avoids F c)).card + σ ≤ n by
      have := card_le_card hsub
      omega)
  have hroot : (ReserveGrid.source F c).card + (n - 1 - W.card).choose 2 ≤
      (n - 1).choose 2 := PairRay.rooted w.good w.inside w.point w.misses
  have hreg := TripleEnd.regular_price w
  have hbase := base_decomp w.point
  rw [links_card w.point, card_board] at hbase
  unfold szabo
  omega

theorem direct (w : Witness F n c W) (high : 3 ≤ W.card)
    (many : 2 ≤ (tiny (through F c)).card) (test : Cut n W.card) :
    F.card ≤ szabo n := by
  by_contra! big
  have hd := PairDiscard.discard w.good w.inside w.point big w.misses w.lower many
  exact big.not_ge (direct_saved w high hd test)

theorem direct_span (w : Witness F n c W) (high : 3 ≤ W.card)
    (many : 2 ≤ (tiny (through F c)).card)
    (hl : (tiny (through F c)).card ≤ L.card) (hsub : L ⊆ available F c n)
    (test : TripleEnd.apCost n ≤ (n - 1) / 4 + (n - 1 - W.card).choose 2 +
      PairDiscard.spanSaving n W.card (tiny (through F c)).card (hi L - lo L).natAbs) :
    F.card ≤ szabo n := by
  by_contra! big
  have hd := PairDiscard.discard_span w.good w.inside w.point big w.misses w.lower many hl hsub
  exact big.not_ge (direct_saved w high hd test)

/-- A uniform lower bound on the largest m passing the direct test.
The comparison below uses only a one-unit saving. -/
def threshold (n : ℕ) : ℕ :=
  if n < 250 then max (n / 12 - 2) (n / 11 - 3) else n / 12 - 2

def checks (start : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
      let n := start + j
      let w := n - 1 - threshold n
      decide (2 * TripleEnd.apCost n + w ≤ w * w + 2 * ((n - 1) / 4 + 1)) &&
        checks start j

theorem checks_sound {start j : ℕ} (h : checks start j = true)
    (hl : start ≤ n) (hu : n < start + j) :
    TripleEnd.apCost n ≤ (n - 1) / 4 + (n - 1 - threshold n).choose 2 + 1 := by
  let w := n - 1 - threshold n
  have ht : 2 * TripleEnd.apCost n + w ≤ w * w + 2 * ((n - 1) / 4 + 1) := by
    induction j with
    | zero => omega
    | succ j ih =>
      simp only [checks, Bool.and_eq_true] at h
      rcases eq_or_lt_of_le (by omega : n ≤ start + j) with he | he
      · subst n
        exact of_decide_eq_true h.1
      exact ih h.2 he
  have hh := pairs_card (board w)
  rw [card_pairs, card_board] at hh
  change TripleEnd.apCost n ≤ (n - 1) / 4 + w.choose 2 + 1
  omega

section
set_option maxRecDepth 4000
set_option maxHeartbeats 1500000

theorem check60 : checks 60 40 = true := by decide +kernel
theorem check100 : checks 100 50 = true := by decide +kernel
theorem check150 : checks 150 50 = true := by decide +kernel
theorem check200 : checks 200 50 = true := by decide +kernel
theorem check250 : checks 250 50 = true := by decide +kernel

end

theorem threshold_test (hl : 60 ≤ n) (hu : n ≤ 299) :
    TripleEnd.apCost n ≤ (n - 1) / 4 + (n - 1 - threshold n).choose 2 + 1 := by
  by_cases h1 : n < 100
  · exact checks_sound check60 hl h1
  by_cases h2 : n < 150
  · exact checks_sound check100 (by omega) h2
  by_cases h3 : n < 200
  · exact checks_sound check150 (by omega) h3
  by_cases h4 : n < 250
  · exact checks_sound check200 (by omega) h4
  exact checks_sound check250 (by omega) (by omega)

theorem cut_small (hu : n ≤ 299) (hh : 3 ≤ m) (hm : m ≤ threshold n) :
    Cut n m := by
  have hl : 60 ≤ n := by unfold threshold at hm; split at hm <;> omega
  have ht := threshold_test hl hu
  have hchoose := Nat.choose_le_choose 2 (show n - 1 - threshold n ≤ n - 1 - m by omega)
  have hsave : 1 ≤ PairDiscard.saving n m := by
    unfold PairDiscard.saving
    split
    · exact le_max_left ..
    exact le_rfl
  unfold Cut
  omega

/-- Unconditional in the stated numerical range. -/
theorem small_star (w : Witness F n c W) (high : 3 ≤ W.card)
    (many : 2 ≤ (tiny (through F c)).card) (hu : n ≤ 299)
    (hm : W.card ≤ threshold n) : F.card ≤ szabo n :=
  direct w high many (cut_small hu high hm)

end Conjectures.Erdos272.Middle.StarNumerics
