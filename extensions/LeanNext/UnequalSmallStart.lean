module

public import LeanNext.UnequalCentre

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-two
and the first case of Lemma lem:pairs-graph. If the latest start of
an ordinary avoiding interval is near the centre relative to the
unused length on its left, completing a square bounds the number
of intervals. The two boundary lists share their common corner. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalSmallStart
open Finset WorstPoint CoverGraph GatePay UnequalHigh UnequalOpenings
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B H K Y : Block} {n h p b j : ℕ} {c u : ℤ}

def gap (n : ℕ) := min 38 ((n+4)/5-16)

/-- Retain the exact factor n−1 in the cost of the occupied steps.
It matters at the lower end of the height range. -/
theorem charge (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) :
    11*F.card + (n-1-B.card).choose 2 + 10*(openings F n c).card ≤
      11*((n-1).choose 2 + 1 + (avoidRows F c).card + (avoids (regular F) c).card) +
        8*(n-1) := by
  have hr := PairRay.rooted w.good w.inside w.point w.misses
  have hs := root_split F c
  have hd := partition w r hk
  by_cases op : (openings F n c).Nonempty
  · have rooted := (OpeningCharge.roots w op).1
    omega
  have reach (S : Block) (hs : S ∈ through F c) : c < hi S := by
    obtain ⟨x,hx,hx'⟩ := w.good.hits (ordinary_sub _ _ f.last) (through_sub _ _ hs)
      (ordinary_line f.last).ne
    exact (f.bounds _ f.last).1.trans_le ((lo_le hx).trans (le_hi hx'))
  have hp := UnequalCentre.pure_right (w.inside.sub (through_sub F c))
    (star_through F c) reach
  have ha := UnequalHigh.apart w
  rw [not_nonempty_iff_eq_empty.mp op,card_empty]
  omega

def ceiling (n h : ℕ) := (2*(n-h-gap n)+1)*(2*(n-h-gap n)+1)/24

/-- With R the distance from the latest start to the right edge,
the bound 2o ≤ p(2R+p+3−2h) is at most p(t−3p), where
t = 2(n−h−gap n)+1. The final inequality uses (6p−t)² ≥ 0. -/
theorem intervals (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (small : p + gap n ≤ (c-1).toNat) :
    (avoids (ordinary F) c).card ≤ ceiling n B.card ∧ p+b ≤ n-B.card-gap n := by
  let R := n-c.toNat-p
  have room := f.room w
  have hc := mem_board.mp w.point
  have two := w.two
  have count : 2*(avoids (ordinary F) c).card + 2*p*B.card ≤ p*(2*R+p+3) := by
    refine UnequalGap.near_count (fun S => lo S-c) (fun S => hi S-c) ?_ ?_
      (by unfold R; omega)
    · intro S hs
      have line := ordinary_line hs
      have sub := ordinary_sub _ _ hs
      have low := w.lower S (mem_avoids.mpr ⟨sub,(mem_avoids.mp hs).2⟩)
      have sides := f.bounds _ hs
      have top := (mem_board.mp (w.inside sub (hi_mem line.ne))).2
      have width := line.width
      rw [Nat.cast_one,mul_one] at width
      unfold R
      omega
    intro S hs T ht eq₁ eq₂
    exact (ordinary_line hs).ext (ordinary_line ht) (by omega) (by omega)
  refine ⟨?_,by omega⟩
  let t := 2*(n-B.card-gap n)+1
  have linear : 2*R+p+3+3*p ≤ t + 2*B.card := by unfold R t; omega
  have mul := Nat.mul_le_mul_left p linear
  have square := UnequalGap.basic_square (6*p) t
  change (avoids (ordinary F) c).card ≤ t*t/24
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 24)).mpr
  nlinarith only [count,mul,square]

def test (n h : ℕ) : Bool :=
  if h ≤ n/2+1 then
    decide (11*(1+lowBound n+evenAllowance n h) + 8*(n-1) + ceiling n h +
      10*(n-h-gap n-1) ≤ 11*(n+(n-1)/4) + pairCount (n-1-h))
  else true

def batch (n : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => test n (UnequalGap.floorHeight n+j) && batch n j

theorem batch_sound (hs : batch n j = true) (low : UnequalGap.floorHeight n ≤ h)
    (high : h < UnequalGap.floorHeight n+j) : test n h = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [batch,Bool.and_eq_true] at hs
    rcases eq_or_lt_of_le (show h ≤ UnequalGap.floorHeight n+j by omega) with e|e
    · subst h
      exact hs.1
    exact ih hs.2 e

def tests (a : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => batch (a+j) 32 && tests a j

theorem tests_sound {a : ℕ} (hs : tests a j = true) (hl : a ≤ n) (hu : n < a+j) :
    batch n 32 = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [tests,Bool.and_eq_true] at hs
    rcases eq_or_lt_of_le (show n ≤ a+j by omega) with e|e
    · subst n
      exact hs.1
    exact ih hs.2 e

section
set_option maxRecDepth 4000
set_option maxHeartbeats 2000000

theorem check260 : tests 260 20 = true := by decide +kernel
theorem check280 : tests 280 20 = true := by decide +kernel

end

theorem checked (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*h) (cap : h ≤ n/2+1) :
    11*(1+lowBound n+evenAllowance n h) + 8*(n-1) + ceiling n h +
      10*(n-h-gap n-1) ≤ 11*(n+(n-1)/4) + pairCount (n-1-h) := by
  have hs : batch n 32 = true := by
    by_cases low : n < 280
    · exact tests_sound check260 hn low
    exact tests_sound check280 (by omega) (by omega)
  have ht := batch_sound (h := h) hs (by unfold UnequalGap.floorHeight; omega)
    (by unfold UnequalGap.floorHeight; omega)
  rw [test,ite_eq_left cap] at ht
  exact of_decide_eq_true ht

/-- The complementary graph regime has already been handled in
UnequalGap. The small-start estimate applies on the final forty boards
for every height at least two fifths of the board. -/
theorem bound (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (small : p + gap n ≤ (c-1).toNat) :
    F.card ≤ szabo n := by
  by_cases large : lowBound n < (avoidRows F c).card
  · exact UnequalGap.large_graph w r hk (by omega) hu tall large
  by_contra! big
  have cap := HeightConclusion.height w big
  have check := checked hn hu tall (by omega)
  rw [pair_eq] at check
  have price := charge w f r hk
  have used := f.openings w
  have count := intervals w f small
  have even := directed w (by omega)
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo at big
  omega

end
end Conjectures.Erdos272.Middle.UnequalSmallStart
