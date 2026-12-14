module

public import LeanNext.UnequalOpenings
public import LeanNext.OpeningPure
public import Conjectures.Erdos272.ReserveGridOrientation

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and the first case
of Lemma lem:pairs-graph. Count the boundary lists and all ordinary
avoiders separately. Reflection lets us pay for interior intervals
even when the centre and the ordinary intervals are on opposite sides
of the board's midpoint. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalCentre
open Finset WorstPoint CoverGraph GatePay UnequalHigh UnequalOpenings
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {B Y S H K : Block} {n h p b d j l r : ℕ} {c u : ℤ}

theorem reverse_witness (w : Witness F n c B) :
    Witness (reflect n F) n (mirror n c) (reflected n B) := by
  refine ⟨w.good.reverse n,w.inside.reverse,by simpa using w.many,
    mirror_board.mpr w.point,?_,?_,?_,by simpa using w.two⟩
  · rw [avoids_reverse,mem_reflect,reflected_reflected]
    exact w.misses
  · intro T ht
    rw [avoids_reverse,mem_reflect] at ht
    simpa using w.lower _ ht
  intro x
  obtain ⟨T,ht,hx,hs⟩ := w.others (mirror n x)
  exact ⟨reflected n T,by simpa using ht,by simpa using hx,by simpa using hs⟩

theorem reverse_second (r : Second F c u Y) (n : ℕ) :
    Second (reflect n F) (mirror n c) (mirror n u) (reflected n Y) := by
  refine ⟨?_,?_,?_,?_⟩
  · have := r.diff
    unfold mirror
    omega
  · rw [avoids_reverse,mem_reflect,reflected_reflected]
    exact r.misses
  · intro T ht
    rw [avoids_reverse,mem_reflect] at ht
    simpa using r.lower _ ht
  intro x hx
  obtain ⟨T,ht,miss,sz⟩ := r.rest (mirror n x) (by unfold mirror at *; omega)
  exact ⟨reflected n T,by simpa using ht,by simpa using miss,by simpa using sz⟩

theorem ordinary_right (right : ReserveGrid.Right F c) :
    ∀ S ∈ avoids (ordinary F) c, c < lo S := by
  intro S hs
  obtain ⟨hs,hc⟩ := mem_avoids.mp hs
  obtain ⟨hr,he⟩ := mem_byStep.mp hs
  exact right S hr (by simp [he,ReserveGrid.OnGrid]) hc

private theorem fee_le {V : Pool} (hg : Grid V l r) (hn : (l+r)*d < n) :
    OpeningCharge.fee (l+r) ≤ OpeningCharge.rate n d := by
  have hr : ∀ k ≤ l+r, ReserveGrid.room n k d = 1 := fun k hk =>
    ite_eq_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) hn)
  have h2 := hr 2 (ReserveGrid.grid_long hg)
  unfold OpeningCharge.fee OpeningCharge.rate
  split
  · omega
  have h4 := hr 4 (by omega)
  split
  · omega
  have h6 := hr 6 (by omega)
  omega

/-- A pure estimate with a one-step reach on every occupied grid.
There is no requirement that any opening is present. -/
theorem pure_right (hb : Inside n G) (hc : Star G c) (reach : ∀ S ∈ G, c < hi S) :
    11*(regular G).card ≤ 10*(covered (regular G) c).card + 3*(n-1) := by
  have per_step (d : ℕ) (hd : d ∈ Icc 1 n) :
      11*(byStep (regular G) d).card ≤
      10*(tokens (byStep (regular G) d) c d).card + OpeningCharge.rate n d := by
    let A := byStep (regular G) d
    change 11*A.card ≤ 10*(tokens A c d).card + OpeningCharge.rate n d
    by_cases ne : A.Nonempty
    · have sl := regular_slice hc d
      obtain ⟨l,r,hg⟩ := sl.grid ne
      have sub : A ⊆ G := (byStep_sub _ _).trans (regular_sub _)
      have hpos : 0 < d := (mem_Icc.mp hd).1
      have cross : AcrossGrid (cells A c d) l r 0 := by
        refine ⟨hg,?_⟩
        intro i hi
        obtain ⟨S,hs,rfl⟩ := mem_image.mp hi
        apply (pix_lt (c := c) hpos).mp
        rw [(sl.line hs).pix_hi (sl.star hs),Nat.cast_zero,pix_zero]
        exact reach S (sub hs)
      have pay := OpeningCharge.gain (Q := ∅) cross (by simp) (by simp)
      rw [sdiff_empty,sl.count] at pay
      have hfee := fee_le hg (sl.bounds (hb.sub sub) hg).2.2
      have htoken := sl.bill_le hpos l r
      exact pay.trans (Nat.add_le_add (Nat.mul_le_mul_left 10 htoken) hfee)
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
    exact Nat.zero_le _
  have sum := sum_le_sum per_step
  rw [sum_add_distrib,← mul_sum,← mul_sum,← steps_count hb] at sum
  have htokens := tokens_sum (regular G) c n ∅
  simp at htokens
  have rates := OpeningCharge.total_rate n
  omega

theorem charge (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) :
    11*F.card + (n-1-B.card).choose 2 + 10*(openings F n c).card ≤
      11*((n-1).choose 2 + 1 + (avoidRows F c).card + (avoids (regular F) c).card) +
        8*n := by
  by_cases op : (openings F n c).Nonempty
  · exact OpeningCharge.second w r hk op
  have reach (S : Block) (hs : S ∈ through F c) : c < hi S := by
    obtain ⟨x,hx,hx'⟩ := w.good.hits (ordinary_sub _ _ f.last) (through_sub _ _ hs)
      (ordinary_line f.last).ne
    exact (f.bounds _ f.last).1.trans_le ((lo_le hx).trans (le_hi hx'))
  have hp := pure_right (w.inside.sub (through_sub F c)) (star_through F c) reach
  have hr := PairRay.rooted w.good w.inside w.point w.misses
  have ha := UnequalHigh.apart w
  have hs := root_split F c
  have hd := partition w r hk
  rw [not_nonempty_iff_eq_empty.mp op,card_empty]
  omega

def centralTest (n h j : ℕ) :=
  decide (11*(1+lowBound n+evenAllowance n h) + 8*n + pairCount (j+2-h) +
      10*(2*(j+1-h)-1) ≤ 11*(n+(n-1)/4) + pairCount (n-1-h))

theorem centered_frame (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (tall : n ≤ 3*(B.card-1))
    (low : (avoidRows F c).card ≤ lowBound n) (right : (n:ℤ)-c ≤ j)
    (check : centralTest n B.card j = true) : F.card ≤ szabo n := by
  have ho : (avoids (ordinary F) c).card ≤ pairCount (j+2-B.card) := by
    refine interval_count (a := c+1) (b := n) (fun _ hs => ordinary_line hs) ?_ ?_
      (by omega)
    · intro S hs
      exact w.lower S (mem_avoids.mpr ⟨ordinary_sub _ _ hs,(mem_avoids.mp hs).2⟩)
    intro S hs x hx
    have := (f.bounds _ hs).1
    have := lo_le hx
    exact mem_Icc.mpr ⟨by omega,(mem_board.mp (w.inside (ordinary_sub _ _ hs) hx)).2⟩
  have hv := directed w tall
  have hp := charge w f r hk
  have hm := f.openings w
  have room := f.room w
  unfold centralTest at check
  have ht := of_decide_eq_true check
  rw [pair_eq (n-1-B.card)] at ht
  have hbase := base_decomp w.point
  rw [links_card w.point,card_board] at hbase
  unfold szabo
  omega

def radius (n h : ℕ) :=
  if 260 ≤ n then
    if 46*n ≤ 100*h then 3*n/4 else 62*n/100
  else if 47*n ≤ 100*h then
    if 240 ≤ n then 73*n/100 else 71*n/100
  else 56*n/100

def pureTest (n h : ℕ) :=
  decide (11*(1+lowBound n+evenAllowance n h) + 9*n ≤
    11*(n+(n-1)/4) + pairCount (n-1-h))

def test (n h : ℕ) :=
  if h ≤ n/2+1 then centralTest n h (radius n h) && pureTest n h else true

def batch (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => test n (UnequalGap.floorHeight n+k) && batch n k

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
set_option maxHeartbeats 1600000

theorem check220 : tests 220 20 = true := by decide +kernel
theorem check240 : tests 240 20 = true := by decide +kernel
theorem check260 : tests 260 20 = true := by decide +kernel
theorem check280 : tests 280 20 = true := by decide +kernel

end

theorem checked (hn : 220 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*h) (cap : h ≤ n/2+1) :
    centralTest n h (radius n h) = true ∧ pureTest n h = true := by
  have hs : batch n 32 = true := by
    by_cases h1 : n < 240
    · exact tests_sound check220 hn h1
    by_cases h2 : n < 260
    · exact tests_sound check240 (by omega) h2
    by_cases h3 : n < 280
    · exact tests_sound check260 (by omega) h3
    exact tests_sound check280 (by omega) (by omega)
  have ht := batch_sound (h := h) hs (by unfold UnequalGap.floorHeight; omega)
    (by unfold UnequalGap.floorHeight; omega)
  rwa [test,ite_eq_left cap,Bool.and_eq_true] at ht

/-- With no ordinary avoider, the central location condition drops out. -/
theorem no_ordinary (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 220 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (empty : ¬ (avoids (ordinary F) c).Nonempty) : F.card ≤ szabo n := by
  by_cases large : lowBound n < (avoidRows F c).card
  · exact UnequalGap.large_graph w r hk hn hu tall large
  by_contra! big
  have cap := HeightConclusion.height w big
  have htest := (checked hn hu tall (show B.card ≤ n/2+1 by omega)).2
  unfold pureTest at htest
  have ht := of_decide_eq_true htest
  rw [pair_eq] at ht
  have hp := OpeningPure.pure_root (w.inside.sub (through_sub F c)) (star_through F c)
  have hr := PairRay.rooted w.good w.inside w.point w.misses
  have ha := UnequalHigh.apart w
  have hs := root_split F c
  have hd := partition w r hk
  have hv := directed w (by omega)
  rw [not_nonempty_iff_eq_empty.mp empty,card_empty] at hv
  have hbase := base_decomp w.point
  rw [links_card w.point,card_board] at hbase
  unfold szabo at big
  omega

theorem right_bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 220 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (right : ReserveGrid.Right F c) (side : (n:ℤ)-c ≤ radius n B.card) :
    F.card ≤ szabo n := by
  by_cases large : lowBound n < (avoidRows F c).card
  · exact UnequalGap.large_graph w r hk hn hu tall large
  by_cases ne : (avoids (ordinary F) c).Nonempty
  · by_contra! big
    have cap := HeightConclusion.height w big
    obtain ⟨H,K,p,b,f⟩ := UnequalOpenings.choose w ne (ordinary_right right)
    exact big.not_ge (centered_frame w f r hk (by omega) (le_of_not_gt large) side
      (checked hn hu tall (by omega)).1)
  exact no_ordinary w r hk hn hu tall ne

/-- Both orientations and both graph regimes, with no hypotheses
on the location, number or steps of regular avoiders. -/
theorem bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 220 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (left : c-1 ≤ (radius n B.card : ℤ)) (right : (n:ℤ)-c ≤ radius n B.card) :
    F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact right_bound w r hk hn hu tall h right
  have h' := right_bound (reverse_witness w) (reverse_second r n) (by simpa using hk)
    hn hu (by simpa using tall) h (by rw [reflected_card]; unfold mirror; omega)
  rwa [reflect_card] at h'

/-- In particular the middle half of the board is covered for every
height at least 46 percent of n on the final forty sizes. -/
theorem middle_half (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (high : 46*n ≤ 100*B.card)
    (left : 4*(c-1) ≤ 3*(n:ℤ)) (right : 4*((n:ℤ)-c) ≤ 3*(n:ℤ)) :
    F.card ≤ szabo n := by
  apply bound w r hk (by omega) hu (by omega) <;>
    rw [radius,ite_eq_left hn,ite_eq_left high] <;> omega

end
end Conjectures.Erdos272.Middle.UnequalCentre
