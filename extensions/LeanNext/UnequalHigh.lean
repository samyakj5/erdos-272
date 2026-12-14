module

public import LeanNext.UnequalEnd
public import LeanNext.CoreDivisors
public import LeanNext.SinglePair

/-! The two charges of paper/tex/pairs.tex, eq:pairs-two, Proposition
prop:pairs-long. Here the regular rows avoiding the centre are retained
as a separate variable. The two larger branches of Lemma lem:pairs-graph
use all triples, while the small branch uses the actual first minimum.
In the high range the ordinary and step-two avoiders are counted separately. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalHigh
open Finset WorstPoint CoverGraph
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {B Y S : Block} {n h d t V j : ℕ} {c u : ℤ}

/-- A direct application of the endpoint project's one-grid pure rate.
Only through progressions are included in this sum. -/
theorem pure_root (hb : Inside n G) (hc : Star G c) :
    21*(regular G).card ≤ 20*(covered (regular G) c).card + 11*n := by
  obtain ⟨fee,hfee,hs⟩ := ReserveGrid.exists_pure_tight (n := n)
  have step_bound (d : ℕ) (hd : d ∈ Icc 1 n) :
      21*(byStep (regular G) d).card ≤
      20*(tokens (byStep (regular G) d) c d).card + fee d := by
    by_cases he : (byStep (regular G) d).Nonempty
    · have s := regular_slice hc d
      obtain ⟨l,r,hg⟩ := s.grid he
      have sub : byStep (regular G) d ⊆ G := (byStep_sub _ _).trans (regular_sub _)
      have hw := (s.bounds (hb.sub sub) hg).2.2
      have hp := hfee d hd _ l r hg hw
      rw [s.count] at hp
      have ht := s.bill_le (mem_Icc.mp hd).1 l r
      omega
    rw [not_nonempty_iff_eq_empty.mp he,card_empty,mul_zero]
    exact Nat.zero_le _
  have sum := sum_le_sum step_bound
  rw [sum_add_distrib,← mul_sum,← mul_sum,← steps_count hb] at sum
  have htokens := tokens_sum (regular G) c n ∅
  simp at htokens
  omega

theorem apart (w : Witness F n c B) :
    (crooked (through F c)).card + (covered (regular (through F c)) c).card ≤
      (n-1).choose 2 := by
  have hf := w.good.sub (through_sub F c)
  have hb := w.inside.sub (through_sub F c)
  have hc := star_through F c
  have p := crooked_count hf hb hc (redirect_empty hc)
  simp at p
  have hs := covered_sub c (hb.sub (regular_sub (through F c)))
  have h := (Nat.add_le_add_right p _).trans_eq (card_sdiff_add_card_eq_card hs)
  rw [links_card w.point,card_board] at h
  exact h

theorem partition (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 3) :
    F.card ≤ 1 + (avoidRows F c).card + (regular F).card +
      (crooked (through F c)).card := by
  have ht := (TwoPairs.three_le_second_iff w r).mp hk.ge
  have hd := w.divide
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [eq] at hd
  omega

theorem root_split (F : Family) (c : ℤ) :
    (regular (through F c)).card + (avoids (regular F) c).card = (regular F).card := by
  rw [← rooted_eq]
  exact split_through (regular F) c

/-- A weighted first-hit count. This branch is independent of E₁. -/
theorem first_charge (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 3) :
    21*F.card + (n-1-B.card).choose 2 ≤
      21*((n-1).choose 2 + 1 + (avoidRows F c).card + (avoids (regular F) c).card) +
        11*n := by
  have hp := pure_root (w.inside.sub (through_sub F c)) (star_through F c)
  have hr := PairRay.rooted w.good w.inside w.point w.misses
  have ha := apart w
  have hs := root_split F c
  have hd := partition w r hk
  omega

/-- The second charge retains all pairs after the first two as a
further deduction. For triples, the charge is 20 for a crooked triple
and 19 for a regular one. -/
theorem second_charge (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 3) :
    40*F.card + 20*(∑ S ∈ crooked (through F c), ((ProtectedPairs.unpaid c S).card - 2)) ≤
      40*(1 + (avoidRows F c).card) + 19*UnequalEnd.cost n +
      20*((n-1).choose 2 + (triples F).card + (ProtectedPairs.singles F c).card) +
      19*(smallProgressions F 4).card + 11*n + 21*(avoids (regular F) c).card := by
  have hp := pure_root (w.inside.sub (through_sub F c)) (star_through F c)
  have hr := ProtectedPairs.full_count w.good w.inside w.point
  have hs := root_split F c
  have hd := partition w r hk
  have hl := UnequalEnd.long_price w
  omega

def pairCount (j : ℕ) := (j*j-j)/2

theorem pair_eq (j : ℕ) : pairCount j = j.choose 2 := by
  have h := pairs_card (board j)
  rw [card_pairs,card_board] at h
  unfold pairCount
  omega

def exceptional (n : ℕ) := 3*((n-1)/4)
def lowBound (n : ℕ) := 2*(n-4)
def middleBound (n : ℕ) := 3*(n-4)-2
def lastBound (n : ℕ) := 4*(n-4)-4
def edgeLimit (n : ℕ) := (n-1)*(n-1+157)/48

def light (n h V : ℕ) : Bool :=
  decide (21*(1+lowBound n+V) + 11*n ≤
    21*(n+(n-1)/4) + pairCount (n-1-h))

def heavy (n U t V : ℕ) : Bool :=
  decide (40*(1+U) + 19*UnequalEnd.cost n + 20*(t+exceptional n) + 11*n + 21*V ≤
    40*(n+(n-1)/4) + 20*pairCount (n-1))

theorem light_sound (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 3)
    (hu : (avoidRows F c).card ≤ lowBound n) (hv : (avoids (regular F) c).card ≤ V)
    (test : light n B.card V = true) : F.card ≤ szabo n := by
  unfold light at test
  have ht := of_decide_eq_true test
  rw [pair_eq] at ht
  have h := first_charge w r hk
  have hb := base_decomp w.point
  rw [links_card w.point,card_board] at hb
  unfold szabo
  omega

theorem heavy_sound {U : ℕ} (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 3)
    (he : (ProtectedPairs.singles F c).card ≤ exceptional n)
    (hu : (avoidRows F c).card ≤ U) (ht : (triples F).card + (smallProgressions F 4).card ≤ t)
    (hv : (avoids (regular F) c).card ≤ V) (test : heavy n U t V = true) :
    F.card ≤ szabo n := by
  unfold heavy at test
  have hx := of_decide_eq_true test
  rw [pair_eq] at hx
  have h := second_charge w r hk
  have hb := base_decomp w.point
  rw [links_card w.point,card_board] at hb
  unfold szabo
  omega

/-- Bound the C₄-free graph by testing the first excluded edge count.
The threshold is a rational upper approximation to the positive root. -/
def quadraticTest (n : ℕ) : Bool :=
  let e := 2*(edgeLimit n + 1)
  decide ((n-1)*((n-1)*(n-1-1)+e) < e*e)

theorem edge_bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 5 ≤ B.card) (large : lowBound n < (avoidRows F c).card)
    (test : quadraticTest n = true) :
    (triples F).card + (smallProgressions F 4).card ≤ edgeLimit n := by
  have g := graph w r hk (by omega)
  have count := UnequalEnd.all_triples w (by omega) g
  by_contra! hn
  have h' : edgeLimit n + 1 ≤ (triples F).card + (smallProgressions F 4).card := hn
  have h := g.quadratic (crooked_covers w) (CoreDivisors.price_lt w high) large
    (h'.trans count)
  rw [card_erase_of_mem w.point,card_board] at h
  unfold quadraticTest at test
  exact (of_decide_eq_true test).not_ge h

/-- The two directed prices for the high-height regular avoiders. -/
def ordinaryAllowance (n h : ℕ) := pairCount (n/2+4-h)
def evenAllowance (n h : ℕ) := capacity h ((n-1)/2) / 4

theorem interval_count {a b : ℤ} (line : ∀ S ∈ G, Line S 1)
    (size : ∀ S ∈ G, h ≤ S.card) (sub : ∀ S ∈ G, S ⊆ Icc a b)
    (room : b-a+1 ≤ (j : ℤ)) : G.card ≤ pairCount (j+2-h) := by
  have target : (pairs (Icc a (b+2-h))).card ≤ pairCount (j+2-h) := by
    rw [card_pairs,Int.card_Icc,pair_eq]
    exact Nat.choose_le_choose 2 (by omega)
  refine le_trans ?_ target
  apply count_inj (fun S => (lo S,hi S + 2 - (h : ℤ)))
  · intro S hs
    have sl := line S hs
    have sz := size S hs
    have loB := mem_Icc.mp (sub S hs (lo_mem sl.ne))
    have hiB := mem_Icc.mp (sub S hs (hi_mem sl.ne))
    have sw := sl.width
    rw [Nat.cast_one,mul_one] at sw
    apply mem_pairs.mpr
    simp only [mem_Icc]
    omega
  intro S hs T ht eq
  have h1 := congrArg Prod.fst eq
  have h2 := congrArg Prod.snd eq
  dsimp only at h1 h2
  exact (line S hs).ext (line T ht) h1 (by omega)

/-- Every ordinary avoiding progression is on the same side. A board
side of length j accommodates at most C(j+2−h,2) such intervals. -/
theorem ordinary_bound (w : Witness F n c B)
    (left : c-1 ≤ (j : ℤ)) (right : (n : ℤ)-c ≤ j) :
    (avoids (ordinary F) c).card ≤ pairCount (j+2-B.card) := by
  let G := avoids (ordinary F) c
  have sub : G ⊆ F := (avoids_sub _ _).trans (step_sub Subset.rfl 1)
  have line (S : Block) (hs : S ∈ G) : Line S 1 :=
    byStep_line (F := F) Subset.rfl (avoids_sub _ _ hs)
  have size (S : Block) (hs : S ∈ G) : B.card ≤ S.card :=
    w.lower S (mem_avoids.mpr ⟨sub hs,(mem_avoids.mp hs).2⟩)
  have side (S : Block) (hs : S ∈ G) : hi S < c ∨ c < lo S := by
    have h := (mem_avoids.mp hs).2
    rw [(line S hs).interval,mem_Icc] at h
    omega
  by_cases hl : ∃ T ∈ G, hi T < c
  · obtain ⟨T,ht,low⟩ := hl
    refine interval_count (a := 1) (b := c-1) line size ?_ (by omega)
    intro S hs x hx
    have loB := (mem_board.mp (w.inside (sub hs) hx)).1
    obtain ⟨y,hy,hy'⟩ := w.good.hits (sub ht) (sub hs) (line T ht).ne
    have hyT := le_hi hy
    have hyS := lo_le hy'
    have hS := side S hs
    have hxS := le_hi hx
    exact mem_Icc.mpr (by omega)
  refine interval_count (a := c+1) (b := n) line size ?_ (by omega)
  intro S hs x hx
  have hiB := (mem_board.mp (w.inside (sub hs) hx)).2
  have hS := (side S hs).resolve_left (fun h => hl ⟨S,hs,h⟩)
  have hxS := lo_le hx
  exact mem_Icc.mpr (by omega)

/-- If the first minimum excludes step three, only the ordinary and
step-two prices remain. -/
theorem directed (w : Witness F n c B) (tall : n ≤ 3*(B.card-1)) :
    (avoids (regular F) c).card ≤ (avoids (ordinary F) c).card + evenAllowance n B.card := by
  have two : 2 ≤ B.card := w.two
  have lim : (longProgressions F B.card 2).card ≤ evenAllowance n B.card := by
    have := step_capacity w two (show 0 < 2 by decide)
    unfold evenAllowance
    omega
  refine le_trans ?_ (Nat.add_le_add_left lim _)
  apply count_union
  intro S hs
  obtain ⟨hr,hc⟩ := mem_avoids.mp hs
  have hf := regular_sub _ hr
  have sz := w.lower S (mem_avoids.mpr ⟨hf,hc⟩)
  have line := (mem_regular.mp hr).2.1.line
  have pos := line.pos
  have width := (line.bounds (w.inside hf)).2.2
  by_cases h : step S = 1
  · exact .inl (mem_avoids.mpr ⟨mem_byStep.mpr ⟨hr,h⟩,hc⟩)
  have eq : step S = 2 := by
    by_contra ne
    have := Nat.mul_le_mul (show B.card-1 ≤ S.card-1 by omega) (show 3 ≤ step S by omega)
    omega
  exact .inr (mem_filter.mpr ⟨mem_byStep.mpr ⟨hr,eq⟩,sz⟩)

/-- Each allowance is a lower threshold for the number of regular
avoiders needed in a counterexample. The last two exclude equality. -/
def middleRoom (n : ℕ) := (n-125)*n/25
def lastRoom (n : ℕ) := (n-92)*n/20
def reserve (n : ℕ) := (n-220)*n/300

def heightLimit (n : ℕ) :=
  if 220 ≤ n then n/2+1 else n-1-(3*n/10+45)

def allowance (n h : ℕ) :=
  if 220 ≤ n ∧ 47*n ≤ 100*h then
    evenAllowance n h + if 260 ≤ n then max (reserve n) (ordinaryAllowance n h) else reserve n
  else reserve n

theorem reserve_le (n h : ℕ) : reserve n ≤ allowance n h := by
  unfold allowance
  split_ifs <;> omega

def checkHeight (n h : ℕ) : Bool :=
  light n h (allowance n h) &&
    decide (allowance n h ≤ middleRoom n ∧ allowance n h ≤ lastRoom n)

def heights (n : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => checkHeight n k && heights n k

theorem heights_sound (check : heights n j = true) (lt : h < j) :
    checkHeight n h = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [heights,Bool.and_eq_true] at check
    rcases eq_or_lt_of_le (show h ≤ j by omega) with e | e
    · exact e.symm ▸ check.1
    exact ih check.2 e

def atSize (n : ℕ) : Bool :=
  (quadraticTest n && heavy n (lastBound n) (n/2+1) (lastRoom n)) &&
    (if 125 ≤ n then
      heavy n (middleBound n) (edgeLimit n) (middleRoom n) && heights n (heightLimit n+1)
    else true)

def checks (start : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => atSize (start+k) && checks start k

theorem checks_sound {start : ℕ} (test : checks start j = true)
    (hl : start ≤ n) (hu : n < start+j) : atSize n = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [checks,Bool.and_eq_true] at test
    rcases eq_or_lt_of_le (by omega : n ≤ start+j) with he | he
    · subst n
      exact test.1
    exact ih test.2 he

section
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem test92 : checks 92 33 = true := by decide +kernel
theorem test125 : checks 125 35 = true := by decide +kernel
theorem test160 : checks 160 30 = true := by decide +kernel
theorem test190 : checks 190 30 = true := by decide +kernel
theorem test220 : checks 220 20 = true := by decide +kernel
theorem test240 : checks 240 20 = true := by decide +kernel
theorem test260 : checks 260 20 = true := by decide +kernel
theorem test280 : checks 280 20 = true := by decide +kernel

end

theorem at_size (hn : 92 ≤ n) (hu : n ≤ 299) : atSize n = true := by
  by_cases h1 : n < 125
  · exact checks_sound test92 hn h1
  by_cases h2 : n < 160
  · exact checks_sound test125 (by omega) h2
  by_cases h3 : n < 190
  · exact checks_sound test160 (by omega) h3
  by_cases h4 : n < 220
  · exact checks_sound test190 (by omega) h4
  by_cases h5 : n < 240
  · exact checks_sound test220 (by omega) h5
  by_cases h6 : n < 260
  · exact checks_sound test240 (by omega) h6
  by_cases h7 : n < 280
  · exact checks_sound test260 (by omega) h7
  exact checks_sound test280 (by omega) (by omega)

theorem prices (hn : 125 ≤ n) (hu : n ≤ 299) :
    heavy n (middleBound n) (edgeLimit n) (middleRoom n) = true ∧
    heights n (heightLimit n+1) = true := by
  have h := at_size (by omega) hu
  rw [atSize,Bool.and_eq_true,ite_eq_left hn] at h
  simpa only [Bool.and_eq_true] using h.2

/-- Matching range. A counterexample must have more than (n−92)n/20
regular avoiders, independently of the height. -/
theorem matching_case (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 5 ≤ B.card) (cap : B.card ≤ n/2+1)
    (hn : 92 ≤ n) (hu : n ≤ 299) (large : middleBound n < (avoidRows F c).card)
    (hv : (avoids (regular F) c).card ≤ lastRoom n) : F.card ≤ szabo n := by
  have rates := at_size hn hu
  rw [atSize,Bool.and_eq_true,Bool.and_eq_true] at rates
  have htest := rates.1.2
  have g := graph w r hk (by omega)
  have h := CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w high) (by omega)
  have hedges := g.matching_card (h.2 large).1 (avoider_cover w w.misses)
  have ht := (UnequalEnd.all_triples w (by omega) g).trans (hedges.trans cap)
  exact heavy_sound w r hk (SinglePair.singles_strong w.good w.inside w.point)
    h.1 ht hv htest

/-- The intermediate range uses the all-triples quadratic estimate. -/
theorem middle_case (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 5 ≤ B.card) (hn : 125 ≤ n) (hu : n ≤ 299)
    (large : lowBound n < (avoidRows F c).card)
    (small : (avoidRows F c).card ≤ middleBound n)
    (hv : (avoids (regular F) c).card ≤ middleRoom n) : F.card ≤ szabo n := by
  have rates := at_size (by omega) hu
  rw [atSize,Bool.and_eq_true,Bool.and_eq_true] at rates
  have htest := rates.1.1
  have ht := edge_bound w r hk high large htest
  exact heavy_sound w r hk (SinglePair.singles_strong w.good w.inside w.point)
    small ht hv (prices hn hu).1

/-- All three graph branches at a specified cap on regular avoiders. -/
theorem bounded_away (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 5 ≤ B.card) (cap : B.card ≤ n/2+1)
    (hn : 125 ≤ n) (hu : n ≤ 299) (height : B.card ≤ heightLimit n)
    (hv : (avoids (regular F) c).card ≤ allowance n B.card) : F.card ≤ szabo n := by
  have p := heights_sound (prices hn hu).2 (show B.card < heightLimit n+1 by omega)
  rw [checkHeight,Bool.and_eq_true] at p
  obtain ⟨lightTest,rooms⟩ := p
  have hr := of_decide_eq_true rooms
  rcases le_or_gt (avoidRows F c).card (lowBound n) with low | large
  · exact light_sound w r hk low hv lightTest
  rcases le_or_gt (avoidRows F c).card (middleBound n) with mid | last
  · exact middle_case w r hk high hn hu large mid (hv.trans hr.1)
  exact matching_case w r hk high cap (by omega) hu last (hv.trans hr.2)

/-- For 220–299 the height restriction is precisely the paper's cap.
In particular a counterexample requires at least one regular avoider. -/
theorem required_away (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 5 ≤ B.card) (cap : B.card ≤ n/2+1)
    (hn : 220 ≤ n) (hu : n ≤ 299) (big : szabo n < F.card) :
    reserve n < (avoids (regular F) c).card := by
  by_contra! small
  have height : B.card ≤ heightLimit n := by rwa [heightLimit,ite_eq_left hn]
  exact big.not_ge (bounded_away w r hk high cap (by omega) hu height
    (small.trans (reserve_le ..)))

/-- Only ordinary avoiding intervals need to be counted in this range. -/
theorem few_ordinary (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 47*n ≤ 100*B.card) (cap : B.card ≤ n/2+1)
    (hn : 220 ≤ n) (hu : n ≤ 299) (few : (avoids (ordinary F) c).card ≤ reserve n) :
    F.card ≤ szabo n := by
  have height : B.card ≤ heightLimit n := by rwa [heightLimit,ite_eq_left hn]
  refine bounded_away w r hk (by omega) cap (by omega) hu height ?_
  have hs := directed w (by omega)
  rw [allowance,ite_eq_left (And.intro hn high)]
  split <;> omega

/-- A geometric subrange of prop:pairs-long without any counting
assumption on the family. The centre can be two positions off the middle. -/
theorem central (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 47*n ≤ 100*B.card) (cap : B.card ≤ n/2+1)
    (hn : 260 ≤ n) (hu : n ≤ 299)
    (left : c-1 ≤ ((n/2+2 : ℕ) : ℤ)) (right : (n : ℤ)-c ≤ ((n/2+2 : ℕ) : ℤ)) :
    F.card ≤ szabo n := by
  have hn' : 220 ≤ n := by omega
  have height : B.card ≤ heightLimit n := by rwa [heightLimit,ite_eq_left hn']
  refine bounded_away w r hk (by omega) cap (by omega) hu height ?_
  have hs := directed w (by omega)
  have hi := ordinary_bound w left right
  rw [show n/2+2+2 = n/2+4 by omega] at hi
  rw [allowance,ite_eq_left (And.intro hn' high),ite_eq_left hn,ordinaryAllowance]
  omega

end
end Conjectures.Erdos272.Middle.UnequalHigh
