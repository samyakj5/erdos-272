module

public import LeanNext.UnequalSmallStart
public import LeanNext.UnequalStrip

/-! paper/tex/pairs.tex, Proposition prop:pairs-long. The short corner
of the crossing grid allows a charge of 12 against 10 on rooted
progressions. The error depends on the difference between the left
extent and the latest start. Bounding this difference makes the charge
uniform in both parameters. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalSlope
open Finset WorstPoint CoverGraph GatePay UnequalHigh UnequalOpenings
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {B Y H K : Block} {n d p b j h : ℕ} {c u : ℤ}

def minimum (n : ℕ) := (n+4)/5
def width (n : ℕ) := n-1-minimum n
def difference (n : ℕ) := min 38 (minimum n-16)

def error (k a e T w : ℕ) :=
  min ((w+1)*(w+1)/4)
    (max (k+11-10*a) (k*T+11-10*a*(min T e)))

/-- An upper bound on the extra cost at fixed d. Here v is the width
of the occupied strip, q the reach, x the permitted left extent and
w the full ambient width. The two endpoint prices use v=1 and v=T. -/
theorem pointwise {x q v z k a e T w A : ℕ}
    (rows : A ≤ (x+1)*v) (diff : x+1 ≤ q+k) (room : x+v ≤ w)
    (height : e ≤ z) (cut : a ≤ min q e) (top : v ≤ T) :
    A ≤ (q*v + 10*(min q z)*(min v z) - 11) + error k a e T w := by
  have size : A ≤ (w+1)*(w+1)/4 := by
    have h := product_bound (x+1) v
    have small : x+1+v ≤ w+1 := by omega
    exact rows.trans (h.trans (Nat.div_le_div_right (Nat.mul_le_mul small small)))
  rcases Nat.eq_zero_or_pos v with hv|hv
  · rw [hv,mul_zero] at rows
    omega
  have price := rows.trans (Nat.mul_le_mul_right v diff)
  rw [add_mul] at price
  have save := Nat.mul_le_mul (Nat.mul_le_mul_left 10 (show a ≤ min q z by omega))
    (show min v e ≤ min v z by omega)
  have rem : k*v + 11 ≤ 10*a*min v e + max (k+11-10*a) (k*T+11-10*a*(min T e)) := by
    by_cases he : e ≤ v
    · rw [min_eq_right he,min_eq_right (he.trans top)]
      have := Nat.mul_le_mul_left k top
      omega
    rw [min_eq_left (show v ≤ e by omega)]
    by_cases hk : k ≤ 10*a
    · have := UnequalStrip.slope hk (show 1 ≤ v by omega)
      rw [mul_one,mul_one] at this
      omega
    have h₁ := UnequalStrip.slope (show 10*a ≤ k by omega) top
    have h₂ := Nat.mul_le_mul_left (10*a) (show min T e ≤ T from min_le_left ..)
    omega
  unfold error
  omega

def fee (n d : ℕ) :=
  let k := (difference n+d-1)/d+1
  let q := (minimum n-difference n)/d
  let e := UnequalGap.floorHeight n/(2*d)
  error k (min q e) e (width n/d-q) ((n-1)/d)

theorem geometry {L R : ℕ}
    (len : L+R = n-1) (hl : minimum n ≤ L) (cut : L < p + difference n)
    (hd : 0 < d) :
    L/d+1 ≤ (p-1)/d + ((difference n+d-1)/d+1) ∧
    (minimum n-difference n)/d ≤ (p-1)/d ∧ R ≤ width n := by
  have h₁ := Nat.lt_div_mul_add (a := p-1) hd
  have h₂ := Nat.lt_div_mul_add (a := difference n+d-1) hd
  have h₃ := Nat.div_mul_le_self L d
  have gap : L/d ≤ (p-1)/d + (difference n+d-1)/d := by
    by_contra! bad
    have h := Nat.mul_le_mul_right d (show
      (p-1)/d + (difference n+d-1)/d + 1 ≤ L/d by omega)
    rw [add_mul,add_mul,one_mul] at h
    omega
  refine ⟨by omega,Nat.div_le_div_right (by omega),?_⟩
  unfold width
  omega

theorem joint_width {L R v q : ℕ} (length : L+R = n-1)
    (cap : v ≤ R/d-q) (hd : 0 < d) : L/d+v ≤ (n-1)/d := by
  apply (Nat.le_div_iff_mul_le hd).mpr
  rw [add_mul]
  have h := (Nat.mul_le_mul_right d (cap.trans (Nat.sub_le _ _))).trans (Nat.div_mul_le_self R d)
  have := Nat.div_mul_le_self L d
  omega

theorem grid_rate (w : Witness F n c B) (cut : Cut F n c (c+p-1))
    (tall : 2*n ≤ 5*B.card) (hl : minimum n ≤ (c-1).toNat)
    (start : (c-1).toNat < p + difference n) (hd : d ∈ Icc 1 n) :
    12*(byStep (regular (through F c)) d).card ≤
      10*(spent F n c d).card + OpeningCharge.rate n d +
      if d ≤ (n-1)/2 then fee n d else 0 := by
  let A := byStep (regular (through F c)) d
  have sub : A ⊆ through F c := (byStep_sub ..).trans (regular_sub _)
  by_cases ne : A.Nonempty
  · obtain ⟨S,hS⟩ := ne
    have sl := regular_slice (star_through F c) d
    have line := sl.line hS
    have span := (line.bounds (w.inside (through_sub _ _ (sub hS)))).2.2
    have size := sl.size hS
    have shrink := Nat.mul_le_mul_right d (show 2 ≤ S.card-1 by omega)
    rw [ite_eq_left (show d ≤ (n-1)/2 by omega)]
    have pos : 0 < d := (mem_Icc.mp hd).1
    obtain ⟨v,hv,ha,hs⟩ := OpeningStrip.slice (p := p) cut w sl sub pos
    have length : (c-1).toNat+(n-c.toNat) = n-1 := by
      have := mem_board.mp w.point
      omega
    obtain ⟨gap,hq,hr⟩ := geometry length hl start pos
    have he : UnequalGap.floorHeight n/(2*d) ≤ B.card/(2*d) :=
      Nat.div_le_div_right (by unfold UnequalGap.floorHeight; omega)
    have top : v ≤ width n/d - (minimum n-difference n)/d := by
      have larger : (n-c.toNat)/d ≤ width n/d := Nat.div_le_div_right hr
      omega
    have extra := pointwise ha gap (joint_width length hv pos) he
      (min_le_min hq (le_refl _)) top
    have lift := card_le_card (spent_subset (d := d) (regular_sub_pool F n c d))
    dsimp only [fee]
    omega
  change 12*A.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
  exact Nat.zero_le _

def allowance (n : ℕ) := if n < 270 then 1995 else if n < 280 then 2350 else 2850

def comparison (n h : ℕ) :=
  let j := width n
  if h ≤ n/2+1 then
    decide (12*(1+lowBound n+evenAllowance n h) + 8*n + allowance n +
      2*pairCount (j+2-h) + 10*(2*(j+1-h)-1) ≤
      12*(n+(n-1)/4) + 2*pairCount (n-1-h))
  else true

def heightsAt (n : ℕ) : ℕ → Bool
  | 0 => true
  | i+1 => comparison n (UnequalGap.floorHeight n+i) && heightsAt n i

def atBoard (n : ℕ) :=
  decide (UnequalGap.weightSum (fee n) ((n-1)/2) ≤ allowance n) && heightsAt n 32

def boards (a : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => atBoard (a+j) && boards a j

theorem boards_sound {a : ℕ} (hs : boards a j = true) (hl : a ≤ n) (hu : n < a+j) :
    atBoard n = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [boards,Bool.and_eq_true] at hs
    rcases eq_or_lt_of_le (show n ≤ a+j by omega) with e|e
    · subst n
      exact hs.1
    exact ih hs.2 e

theorem heights_sound (hs : heightsAt n j = true) (low : UnequalGap.floorHeight n ≤ h)
    (high : h < UnequalGap.floorHeight n+j) : comparison n h = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [heightsAt,Bool.and_eq_true] at hs
    rcases eq_or_lt_of_le (show h ≤ UnequalGap.floorHeight n+j by omega) with e|e
    · subst h
      exact hs.1
    exact ih hs.2 e

section
set_option maxRecDepth 5000
set_option maxHeartbeats 1800000

theorem check260 : boards 260 5 = true := by decide +kernel
theorem check265 : boards 265 5 = true := by decide +kernel
theorem check270 : boards 270 5 = true := by decide +kernel
theorem check275 : boards 275 5 = true := by decide +kernel
theorem check280 : boards 280 5 = true := by decide +kernel
theorem check285 : boards 285 5 = true := by decide +kernel
theorem check290 : boards 290 5 = true := by decide +kernel
theorem check295 : boards 295 5 = true := by decide +kernel

end

theorem checked (hn : 260 ≤ n) (hu : n ≤ 299) :
    UnequalGap.weightSum (fee n) ((n-1)/2) ≤ allowance n ∧ heightsAt n 32 = true := by
  have test : atBoard n = true := by
    by_cases h1 : n < 265
    · exact boards_sound check260 hn h1
    by_cases h2 : n < 270
    · exact boards_sound check265 (by omega) h2
    by_cases h3 : n < 275
    · exact boards_sound check270 (by omega) h3
    by_cases h4 : n < 280
    · exact boards_sound check275 (by omega) h4
    by_cases h5 : n < 285
    · exact boards_sound check280 (by omega) h5
    by_cases h6 : n < 290
    · exact boards_sound check285 (by omega) h6
    by_cases h7 : n < 295
    · exact boards_sound check290 (by omega) h7
    exact boards_sound check295 (by omega) (by omega)
  rw [atBoard,Bool.and_eq_true] at test
  exact ⟨of_decide_eq_true test.1,test.2⟩

theorem charged (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (hl : minimum n ≤ (c-1).toNat)
    (start : (c-1).toNat < p + difference n) :
    12*F.card + 2*(n-1-B.card).choose 2 + 10*(openings F n c).card ≤
      12*((n-1).choose 2 + 1 + (avoidRows F c).card + (avoids (regular F) c).card) +
        8*n + allowance n := by
  have cut := UnequalStrip.frame_cut w f
    (by unfold difference at start; unfold minimum at hl; omega) (by omega)
  have sum := sum_le_sum (s := Icc 1 n) (fun d hd => grid_rate w cut tall hl start hd)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,
    ← steps_count (w.inside.sub (through_sub F c)),← sum_filter] at sum
  have upper : (∑ d ∈ (Icc 1 n).filter (fun d => d ≤ (n-1)/2), fee n d) ≤ allowance n := by
    have h := (checked hn hu).1
    rw [UnequalGap.prefix_eq] at h
    refine le_trans ?_ h
    apply sum_le_sum_of_subset
    intro d hd
    obtain ⟨hd,ht⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1,ht⟩
  have apart : (∑ d ∈ Icc 1 n, (spent F n c d).card) ≤
      (covered (poolRows F n c) c \ openings F n c).card := by
    apply count_disjoint
    · intro d _ i hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_tokens.mp hm).1,hn⟩
    intro d _ e _ i hi hj
    exact (mem_tokens.mp (mem_sdiff.mp hi).1).2.symm.trans (mem_tokens.mp (mem_sdiff.mp hj).1).2
  have rates := OpeningCharge.total_rate n
  have trap := OpeningCharge.trapped_cost w.good w.inside w.point
  have loose := loose_pay w.good w.inside c
  have all := card_sdiff_add_card_eq_card (openings_sub F n c)
  rw [links_card w.point,card_board] at all
  have diff := card_sdiff_add_card_eq_card (sdiff_subset_sdiff
    (covered_sub c (w.inside.sub ((pool_sub F n c).trans (through_sub F c))))
    (Subset.rfl : openings F n c ⊆ openings F n c))
  have rows := card_sdiff_add_card_eq_card
    (show locked F n c ⊆ crooked (through F c) from filter_subset ..)
  have hr := PairRay.rooted w.good w.inside w.point w.misses
  have hs := root_split F c
  have hd := partition w r hk
  omega

/-- The complementary range to the direct start-count estimate. -/
theorem late (w : Witness F n c B) (f : UnequalOpenings.Frame F n c H K p b)
    (r : Second F c u Y) (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (hl : minimum n ≤ (c-1).toNat)
    (start : (c-1).toNat < p + difference n) : F.card ≤ szabo n := by
  by_cases large : lowBound n < (avoidRows F c).card
  · exact UnequalGap.large_graph w r hk (by omega) hu tall large
  by_contra! big
  have cap : B.card ≤ n/2+1 := by have := HeightConclusion.height w big; omega
  have side : (n:ℤ)-c ≤ width n := by
    have := mem_board.mp w.point
    unfold width
    omega
  have ho : (avoids (ordinary F) c).card ≤ pairCount (width n + 2 - B.card) := by
    refine interval_count (a := c+1) (b := n) (fun _ hs => ordinary_line hs) ?_ ?_
      (by omega)
    · intro S hs
      exact w.lower S (mem_avoids.mpr ⟨ordinary_sub _ _ hs,(mem_avoids.mp hs).2⟩)
    intro S hs x hx
    have := (f.bounds _ hs).1
    have := lo_le hx
    exact mem_Icc.mpr ⟨by omega,(mem_board.mp (w.inside (ordinary_sub _ _ hs) hx)).2⟩
  have hv := directed w (by omega)
  have hp := charged w f r hk hn hu tall hl start
  have hm := f.openings w
  have room := f.room w
  have check := heights_sound (h := B.card) (checked hn hu).2
    (by unfold UnequalGap.floorHeight; omega) (by unfold UnequalGap.floorHeight; omega)
  simp only [comparison,ite_eq_left cap] at check
  have ht := of_decide_eq_true check
  rw [pair_eq (n-1-B.card)] at ht
  have hbase := base_decomp w.point
  rw [links_card w.point,card_board] at hbase
  unfold szabo at big
  omega

theorem right_bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (right : ReserveGrid.Right F c) (left : (n:ℤ) ≤ 5*(c-1)) : F.card ≤ szabo n := by
  by_cases ne : (avoids (ordinary F) c).Nonempty
  · obtain ⟨H,K,p,b,f⟩ := UnequalOpenings.choose w ne (UnequalCentre.ordinary_right right)
    by_cases small : p + difference n ≤ (c-1).toNat
    · exact UnequalSmallStart.bound w f r hk hn hu tall small
    exact late w f r hk hn hu tall (by unfold minimum; omega) (by omega)
  exact UnequalCentre.no_ordinary w r hk (by omega) hu tall ne

/-- The middle three fifths of the board, for every height at least
two fifths of n, both graph regimes and both orientations. -/
theorem bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 260 ≤ n) (hu : n ≤ 299) (tall : 2*n ≤ 5*B.card)
    (left : (n:ℤ) ≤ 5*(c-1)) (right : (n:ℤ) ≤ 5*((n:ℤ)-c)) : F.card ≤ szabo n := by
  rcases ReserveGrid.orientation w.good n c with h|h
  · exact right_bound w r hk hn hu tall h left
  have h' := right_bound (UnequalCentre.reverse_witness w) (UnequalCentre.reverse_second r n)
    (by simpa using hk) hn hu (by simpa using tall) h (by unfold mirror; omega)
  rwa [reflect_card] at h'

end
end Conjectures.Erdos272.Middle.UnequalSlope
