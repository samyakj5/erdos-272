module

public import LeanNext.UnequalHigh
public import LeanNext.HeightConclusion

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and the two larger
branches of Lemma lem:pairs-graph. The ordinary interval avoiding the
centre whose nearer endpoint is farthest from the centre forces a span
on every progression through the centre. We count this span on all grids
and charge the ordinary intervals against the same endpoint budget. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.UnequalGap
open Finset WorstPoint CoverGraph UnequalHigh
open scoped BigOperators Classical
noncomputable section

variable {F G : Family} {B Y S : Block} {n d h j L R p : ℕ} {c u x y : ℤ}

/-- Equal bins on one grid determine a point, even when the origin of
the bins is not on that grid. -/
theorem bin_inj {a b i k t : ℤ} (hd : 0 < d)
    (ha : a = pix c d i) (hb : b = pix c d k) (la : t ≤ a) (lb : t ≤ b)
    (he : (a-t).toNat/d = (b-t).toNat/d) : a = b := by
  have ua := Nat.lt_div_mul_add (a := (a-t).toNat) hd
  have ub := Nat.lt_div_mul_add (a := (b-t).toNat) hd
  have da := Nat.div_mul_le_self (a-t).toNat d
  have db := Nat.div_mul_le_self (b-t).toNat d
  rw [he] at ua da
  have small : a < b + (d : ℤ) ∧ b < a + (d : ℤ) := by omega
  unfold pix at ha hb
  rcases lt_trichotomy i k with il|ie|ig
  · have m := mul_le_mul_of_nonneg_left (show i + 1 ≤ k by omega)
      (show (0 : ℤ) ≤ d by omega)
    rw [mul_add,mul_one] at m
    omega
  · rw [ie] at ha
    omega
  have m := mul_le_mul_of_nonneg_left (show k + 1 ≤ i by omega)
    (show (0 : ℤ) ≤ d by omega)
  rw [mul_add,mul_one] at m
  omega

theorem rectangle (hb : Inside n G) (hc : Star G c) (line : ∀ S ∈ G, Line S d)
    (span : ∀ S ∈ G, lo S ≤ x ∧ y ≤ hi S) (hl : x-1 ≤ (L : ℤ))
    (hr : (n : ℤ)-y ≤ R) : G.card ≤ (L/d+1)*(R/d+1) := by
  let A := range (L/d+1) ×ˢ range (R/d+1)
  have count : G.card ≤ A.card := by
    apply count_inj (fun S => ((lo S-1).toNat/d, (hi S-y).toNat/d))
    · intro S hs
      have up := (mem_board.mp (hb hs (hi_mem (line S hs).ne))).2
      have bound := span S hs
      exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (by omega))),mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (by omega)))⟩
    intro S hs T ht eq
    have s := line S hs
    have t := line T ht
    apply s.ext t
    · exact bin_inj s.pos (s.pix_lo (hc hs)).symm (t.pix_lo (hc ht)).symm
        (mem_board.mp (hb hs (lo_mem s.ne))).1 (mem_board.mp (hb ht (lo_mem t.ne))).1
        (congrArg Prod.fst eq)
    exact bin_inj s.pos (s.pix_hi (hc hs)).symm (t.pix_hi (hc ht)).symm
      (span S hs).2 (span T ht).2 (congrArg Prod.snd eq)
  simpa only [A,card_product,card_range] using count

def weight (q : ℕ) := 10000/q + 1
def weightSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => weightSum f j + f (j+1)

theorem prefix_eq (f : ℕ → ℕ) (j : ℕ) : weightSum f j = ∑ i ∈ Icc 1 j, f i := by
  induction j with
  | zero => simp [weightSum]
  | succ j ih => rw [sum_Icc_succ_top (by omega),weightSum,ih]

section
set_option maxRecDepth 4000

theorem squares : weightSum (fun d => weight (d*d)) 99 ≤ 16666 := by decide +kernel
theorem harmonic : weightSum weight 99 ≤ 53000 := by decide +kernel

end

theorem scaled {a b q : ℕ} (hq : 0 < q) (h : a*q ≤ b) :
    10000*a ≤ weight q * b := by
  have hu : 10000 ≤ weight q * q := by
    rw [weight,add_mul,one_mul]
    exact (Nat.lt_div_mul_add hq).le
  calc
    _ ≤ weight q * q * a := Nat.mul_le_mul_right a hu
    _ = weight q * (a*q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem product_bound (L R d : ℕ) (hd : 0 < d) :
    10000*((L/d+1)*(R/d+1)) ≤
      weight (d*d)*(L*R) + weight d*(L+R) + 10000 := by
  have l := Nat.div_mul_le_self L d
  have r := Nat.div_mul_le_self R d
  have a := scaled (Nat.mul_pos hd hd)
    (show (L/d)*(R/d)*(d*d) ≤ L*R by
      rw [mul_mul_mul_comm]
      exact Nat.mul_le_mul l r)
  have b := scaled hd (show (L/d+R/d)*d ≤ L+R by rw [add_mul]; exact Nat.add_le_add l r)
  nlinarith only [a,b]

theorem all_rectangles (hn : 220 ≤ n) (len : L+R ≤ n) :
    3*(∑ d ∈ Icc 1 99, (L/d+1)*(R/d+1)) ≤ 5*(L*R)+18*n := by
  have h := sum_le_sum (s := Icc 1 99)
    (fun d hd => product_bound L R d (mem_Icc.mp hd).1)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← sum_mul,← sum_mul,
    sum_const,smul_eq_mul,Nat.card_Icc] at h
  have a := Nat.mul_le_mul_right (L*R) squares
  have b := Nat.mul_le_mul harmonic len
  rw [prefix_eq] at a b
  omega

def longRoot (F : Family) (c : ℤ) := (regular (through F c)).filter fun S => 4 ≤ S.card

theorem root_area (w : Witness F n c B) (hn : 220 ≤ n) (hu : n ≤ 299)
    (span : ∀ S ∈ longRoot F c, lo S ≤ x ∧ y ≤ hi S)
    (hl : x-1 ≤ (L : ℤ)) (hr : (n : ℤ)-y ≤ R) (len : L+R ≤ n) :
    3*(longRoot F c).card ≤ 5*(L*R)+18*n := by
  let G := longRoot F c
  have sub : G ⊆ regular (through F c) := filter_subset ..
  have st : G ⊆ through F c := sub.trans (regular_sub _)
  have sf := st.trans (through_sub F c)
  have a : G.card ≤ ∑ d ∈ Icc 1 99, (byStep G d).card := by
    apply count_cover (byStep G)
    intro S hs
    have size : 4 ≤ S.card := (mem_filter.mp hs).2
    have line := (mem_regular.mp (sub hs)).2.1.line
    have width := (line.bounds (w.inside (sf hs))).2.2
    have := Nat.mul_le_mul_right (step S) (show 3 ≤ S.card-1 by omega)
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,by omega⟩,mem_byStep.mpr ⟨hs,rfl⟩⟩
  have b (d : ℕ) (_hd : d ∈ Icc 1 99) : (byStep G d).card ≤ (L/d+1)*(R/d+1) := by
    have cut := byStep_sub G d
    refine rectangle (w.inside.sub (cut.trans sf)) (c := c) ?_
      (fun _ hs => byStep_line sub hs) (fun S hs => span S (cut hs)) hl hr
    exact fun _ hs => star_through F c (st (cut hs))
  exact (Nat.mul_le_mul_left 3 (a.trans (sum_le_sum b))).trans (all_rectangles hn len)

/-- Compress each interval [a,b] to a pair [a,b+2-h]. Pairs with both
points beyond the last possible start are omitted. -/
theorem near_count (a b : Block → ℤ)
    (sides : ∀ S ∈ G, 1 ≤ a S ∧ a S ≤ p ∧ b S ≤ (R : ℤ)+p ∧ a S + h ≤ b S + 1)
    (unique : ∀ S ∈ G, ∀ T ∈ G, a S = a T → b S = b T → S = T) (room : h ≤ R+1) :
    2*G.card + 2*p*h ≤ p*(2*R+p+3) := by
  let m := R+2-h
  have hm : m+h = R+2 := by unfold m; omega
  let A := Icc 1 ((m : ℤ)+p)
  let D := Icc ((p : ℤ)+1) ((m : ℤ)+p)
  have sub : D ⊆ A := by
    intro i hi
    have := mem_Icc.mp hi
    exact mem_Icc.mpr (by omega)
  have bound : G.card ≤ (pairs A \ pairs D).card := by
    apply count_inj (fun S => (a S,b S+2-(h : ℤ)))
    · intro S hs
      have := sides S hs
      simp only [mem_sdiff,mem_pairs,A,D,mem_Icc]
      omega
    intro S hs T ht eq
    have h1 := congrArg Prod.fst eq
    have h2 := congrArg Prod.snd eq
    dsimp only at h1 h2
    exact unique S hs T ht h1 (by omega)
  have cardA : A.card = m+p := by unfold A; rw [Int.card_Icc]; omega
  have cardD : D.card = m := by unfold D; rw [Int.card_Icc]; omega
  have e := card_sdiff_add_card_eq_card (pairs_mono sub)
  have f := pairs_card A
  have g := pairs_card D
  rw [cardA] at f
  rw [cardD] at g
  nlinarith only [bound,e,f,g,congrArg (fun t => p*t) hm]

theorem basic_square (a b : ℕ) : 2*a*b ≤ a*a+b*b := by
  rcases le_total a b with ab|ba
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ab
    nlinarith only [Nat.zero_le (t*t)]
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le ba
  nlinarith only [Nat.zero_le (t*t)]

/-- With s=L+p fixed the cost as a function of p is convex. Compare
the first endpoint using 4sR ≤ (s+R)² and the second by completing a square. -/
theorem trade {a o : ℕ} (hn : 220 ≤ n) (tall : 2*n ≤ 5*h) (len : L+p+R+1 = n)
    (area : 3*a ≤ 5*(L*R)+18*n) (intervals : 2*o+2*p*h ≤ p*(2*R+p+3)) :
    19*a + 40*o ≤ 8*(n-1)*(n-1) + 114*n := by
  rw [show n-1 = L+p+R by omega]
  by_cases low : 25*R+60*p+180 ≤ 120*h
  · have h₁ := Nat.mul_le_mul_left p low
    have h₂ := basic_square (L+p) R
    nlinarith only [area,intervals,h₁,h₂,Nat.zero_le ((L+p)*R)]
  have h₁ := Nat.mul_le_mul_left L (le_of_not_ge low)
  have h₂ := Nat.mul_le_mul_left (L+p) (show
    4*(2*(L+p+R)+3) ≤ 5*(L+p+R)+8*h by omega)
  have h₃ := basic_square (8*(L+p)) (5*(L+p+R))
  nlinarith only [area,intervals,h₁,h₂,h₃,Nat.zero_le ((L+p+R)*(L+p+R))]

theorem placement (w : Witness F n c B) (hn : 220 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) :
    19*(longRoot F c).card + 40*(avoids (ordinary F) c).card ≤
      8*(n-1)*(n-1) + 114*n := by
  let G := avoids (ordinary F) c
  have sub : G ⊆ F := (avoids_sub _ _).trans (step_sub Subset.rfl 1)
  have line (S : Block) (hs : S ∈ G) : Line S 1 :=
    byStep_line (F := F) Subset.rfl (avoids_sub _ _ hs)
  have width (S : Block) (hs : S ∈ G) : lo S + B.card ≤ hi S + 1 := by
    have sz := w.lower S (mem_avoids.mpr ⟨sub hs,(mem_avoids.mp hs).2⟩)
    have hw := (line S hs).width
    rw [Nat.cast_one,mul_one] at hw
    omega
  have side (S : Block) (hs : S ∈ G) : hi S < c ∨ c < lo S := by
    have h := (mem_avoids.mp hs).2
    rw [(line S hs).interval,mem_Icc] at h
    omega
  have roots (S : Block) (hs : S ∈ longRoot F c) : S ∈ F ∧ c ∈ S :=
    mem_through.mp (regular_sub _ (mem_filter.mp hs).1)
  have hc := mem_board.mp w.point
  by_cases ne : G.Nonempty
  · by_cases left : ∃ T ∈ G, hi T < c
    · obtain ⟨T,ht,first⟩ := exists_min_image G hi ne
      have lt : hi T < c := by
        obtain ⟨S,hs,h⟩ := left
        exact (first S hs).trans_lt h
      have bot := (mem_board.mp (w.inside (sub ht) (lo_mem (line T ht).ne))).1
      have room := width T ht
      let L := ((n : ℤ)-c).toNat
      let p := (c-hi T).toNat
      let R := (hi T-1).toNat
      have len : L+p+R+1 = n := by unfold L p R; omega
      refine trade hn tall len ?_ ?_
      · rw [mul_comm L R]
        refine root_area w hn hu (x := hi T) (y := c) ?_ (by unfold R; omega)
          (by unfold L; omega) (by omega)
        intro S hs
        obtain ⟨x,hx,hx'⟩ := w.good.hits (sub ht) (roots S hs).1 (line T ht).ne
        exact ⟨(lo_le hx').trans (le_hi hx),le_hi (roots S hs).2⟩
      refine near_count (G := G) (fun S => c-hi S) (fun S => c-lo S) ?_ ?_
        (by unfold R; omega)
      · intro S hs
        have hi := first S hs
        have lo := (mem_board.mp (w.inside (sub hs) (lo_mem (line S hs).ne))).1
        obtain ⟨x,hx,hx'⟩ := w.good.hits (sub ht) (sub hs) (line T ht).ne
        have meet := (lo_le hx').trans (le_hi hx)
        have dir := side S hs
        have size := width S hs
        unfold R p
        omega
      intro S hs U hU a b
      exact (line S hs).ext (line U hU) (by omega) (by omega)
    obtain ⟨T,ht,last⟩ := exists_max_image G lo ne
    have gt (S : Block) (hs : S ∈ G) : c < lo S :=
      (side S hs).resolve_left (fun h => left ⟨S,hs,h⟩)
    have gtT := gt T ht
    have top := (mem_board.mp (w.inside (sub ht) (hi_mem (line T ht).ne))).2
    have room := width T ht
    let L := (c-1).toNat
    let p := (lo T-c).toNat
    let R := ((n : ℤ)-lo T).toNat
    have len : L+p+R+1 = n := by unfold L p R; omega
    refine trade hn tall len ?_ ?_
    · refine root_area w hn hu (x := c) (y := lo T) ?_ (by unfold L; omega)
        (by unfold R; omega) (by omega)
      intro S hs
      obtain ⟨x,hx,hx'⟩ := w.good.hits (sub ht) (roots S hs).1 (line T ht).ne
      exact ⟨lo_le (roots S hs).2,(lo_le hx).trans (le_hi hx')⟩
    refine near_count (G := G) (fun S => lo S-c) (fun S => hi S-c) ?_ ?_
      (by unfold R; omega)
    · intro S hs
      have hi := (mem_board.mp (w.inside (sub hs) (hi_mem (line S hs).ne))).2
      have lo := last S hs
      have dir := gt S hs
      have size := width S hs
      unfold R p
      omega
    intro S hs U hU a b
    exact (line S hs).ext (line U hU) (by omega) (by omega)
  let L := (c-1).toNat
  let R := ((n : ℤ)-c).toNat
  have len : L+0+R+1 = n := by unfold L R; omega
  refine trade hn tall len ?_ ?_
  · refine root_area w hn hu (x := c) (y := c) ?_ (by unfold L; omega)
      (by unfold R; omega) (by omega)
    intro S hs
    exact ⟨lo_le (roots S hs).2,le_hi (roots S hs).2⟩
  have e : avoids (ordinary F) c = ∅ := not_nonempty_iff_eq_empty.mp ne
  simp [e]

def floorHeight (n : ℕ) := (2*n+4)/5

theorem avoider_bound (w : Witness F n c B) (hn : 220 ≤ n) (tall : 2*n ≤ 5*B.card) :
    (avoids (regular F) c).card ≤
      (avoids (ordinary F) c).card + evenAllowance n (floorHeight n) := by
  have lower : 2 ≤ floorHeight n := by unfold floorHeight; omega
  have lim : (longProgressions F (floorHeight n) 2).card ≤ evenAllowance n (floorHeight n) := by
    have := step_capacity w lower (show 0 < 2 by decide)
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
  have height : floorHeight n ≤ S.card := by unfold floorHeight; omega
  exact .inr (mem_filter.mpr ⟨mem_byStep.mpr ⟨hr,eq⟩,height⟩)

theorem regular_bound (w : Witness F n c B) (hn : 220 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) :
    19*(regular (through F c)).card + 40*(avoids (regular F) c).card ≤
      8*(n-1)*(n-1) + 114*n + 40*evenAllowance n (floorHeight n) +
      19*(smallProgressions F 4).card := by
  have hs : (regular (through F c)).card ≤ (smallProgressions F 4).card +
      (longRoot F c).card := by
    apply count_union
    intro S hS
    rcases lt_or_ge S.card 4 with h|h
    · obtain ⟨hf,hap,h3⟩ := mem_regular.mp hS
      exact .inl (mem_filter.mpr ⟨mem_regular.mpr ⟨through_sub F c hf,hap,h3⟩,h⟩)
    exact .inr (mem_filter.mpr ⟨hS,h⟩)
  have hp := placement w hn hu tall
  have hv := avoider_bound w hn tall
  omega

def graphCost (n : ℕ) :=
  max (40*middleBound n + 20*edgeLimit n) (40*lastBound n + 20*(n/2+1))

theorem graph_bound (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (high : 5 ≤ B.card) (cap : B.card ≤ n/2+1)
    (hn : 92 ≤ n) (hu : n ≤ 299) (large : lowBound n < (avoidRows F c).card) :
    40*(avoidRows F c).card + 20*((triples F).card+(smallProgressions F 4).card) ≤
      graphCost n := by
  unfold graphCost
  by_cases last : middleBound n < (avoidRows F c).card
  · have g := graph w r hk (by omega)
    have h := CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w high) (by omega)
    have hedges := g.matching_card (h.2 last).1 (avoider_cover w w.misses)
    have ht := (UnequalEnd.all_triples w (by omega) g).trans (hedges.trans cap)
    refine le_trans ?_ (le_max_right _ _)
    exact Nat.add_le_add (Nat.mul_le_mul_left _ h.1) (Nat.mul_le_mul_left _ ht)
  have rates := at_size hn hu
  rw [atSize,Bool.and_eq_true,Bool.and_eq_true] at rates
  have ht := edge_bound w r hk high large rates.1.1
  refine le_trans ?_ (le_max_left _ _)
  omega

def actualCost (n : ℕ) :=
  40 + graphCost n + 20*exceptional n + 125*n +
    8*(n-1)*(n-1) + 40*evenAllowance n (floorHeight n)

def test (n : ℕ) := decide (actualCost n ≤ 40*(n+(n-1)/4) + 20*pairCount (n-1))

def sweep : ℕ → Bool
  | 0 => true
  | j+1 => test (220+j) && sweep j

theorem sweep_sound (hs : sweep j = true) (hl : 220 ≤ n) (hu : n < 220+j) :
    test n = true := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [sweep,Bool.and_eq_true] at hs
    rcases eq_or_lt_of_le (show n ≤ 220+j by omega) with e|e
    · subst n
      exact hs.1
    exact ih hs.2 e

set_option maxRecDepth 5000 in
theorem checked : sweep 80 = true := by decide +kernel

/-- The two larger graph cases, uniformly in the centre and in the
counts of ordinary and nonordinary regular avoiders. -/
theorem large_graph (w : Witness F n c B) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 220 ≤ n) (hu : n ≤ 299)
    (tall : 2*n ≤ 5*B.card) (large : lowBound n < (avoidRows F c).card) :
    F.card ≤ szabo n := by
  by_contra! big
  have cap := HeightConclusion.height w big
  have g := graph_bound w r hk (by omega) (by omega) (by omega) hu large
  have hp := pure_root (w.inside.sub (through_sub F c)) (star_through F c)
  have hr := ProtectedPairs.full_count w.good w.inside w.point
  have he : (ProtectedPairs.singles F c).card ≤ exceptional n :=
    SinglePair.singles_strong w.good w.inside w.point
  have hs := root_split F c
  have hd := partition w r hk
  have ha := regular_bound w hn hu tall
  have h := sweep_sound checked hn (by omega)
  unfold test at h
  have ht := of_decide_eq_true h
  rw [pair_eq] at ht
  unfold actualCost at ht
  have hb := base_decomp w.point
  rw [links_card w.point,card_board] at hb
  unfold szabo at big
  omega

end
end Conjectures.Erdos272.Middle.UnequalGap
