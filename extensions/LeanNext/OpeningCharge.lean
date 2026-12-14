module

public import LeanNext.UnequalHigh
public import Conjectures.Erdos272.PairRayGatePay

/-! paper/tex/pairs.tex, eq:pairs-p, the reservation Q in the proof of
lem:pairs-ordinary, and the first charge in eq:pairs-two of
prop:pairs-long. We give a weighted version of the reservation argument.
On a grid crossing the cut the primitive-pair count has enough slack
for the ratio 11:10 after deducting all actual open interval endpoints. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.OpeningCharge
open Finset WorstPoint CoverGraph GatePay
open scoped BigOperators Classical
noncomputable section

variable {F A : Family} {B Y : Block} {n d l r q : ℕ} {c a u : ℤ} {V Q : Pool}

/-! ### An overlap correction to the primitive-pair sieve -/

private def selected (l r t : ℕ) : Pool :=
  if t = 3 then pairs (mults l r 3) \ pairs (mults l r 2)
  else pairs (mults l r t)

private theorem six_count (l r : ℕ) :
    (l+r)/6 - 1 ≤ (mults l r 6).card := by
  have h : (marks (l/6) (r/6)).card ≤ (mults l r 6).card := by
    apply count_inj (fun x : ℤ => 6*x)
    · intro x hx
      rw [mem_marks] at hx
      exact mem_filter.mpr ⟨mem_marks.mpr (by omega),⟨x,by norm_num⟩⟩
    · intro x _ y _ eq
      omega
  rw [marks_card] at h
  omega

private theorem overlap (l r : ℕ) :
    (selected l r 3).card + ((l+r)/6 - 1).choose 2 ≤ (pairs (mults l r 3)).card := by
  have sub (t : ℕ) (div : t ∣ 6) : pairs (mults l r 6) ⊆ pairs (mults l r t) := by
    intro p hp
    obtain ⟨x,y,z⟩ := mem_pairs.mp hp
    have h := Int.natCast_dvd_natCast.mpr div
    exact mem_pairs.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp x).1,dvd_trans h (mem_filter.mp x).2⟩,
      mem_filter.mpr ⟨(mem_filter.mp y).1,dvd_trans h (mem_filter.mp y).2⟩,z⟩
  have bound : (selected l r 3).card ≤ (pairs (mults l r 3) \ pairs (mults l r 6)).card := by
    rw [selected,ite_eq_left rfl]
    exact card_le_card (sdiff_subset_sdiff Subset.rfl (sub 2 (by decide)))
  have save := Nat.choose_le_choose 2 (six_count l r)
  have h := card_sdiff_add_card_eq_card (sub 3 (by decide))
  rw [card_pairs (mults l r 6)] at h
  omega

/-- A pair in the intersection of the 2- and 3-sieves can be counted
at step 2. There are at least choose(floor((l+r)/6)−1,2) such pairs. -/
theorem corrected_cover (l r : ℕ) :
    (l+r).choose 2 + ((l+r)/6 - 1).choose 2 ≤ (prim l r).card +
      ∑ t ∈ sieve (l+r), (pairs (mults l r t)).card := by
  by_cases hw : 3 ≤ l+r
  · have three : 3 ∈ sieve (l+r) := prime_sieve (by decide) hw
    let D := (pairs (marks l r)).filter fun p => ¬ Int.gcd p.1 p.2 = 1
    have parts : (prim l r).card + D.card = (l+r).choose 2 := by
      rw [← marks_card l r,← card_pairs]
      exact card_filter_add_card_filter_not _
    have bound : D.card ≤ ∑ t ∈ sieve (l+r), (selected l r t).card := by
      apply count_cover
      intro p hp
      obtain ⟨hp,hne⟩ := mem_filter.mp hp
      obtain ⟨hx,hy,hlt⟩ := mem_pairs.mp hp
      obtain ⟨t,prime,div⟩ := Nat.exists_prime_and_dvd hne
      rw [Int.gcd_eq_natAbs_gcd_natAbs] at div
      have dx := dvd_trans div (Nat.gcd_dvd_left _ _)
      have dy := dvd_trans div (Nat.gcd_dvd_right _ _)
      have b := marks_bounds hx
      have ht := prime_sieve prime ((Nat.le_of_dvd b.1 dx).trans b.2)
      have mem : p ∈ pairs (mults l r t) := mem_pairs.mpr
        ⟨mem_filter.mpr ⟨hx,Int.natCast_dvd.mpr dx⟩,
          mem_filter.mpr ⟨hy,Int.natCast_dvd.mpr dy⟩,hlt⟩
      by_cases two : p ∈ pairs (mults l r 2)
      · exact ⟨2,prime_sieve (by decide) (by omega),by simpa [selected] using two⟩
      refine ⟨t,ht,?_⟩
      by_cases eq : t = 3
      · subst t
        rw [selected,ite_eq_left rfl]
        exact mem_sdiff.mpr ⟨mem,two⟩
      rw [selected,ite_eq_right eq]
      exact mem
    have sum : (∑ t ∈ sieve (l+r), ((selected l r t).card +
        if t = 3 then ((l+r)/6 - 1).choose 2 else 0)) ≤
        ∑ t ∈ sieve (l+r), (pairs (mults l r t)).card := by
      apply sum_le_sum
      intro t _
      by_cases eq : t = 3
      · subst t
        rw [ite_eq_left rfl]
        exact overlap l r
      rw [ite_eq_right eq,add_zero,selected,ite_eq_right eq]
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left three] at sum
    omega
  rw [show (l+r)/6 - 1 = 0 by omega,show (0 : ℕ).choose 2 = 0 by decide,add_zero]
  exact bad_cover l r

theorem corrected_density (l r : ℕ) :
    27 * (l+r)^2 + 100 * ((l+r)/6 - 1).choose 2 ≤ 100 * ((prim l r).card + 1) := by
  have hs := sq_mass (w := l+r) (fun t => (mults l r t).card) (by
    intro t ht
    have hp := sieve_lb ht
    exact (Nat.le_div_iff_mul_le (by omega : 0 < t)).mp (mults_le' (by omega)))
  have ha : 2 * (∑ t ∈ sieve (l+r), (pairs (mults l r t)).card) +
      (∑ t ∈ sieve (l+r), (mults l r t).card) =
        ∑ t ∈ sieve (l+r), (mults l r t).card ^ 2 := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun t _ => by rw [pairs_card,sq]
  have hc := pairs_card (marks l r)
  rw [card_pairs,marks_card,← sq] at hc
  have hb := corrected_cover l r
  have hd := mults_cover l r
  omega

def fee (w : ℕ) := if w < 4 then 3 else if w < 6 then 5 else 11

private theorem short : ∀ w ∈ range 120,
    11*((w+1)*(w+1)/4) + 10*(∑ t ∈ sieve w, (w/t).choose 2) ≤
      10*(w.choose 2 + (w/6 - 1).choose 2) + 11 + fee w := by
  set_option maxHeartbeats 5000000 in
    set_option maxRecDepth 6000 in decide +kernel

private theorem long {w p : ℕ} (hw : 120 ≤ w)
    (h : 27*w^2 + 100*(w/6 - 1).choose 2 ≤ 100*(p+1)) :
    11*((w+1)*(w+1)/4) ≤ 10*p + 22 := by
  let m := w/6 - 1
  have eq := pairs_card (board m)
  rw [card_pairs,card_board] at eq
  have lo : w ≤ 6*m+11 := by unfold m; omega
  have hi : 6*m ≤ w := by unfold m; omega
  have sqb : w*w ≤ 72*m.choose 2 + 28*w + 121 := by
    nlinarith only [eq,Nat.mul_le_mul lo lo,hi]
  have linear := Nat.mul_le_mul_right w hw
  rw [sq] at h
  rw [show (w+1)*(w+1) = w*w+2*w+1 by ring]
  unfold m at sqb
  omega

/-- A uniform weighted refinement of eq:pairs-p for every width. -/
theorem density (l r : ℕ) :
    11*((l+r+1)*(l+r+1)/4) ≤ 10*(prim l r).card + 11 + fee (l+r) := by
  by_cases wide : 120 ≤ l+r
  · have h := long wide (corrected_density l r)
    have f : fee (l+r) = 11 := by unfold fee; split_ifs <;> omega
    omega
  have h1 := corrected_cover l r
  have h2 : (∑ t ∈ sieve (l+r), (pairs (mults l r t)).card) ≤
      ∑ t ∈ sieve (l+r), ((l+r)/t).choose 2 := by
    apply sum_le_sum
    intro t ht
    rw [card_pairs]
    exact Nat.choose_le_choose 2 (mults_le' (by have := sieve_lb ht; omega))
  have h3 := short (l+r) (mem_range.mpr (by omega))
  omega

/-! ### Actual intervals crossing the cut -/

/-- The missing cells include the missing primitive pairs and one
additional cell (q,q+1). Keep this slack before applying density. -/
theorem gain (h : AcrossGrid V l r q)
    (cross : ∀ i ∈ Q, 0 < i.1 ∧ i.1 ≤ q ∧ (q:ℤ) < i.2)
    (skip : ((q:ℤ),(q:ℤ)+1) ∉ Q) :
    11*V.card ≤ 10*(bills V l r \ Q).card + fee (l+r) := by
  let P := bills V l r \ Q
  let X := prim l r \ P
  let z : Pair := (q,(q:ℤ)+1)
  have hz : z ∉ V := by
    intro hz
    have := h.long _ hz
    dsimp [z] at this
    omega
  have miss (i : Pair) (hi : i ∈ X) : i ∈ crossBox l r q \ V ∧ i ≠ z := by
    obtain ⟨him,hout⟩ := mem_sdiff.mp hi
    by_cases hb : i ∈ bills V l r
    · have hin : i ∈ Q := by
        by_contra hn
        exact hout (mem_sdiff.mpr ⟨hb,hn⟩)
      obtain ⟨h1,h2,h3⟩ := cross _ hin
      have hm := mem_marks.mp (mem_prim.mp him).2.1
      have outside : i ∉ V := by
        intro hv
        have := mem_box.mp (h.cells hv)
        omega
      exact ⟨mem_sdiff.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩,outside⟩,
        fun he => skip (show z ∈ Q from he ▸ hin)⟩
    obtain ⟨hm,hn⟩ := h.absent (mem_sdiff.mpr ⟨him,hb⟩)
    exact ⟨hm,fun he => by rw [he] at hn; dsimp [z] at hn; omega⟩
  have h0 := h.card_lt
  have hz' : z ∈ crossBox l r q \ V := mem_sdiff.mpr
    ⟨mem_product.mpr ⟨mem_Icc.mpr (by dsimp [z]; omega),mem_Icc.mpr (by dsimp [z]; omega)⟩,hz⟩
  have hx : z ∉ X := fun he => (miss _ he).2 rfl
  have hw := card_le_card (insert_subset hz' (show X ⊆ crossBox l r q \ V from
    fun _ he => (miss _ he).1))
  rw [card_insert_of_notMem hx] at hw
  have h1 := card_sdiff_add_card_eq_card h.cells_sub
  have h2 : X.card + P.card = (prim l r).card :=
    card_sdiff_add_card_eq_card ((sdiff_subset ..).trans (filter_subset ..))
  have h3 : (crossBox l r q).card ≤ (l+r+1)*(l+r+1)/4 := by
    rw [crossBox,card_product,Int.card_Icc,Int.card_Icc]
    rw [show ((q:ℤ)+1- -↑l).toNat = l+q+1 by omega,
        show ((r:ℤ)+1-(↑q+1)).toNat = r-q by omega]
    have bound := product_bound (l+q+1) (r-q)
    rw [show l+q+1+(r-q)=l+r+1 by omega] at bound
    exact bound
  have h4 := density l r
  change 11*V.card ≤ 10*P.card + fee (l+r)
  omega

def rate (n d : ℕ) := 3*ReserveGrid.room n 2 d + 2*ReserveGrid.room n 4 d +
  6*ReserveGrid.room n 6 d

theorem total_rate (n : ℕ) : (∑ d ∈ Icc 1 n, rate n d) ≤ 3*(n-1) := by
  unfold rate
  simp only [sum_add_distrib,← mul_sum]
  have r2 := ReserveGrid.room_total n (by decide : 0 < 2)
  have r4 := ReserveGrid.room_total n (by decide : 0 < 4)
  have r6 := ReserveGrid.room_total n (by decide : 0 < 6)
  omega

private theorem fee_le (hg : Grid V l r) (hn : (l+r)*d < n) : fee (l+r) ≤ rate n d := by
  have hr : ∀ k ≤ l+r, ReserveGrid.room n k d = 1 := fun k hk =>
    ite_eq_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) hn)
  have h2 := hr 2 (ReserveGrid.grid_long hg)
  unfold fee rate
  split
  · omega
  have h4 := hr 4 (by omega)
  split
  · omega
  have h6 := hr 6 (by omega)
  omega

/-- A grid of rooted rows only receives credit for pairs outside Q. -/
theorem slice (cut : Cut F n c a) (hf : Good F) (hb : Inside n F)
    (hs : Slice A c d) (sub : A ⊆ through F c) (hd : 0 < d) :
    11*A.card ≤ 10*(tokens A c d \ openings F n c).card + rate n d := by
  by_cases ha : A.Nonempty
  · obtain ⟨l,r,hg⟩ := hs.grid ha
    obtain ⟨q,hq,hq'⟩ := cut_index hd cut.pos
    let V := cells A c d
    have hx : AcrossGrid V l r q := by
      refine ⟨hg,?_⟩
      intro i hi
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hi
      apply (pix_lt (c := c) hd).mp
      rw [(hs.line hS).pix_hi (hs.star hS)]
      exact hq.trans_lt (cut.reaches _ (sub hS))
    let Q := (bills V l r).filter fun i => expandPair c d i ∈ openings F n c
    have cross : ∀ i ∈ Q, 0 < i.1 ∧ i.1 ≤ q ∧ (q:ℤ) < i.2 := by
      intro i hi
      have hm := (mem_filter.mp hi).2
      obtain ⟨h1,h2⟩ := cut.across _ hm
      have h3 := open_start hm
      change pix c d i.1 ≤ a at h1
      change a < pix c d i.2 at h2
      change c < pix c d i.1 at h3
      have h4 := (pix_lt (c := c) hd).mp (h1.trans_lt hq')
      have h5 := (pix_lt (c := c) hd).mp (hq.trans_lt h2)
      have h6 := (pix_lt (c := c) (x := 0) hd).mp (by rw [pix_zero]; exact h3 :
        pix c d 0 < pix c d i.1)
      omega
    have skip : ((q:ℤ),(q:ℤ)+1) ∉ Q := by
      intro hm
      obtain ⟨S,hS⟩ := ha
      exact no_opening hf (through_sub _ _ (sub hS)) (hs.star hS) (hs.line hS)
        (hs.star hS) (q:ℤ) (fun _ ht _ => ht) (mem_filter.mp hm).2
    have lifted : (bills V l r \ Q).card ≤ (tokens A c d \ openings F n c).card := by
      apply count_inj (expandPair c d)
      · intro i hi
        obtain ⟨hp,hn⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨hs.lift hd hp,fun he => hn (mem_filter.mpr ⟨hp,he⟩)⟩
      exact fun _ _ _ _ he => pair_inj c hd he
    have cost := fee_le hg (hs.bounds (hb.sub (sub.trans (through_sub F c))) hg).2.2
    rw [← hs.count]
    exact (gain hx cross skip).trans (Nat.add_le_add (Nat.mul_le_mul_left _ lifted) cost)
  rw [not_nonempty_iff_eq_empty.mp ha,card_empty,mul_zero]
  exact Nat.zero_le _

/-! ### Summation and the two family charges -/

theorem regular_cost (cut : Cut F n c a) (hf : Good F) (hb : Inside n F) :
    11*(regular (through F c)).card ≤
      10*(covered (poolRows F n c) c \ openings F n c).card + 3*(n-1) := by
  have step_cost (d : ℕ) (hd : d ∈ Icc 1 n) :
      11*(byStep (regular (through F c)) d).card ≤ 10*(spent F n c d).card + rate n d := by
    have sub : byStep (regular (through F c)) d ⊆ through F c :=
      (byStep_sub ..).trans (regular_sub _)
    have bound := slice cut hf hb (regular_slice (star_through F c) d) sub (mem_Icc.mp hd).1
    have lift := card_le_card (spent_subset (d := d) (regular_sub_pool F n c d))
    exact bound.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 10 lift) _)
  have total := sum_le_sum step_cost
  rw [sum_add_distrib,← mul_sum,← mul_sum,← steps_count (hb.sub (through_sub F c))] at total
  have apart : (∑ d ∈ Icc 1 n, (spent F n c d).card) ≤
      (covered (poolRows F n c) c \ openings F n c).card := by
    apply count_disjoint
    · intro d _ i hi
      obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨(mem_tokens.mp hm).1,hn⟩
    · intro d _ e _ i hi hj
      exact (mem_tokens.mp (mem_sdiff.mp hi).1).2.symm.trans
        (mem_tokens.mp (mem_sdiff.mp hj).1).2
  exact total.trans (Nat.add_le_add (Nat.mul_le_mul_left 10 apart) (total_rate n))

/-- Each trapped row has a gap at a step with 4d ≤ n−1. There are
at most two trapped rows per such step. -/
theorem trapped_cost (hf : Good F) (hb : Inside n F) (hc : c ∈ board n) :
    (locked F n c).card ≤ 2*((n-1)/4) := by
  have h : (locked F n c).card ≤ ∑ d ∈ Icc 1 ((n-1)/4), (trappedAt F n c d).card := by
    apply count_cover
    intro S hs
    obtain ⟨hm,hn⟩ := mem_crooked.mp (mem_filter.mp hs).1
    obtain ⟨d,y,hg⟩ := gap_exists hf hm hn (locked_trap hs)
    exact ⟨d,locked_index hb hc hs hg,mem_filter.mpr ⟨hs,y,hg⟩⟩
  have total := h.trans (sum_le_sum fun d _ => (trap_count hf n c d).1)
  rw [sum_const,smul_eq_mul,Nat.card_Icc] at total
  omega

/-- The loose crooked rows are disjoint from the paid pairs. Charge
the trapped rows at the exceptional rate and also retain the ordinary
unweighted estimate. -/
theorem roots (w : Witness F n c B) (op : (openings F n c).Nonempty) :
    11*(regular (through F c)).card +
      10*((crooked (through F c)).card + (openings F n c).card) ≤
        10*(n-1).choose 2 + 8*(n-1) ∧
    (regular (through F c)).card + (crooked (through F c)).card +
      (openings F n c).card ≤ (n-1).choose 2 + (n-1)/4 := by
  obtain ⟨a,cut⟩ := cut_exists w.good w.many op
  have reg := regular_cost cut w.good w.inside
  have trap := trapped_cost w.good w.inside w.point
  have loose := loose_pay w.good w.inside c
  have simple := regular_locked_pay cut w.good w.inside w.point
  have all := card_sdiff_add_card_eq_card (openings_sub F n c)
  rw [links_card w.point,card_board] at all
  have diff := card_sdiff_add_card_eq_card (sdiff_subset_sdiff
    (covered_sub c (w.inside.sub ((pool_sub F n c).trans (through_sub F c))))
    (Subset.rfl : openings F n c ⊆ openings F n c))
  have rows := card_sdiff_add_card_eq_card
    (show locked F n c ⊆ crooked (through F c) from filter_subset ..)
  constructor <;> omega

/-- The weighted first charge with a deduction for each actual
opening, including the case when no opening is present. -/
theorem first (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 3) :
    21*F.card + (n-1-B.card).choose 2 + 20*(openings F n c).card ≤
      21*((n-1).choose 2 + 1 + (avoidRows F c).card + (avoids (regular F) c).card) +
        21*n := by
  by_cases op : (openings F n c).Nonempty
  · obtain ⟨charge,basic⟩ := roots w op
    have hr := PairRay.rooted w.good w.inside w.point w.misses
    have hs := UnequalHigh.root_split F c
    have hd := UnequalHigh.partition w r hk
    omega
  have h := UnequalHigh.first_charge w r hk
  rw [not_nonempty_iff_eq_empty.mp op,card_empty]
  omega

/-- Stronger ratio for nonempty Q. This uses the same avoider as
the preceding charge and does not assume a numerical board range. -/
theorem second (w : Witness F n c B) (r : Second F c u Y) (hk : Y.card = 3)
    (op : (openings F n c).Nonempty) :
    11*F.card + (n-1-B.card).choose 2 + 10*(openings F n c).card ≤
      11*((n-1).choose 2 + 1 + (avoidRows F c).card + (avoids (regular F) c).card) +
        8*n := by
  have charge := (roots w op).1
  have hr := PairRay.rooted w.good w.inside w.point w.misses
  have hs := UnequalHigh.root_split F c
  have hd := UnequalHigh.partition w r hk
  omega

end
end Conjectures.Erdos272.Middle.OpeningCharge
