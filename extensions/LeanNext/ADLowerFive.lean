module

public import LeanNext.ADNineShort
public import LeanNext.ADSharp
public import LeanNext.ADLongGap

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular
and Lemma lem:pairs-graph. An ordinary interval covering a pair of
anchors rules out every missing order. Each unspanned point is
outside that interval. This improves either the first root class
or the first cross class in the two-edge count. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerFive
open Finset WorstPoint CoverGraph
open scoped BigOperators Classical
noncomputable section

variable {n h k d : ℕ} {F G : Family} {W Y I S : Block} {c u x y : ℤ}

section
open PairRay
variable {N M : ℕ}

def slots (N g d : ℕ) : ℕ :=
  if g+2*d < N then 2*d.primeFactors.card
  else if g+d < N then d.primeFactors.card else 0

def exterior (N g : ℕ) := ∑ d ∈ g.divisors, slots N g d

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem exterior_bound : ∀ g ∈ range 93, exterior 93 g ≤ 29 := by decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem exterior_low : ∀ g ∈ range 86, exterior 86 g ≤ 24 := by decide +kernel

theorem side_cost (hf : Good G) (hb : Inside n G) (hu : n ≤ N)
    (lt : x < y) (hx : x ∈ board n) (hy : y ∈ board n) (d : ℕ) :
    (exts G x y d false ∪ exts G x y d true).card ≤ slots N (y-x).natAbs d := by
  have off : OffBoard G (board n) x y := fun _ hs _ hz _ _ => hb hs hz
  have hl : (exts G x y d false).card ≤
      if (d:ℤ) ≤ x-1 then d.primeFactors.card else 0 := by
    split
    · exact exts_bound hf lt d false
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨T,ht⟩
    obtain ⟨ht,p,hp⟩ := mem_filter.mp ht
    have hm := mem_board.mp (mem_filter.mp (hp.mark_mem lt ht off)).1
    simp only [mark,Bool.false_eq_true,↓reduceIte] at hm
    omega
  have hr : (exts G x y d true).card ≤
      if y+(d:ℤ) ≤ n then d.primeFactors.card else 0 := by
    split
    · exact exts_bound hf lt d true
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨T,ht⟩
    obtain ⟨ht,p,hp⟩ := mem_filter.mp ht
    have hm := mem_board.mp (mem_filter.mp (hp.mark_mem lt ht off)).1
    simp only [mark,↓reduceIte] at hm
    omega
  have := mem_board.mp hx
  have := mem_board.mp hy
  refine (card_union_le _ _).trans ((Nat.add_le_add hl hr).trans ?_)
  unfold slots
  split_ifs <;> omega

theorem ordinary_pair_lt (hf : Good F) (hb : Inside n F) (hu : n ≤ N)
    (check : ∀ g ∈ range N, exterior N g ≤ M)
    (hi : I ∈ F) (line : Line I 1) (lt : x < y) (hx : x ∈ I) (hy : y ∈ I)
    (sub : G ⊆ F) (sx : Star G x) (sy : Star G y) (bad : ∀ T ∈ G, ¬ AP T) :
    G.card ≤ n-I.card + M := by
  let g := (y-x).natAbs
  let U := G.filter fun T => AP (reach T x y)
  let V := G.filter fun T => ¬ AP (reach T x y)
  have part : G.card ≤ U.card + V.card := by
    apply count_union
    intro T ht
    by_cases h : AP (reach T x y)
    · exact .inl (mem_filter.mpr ⟨ht,h⟩)
    exact .inr (mem_filter.mpr ⟨ht,h⟩)
  refine part.trans (Nat.add_le_add ?_ ?_)
  · rw [show n-I.card = (board n \ I).card by
      rw [card_sdiff_of_subset (hb hi),card_board]]
    apply count_cert (fun T z => z ∈ T ∧ ¬ Spans T x y z)
    · intro T ht
      obtain ⟨ht,hap⟩ := mem_filter.mp ht
      obtain ⟨z,hz,miss⟩ : ∃ z ∈ T, ¬ Spans T x y z := by
        by_contra! h
        have eq : reach T x y = T := filter_true_of_mem h
        rw [eq] at hap
        exact bad T ht hap
      refine ⟨z,mem_sdiff.mpr ⟨hb (sub ht) hz,?_⟩,hz,miss⟩
      intro hz'
      have ne : T ≠ I := fun e => bad T ht (e.symm ▸ line.ap)
      exact miss ⟨T ∩ I,inter_subset_left,hf (sub ht) hi ne,
        mem_inter.mpr ⟨sx ht,hx⟩,mem_inter.mpr ⟨sy ht,hy⟩,mem_inter.mpr ⟨hz,hz'⟩⟩
    intro T ht S hs z _ h1 h2
    have a := (mem_filter.mp ht).1
    have b := (mem_filter.mp hs).1
    exact hf.unique (sub a) (sub b) (sx a) (sy a) h1.1 (sx b) (sy b) h2.1 h1.2
  have hx' := hb hi hx
  have hy' := hb hi hy
  have hg : g < N := by
    have := mem_board.mp hx'
    have := mem_board.mp hy'
    unfold g
    omega
  let C := fun d => exts G x y d false ∪ exts G x y d true
  refine le_trans (count_cover (B := g.divisors) C ?_) ?_
  · intro T ht
    obtain ⟨ht,miss⟩ := mem_filter.mp ht
    rcases certificates lt (sx ht) (sy ht) miss with ⟨r,hr⟩ | ⟨r,p,b,hp⟩
    · have atOne : joins I x y 1 := ⟨I,Subset.rfl,line,hx,hy⟩
      exact (ADSharp.forbidden hf lt (sub ht) hi hr (subray atOne (one_dvd r) hr.dv
        (Nat.pos_of_dvd_of_pos hr.dv (by omega)))).elim
    refine ⟨r,Nat.mem_divisors.mpr ⟨hp.dv,by unfold g; omega⟩,?_⟩
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,p,hp⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,p,hp⟩)
  exact (sum_le_sum fun d _ => side_cost (hf.sub sub) (hb.sub sub) hu lt hx' hy' d).trans
    (check g (mem_range.mpr hg))

theorem ordinary_pair_at (w : Witness F n c W) (hu : n ≤ N)
    (check : ∀ g ∈ range N, exterior N g ≤ M)
    (hi : I ∈ F) (line : Line I 1) (ne : x ≠ y) (hx : x ∈ I) (hy : y ∈ I)
    (sub : G ⊆ F) (sx : Star G x) (sy : Star G y) (bad : ∀ T ∈ G, ¬ AP T) :
    G.card ≤ n-I.card + M := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact ordinary_pair_lt w.good w.inside hu check hi line lt hx hy sub sx sy bad
  exact ordinary_pair_lt w.good w.inside hu check hi line gt hy hx sub sy sx bad

theorem ordinary_pair (w : Witness F n c W) (hu : n ≤ 93)
    (hi : I ∈ F) (line : Line I 1) (ne : x ≠ y) (hx : x ∈ I) (hy : y ∈ I)
    (sub : G ⊆ F) (sx : Star G x) (sy : Star G y) (bad : ∀ T ∈ G, ¬ AP T) :
    G.card ≤ n-I.card + 29 :=
  ordinary_pair_at w hu exterior_bound hi line ne hx hy sub sx sy bad

end

/-- Select a first root contact inside the interval, then apply the
ordinary first-hit lemma after deleting that contact from the board. -/
theorem root_discount (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 93)
    (hi : I ∈ F) (line : Line I 1) (hc : c ∈ I) :
    (crooked (through F c)).card + (n-1-W.card).choose 2 + (n-31) ≤
      (n-1).choose 2 + (n-I.card) := by
  obtain ⟨hw,miss⟩ := mem_avoids.mp w.misses
  obtain ⟨a,ha,ha'⟩ := w.good.hits hw hi (w.good.ne w.many hw)
  have ne : a ≠ c := fun e => miss (e ▸ ha)
  let G := crooked (through F c)
  have sub : G ⊆ through F c := filter_subset ..
  have tot := sub.trans (through_sub F c)
  have star := (star_through F c).sub sub
  have head : (through G a).card ≤ n-I.card + 29 :=
    ordinary_pair w hu hi line ne ha' hc ((through_sub G a).trans tot)
      (star_through G a) (star.sub (through_sub G a))
      (fun _ ht => (mem_crooked.mp (through_sub G a ht)).2)
  have boardW : W ⊆ (board n).erase c := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => miss (e ▸ hz),w.inside hw hz⟩
  have tail : (avoids G a).card +
      ((((board n).erase c).erase a).card - (W.erase a).card).choose 2 ≤
      (((board n).erase c).erase a).card.choose 2 := by
    have sv := avoids_sub G a
    apply PairRay.first_hit (w.good.sub (sv.trans tot)) (star.sub sv)
      (fun e => notMem_erase _ _ (mem_erase.mp e).2)
      (fun _ ht => (mem_crooked.mp (sv ht)).2)
    · intro T ht z hz hzc
      exact mem_erase.mpr ⟨fun e => (mem_avoids.mp ht).2 (e ▸ hz),
        mem_erase.mpr ⟨hzc,w.inside (tot (sv ht)) hz⟩⟩
    · intro z hz
      exact mem_erase.mpr ⟨(mem_erase.mp hz).1,boardW (mem_erase.mp hz).2⟩
    intro T ht
    obtain ⟨z,hz,hzt⟩ := w.good.hits hw (tot (sv ht)) (w.good.ne w.many hw)
    exact ⟨z,mem_erase.mpr ⟨fun e => (mem_avoids.mp ht).2 (e ▸ hzt),hz⟩,hzt⟩
  rw [card_erase_of_mem (boardW ha),card_erase_of_mem w.point,card_board,
    card_erase_of_mem ha] at tail
  have hwpos := card_pos.mpr (show W.Nonempty from ⟨a,ha⟩)
  have grow := Nat.choose_succ_succ (n-2) 1
  rw [show (n-2).succ=n-1 by omega,Nat.choose_one_right] at grow
  change (n-1).choose 2 = n-2 + (n-2).choose 2 at grow
  rw [show n-1-1-(W.card-1)=n-1-W.card by omega,show n-1-1=n-2 by omega] at tail
  have := split_through G a
  change G.card + _ + _ ≤ _
  omega

/-- Orient disjoint edges so that each first vertex belongs to I. -/
theorem orient {E : ℤ → ℤ → Prop} {V : Block} (g : Graph V E)
    (h : Separate E) (cv : Cover E I) :
    ∃ a b z t, E a b ∧ E z t ∧ a ≠ z ∧ a ≠ t ∧ b ≠ z ∧ b ≠ t ∧ a ∈ I ∧ z ∈ I := by
  obtain ⟨a,b,z,t,ab,zt,az,at',bz,bt⟩ := h
  rcases cv ab with ha|hb <;> rcases cv zt with hz|ht
  · exact ⟨a,b,z,t,ab,zt,az,at',bz,bt,ha,hz⟩
  · exact ⟨a,b,t,z,ab,g.flip zt,at',az,bt,bz,ha,ht⟩
  · exact ⟨b,a,z,t,g.flip ab,zt,bz,bt,az,at',hb,hz⟩
  exact ⟨b,a,t,z,g.flip ab,g.flip zt,bt,bz,at',az,hb,ht⟩

theorem cross_discount (w : Witness F n c W) (g : Graph ((board n).erase c) (adj F n c))
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 93) (hi : I ∈ F)
    (line : Line I 1) (hc : c ∉ I) (sep : Separate (adj F n c)) :
    (avoidRows F c).card + (n-33) ≤ 4*(n-4)-4 + (n-I.card) := by
  obtain ⟨a,b,z,t,ab,zt,az,at',bz,bt,ha,hz⟩ :=
    orient g sep (avoider_cover w (mem_avoids.mpr ⟨hi,hc⟩))
  let U := avoidRows F c
  let A := rows U a z ∅
  let D := rows U a t {z}
  let H := rows U b z {a}
  let K := rows U b t {a,z}
  have cv := crooked_covers w
  have p := CoreDivisors.price_lt w high
  have ha' : A.card ≤ n-I.card + 29 := by
    apply ordinary_pair w hu hi line az ha hz
    · intro T ht
      exact (mem_crooked.mp (mem_avoids.mp (mem_filter.mp ht).1).1).1
    · exact fun _ ht => (mem_filter.mp ht).2.1
    · exact fun _ ht => (mem_filter.mp ht).2.2.1
    exact fun _ ht => (mem_crooked.mp (mem_avoids.mp (mem_filter.mp ht).1).1).2
  have hd : D.card ≤ n-4-1 := p.one at' (g.left zt) az (g.ne zt).symm
  have hh : H.card ≤ n-4-1 := p.one bz (g.left ab) (g.ne ab).symm az.symm
  have hk : K.card ≤ n-4-2 := p.two bt (g.left ab) (g.left zt) az
    (g.ne ab).symm bz at'.symm (g.ne zt).symm
  have sub : U ⊆ (A ∪ D) ∪ (H ∪ K) := by
    intro S hs
    apply mem_union.mpr
    by_cases sa : a ∈ S
    · left
      apply mem_union.mpr
      by_cases sz : z ∈ S
      · exact Or.inl (by simp [A,rows,hs,sa,sz])
      have st := (cv S hs zt).resolve_left sz
      exact Or.inr (by simp [D,rows,hs,sa,st,sz])
    right
    have sb := (cv S hs ab).resolve_left sa
    apply mem_union.mpr
    by_cases sz : z ∈ S
    · exact Or.inl (by simp [H,rows,hs,sb,sz,sa])
    have st := (cv S hs zt).resolve_left sz
    exact Or.inr (by simp [K,rows,hs,sb,st,sa,sz])
  have h₁ := (card_le_card sub).trans (card_union_le (A ∪ D) (H ∪ K))
  have h₂ := card_union_le A D
  have h₃ := card_union_le H K
  change U.card + _ ≤ _
  omega

theorem discount (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 93)
    (hi : I ∈ F) (line : Line I 1) :
    (avoidRows F c).card + (crooked (through F c)).card + (n-1-W.card).choose 2 + (n-33) ≤
      4*(n-4)-4 + (n-1).choose 2 + (n-I.card) := by
  have g := graph w r hk (by omega)
  have p := CoreDivisors.price_lt w high
  have cv := crooked_covers w
  by_cases hc : c ∈ I
  · have := root_discount w hn hu hi line hc
    have := g.total cv p (by omega)
    omega
  have := PairRay.rooted w.good w.inside w.point w.misses
  rcases g.classify with sep|tri
  · have := cross_discount w g high hn hu hi line hc sep
    omega
  have := g.triangle_bound cv p (by omega) tri
  omega

theorem discount_triples (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 93)
    (hi : I ∈ F) (line : Line I 1) (small : W.card ≤ 13) :
    (avoidRows F c).card + (crooked (through F c)).card + (n-1-W.card).choose 2 + (n-33) +
      (smallProgressions F 4).card ≤ 4*(n-4)-4 + (n-1).choose 2 + (n-I.card) + W.card := by
  by_cases large : 3*(n-4)-2 < (avoidRows F c).card
  · have g := graph w r hk (by omega)
    have ma := g.matching (crooked_covers w) (CoreDivisors.price_lt w high) (by omega) large
    have := (UnequalEnd.all_triples w (by omega) g).trans
      (g.matching_card ma (avoider_cover w w.misses))
    have := discount w r hk high hn hu hi line
    omega
  have := PairRay.rooted w.good w.inside w.point w.misses
  have := UnequalEnd.regular_triples w (by omega)
  omega

/-- Charge all ordinary lengths longer than a longest available
interval, to cancel the number of its exterior positions. -/
theorem combined (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 93) (small : W.card ≤ 13)
    (lo : 4 ≤ k) (hi : k ≤ W.card) :
    (avoidRows F c).card + (crooked (through F c)).card + (n-1-W.card).choose 2 +
      (regular F).card + (n-33) ≤ 4*(n-4)-4 + (n-1).choose 2 + W.card +
      W.card*(k.choose 3-4) + ADNine.longCost n k := by
  have short := ADNine.short_bound w lo hi
  by_cases he : (longProgressions F k 1).Nonempty
  · obtain ⟨J,hj,maximal⟩ := exists_max_image (longProgressions F k 1) Finset.card he
    have step := (mem_filter.mp hj).1
    have jf := step_sub Subset.rfl 1 step
    have line := byStep_line (F := F) Subset.rfl step
    have hit := discount_triples w r hk high hn hu jf line small
    have lower := (mem_filter.mp hj).2
    have price := ADLongGap.bound w (by omega) (by omega : k ≤ n) (n-J.card)
      (by omega) (by
        intro S hs
        have upper := card_le_card (w.inside jf)
        rw [card_board] at upper
        exact (maximal S hs).trans (by omega))
    omega
  have price := ADLongGap.bound w (by omega) (by omega : k ≤ n) (n-33)
    (by omega) (fun S hs => (he ⟨S,hs⟩).elim)
  have := ADNine.matching w r hk high (by omega)
  have := PairRay.rooted w.good w.inside w.point w.misses
  omega

def test (n h k : ℕ) : Bool :=
  decide (1+ADNine.longCost n k+h+h*(k.choose 3-4)+(4*(n-4)-4) ≤
    n+(n-1)/4+UnequalHigh.pairCount (n-1-h)+(n-33))

theorem of_test (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 93) (small : W.card ≤ 13)
    (lo : 4 ≤ k) (hi : k ≤ W.card) (pass : test n W.card k = true) :
    F.card ≤ szabo n := by
  have := combined w r hk high hn hu small lo hi
  have := UnequalHigh.partition w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  rw [test,decide_eq_true_eq,UnequalHigh.pair_eq] at pass
  unfold szabo
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem paid : ∀ i ∈ range 7, test (87+i) 5 5 = true := by decide +kernel

theorem upper_five (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : n = 84 ∨ 87 ≤ n) (hu : n ≤ 93) (hm : W.card = 5) :
    F.card ≤ szabo n := by
  apply of_test (k := 5) w r hk (by omega) (by omega) hu (by omega) (by omega) (by omega)
  rw [hm]
  rcases hn with rfl|hn
  · decide +kernel
  have := paid (n-87) (mem_range.mpr (by omega))
  rwa [show 87+(n-87)=n by omega] at this

end
end Conjectures.Erdos272.Middle.ADLowerFive
