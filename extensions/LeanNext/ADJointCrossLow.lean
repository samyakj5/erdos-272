module

public import LeanNext.ADJointCross

/-! paper/tex/pairs.tex, Lemma lem:pairs-graph and Proposition
prop:pairs-long. In a class of crooked avoiders the pivot itself
is unavailable for a private point. For short intervals only
gap 36 needs a joint count of the two exterior directions. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointCrossLow
open Finset WorstPoint CoverGraph ReserveGrid
open scoped BigOperators Classical
noncomputable section

variable {n L M : ℕ} {F G : Family} {W Y I : Block} {c u x y : ℤ}

section
open PairRay ADLowerFive

def budget (g l d : ℕ) : ℕ :=
  if g = 36 then
    (if d ≤ l then d.primeFactors.card else 0) +
    (if d ≤ 52-l then d.primeFactors.card else 0)
  else slots 89 g d

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem budgets : (∀ g ∈ range 60, g ≠ 36 → exterior 89 g ≤ 21) ∧
    (∀ l ∈ range 53, (∑ d ∈ (36:ℕ).divisors, budget 36 l d) ≤ 21) := by decide +kernel

theorem exact_cost (hf : Good G) (hb : Inside n G) (hu : n ≤ 89)
    (lt : x < y) (hx : x ∈ board n) (hy : y ∈ board n) (d : ℕ) :
    (exts G x y d false ∪ exts G x y d true).card ≤ budget (y-x).natAbs (x-1).toNat d := by
  unfold budget
  split
  swap
  · exact side_cost hf hb hu lt hx hy d
  have off : OffBoard G (board n) x y := fun _ hs _ hz _ _ => hb hs hz
  have := mem_board.mp hx
  have := mem_board.mp hy
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · split
    · exact exts_bound hf lt d false
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨T,ht⟩
    obtain ⟨ht,p,hp⟩ := mem_filter.mp ht
    have hm := mem_board.mp (mem_filter.mp (hp.mark_mem lt ht off)).1
    simp only [mark,Bool.false_eq_true,↓reduceIte] at hm
    omega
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

theorem interval_lt (w : Witness F n c W) (hu : n ≤ 89)
    (hi : I ∈ visitors F c 1) (small : I.card ≤ 60) (lt : x < y)
    (hx : x ∈ I) (hy : y ∈ I) (sub : G ⊆ avoidRows F c)
    (sx : Star G x) (sy : Star G y) : G.card ≤ n-I.card + 20 := by
  obtain ⟨step,missC⟩ := mem_avoids.mp hi
  have mem := step_sub (F := F) Subset.rfl 1 step
  have line := byStep_line (F := F) Subset.rfl step
  have sf : G ⊆ F := fun _ ht => (mem_crooked.mp (mem_avoids.mp (sub ht)).1).1
  have bad : ∀ T ∈ G, ¬ AP T := fun _ ht => (mem_crooked.mp (mem_avoids.mp (sub ht)).1).2
  let g := (y-x).natAbs
  let U := G.filter fun T => AP (reach T x y)
  let V := G.filter fun T => ¬ AP (reach T x y)
  have part : G.card ≤ U.card + V.card := by
    apply count_union
    intro T ht
    by_cases h : AP (reach T x y)
    · exact .inl (mem_filter.mpr ⟨ht,h⟩)
    exact .inr (mem_filter.mpr ⟨ht,h⟩)
  have outside := mem_sdiff.mpr (show c ∈ board n ∧ c ∉ I from ⟨w.point,missC⟩)
  have privateCount : U.card ≤ ((board n \ I).erase c).card := by
    apply count_cert (fun T z => z ∈ T ∧ ¬ Spans T x y z)
    · intro T ht
      obtain ⟨ht,hap⟩ := mem_filter.mp ht
      obtain ⟨z,hz,miss⟩ : ∃ z ∈ T, ¬ Spans T x y z := by
        by_contra! h
        have eq : reach T x y = T := filter_true_of_mem h
        rw [eq] at hap
        exact bad T ht hap
      refine ⟨z,mem_erase.mpr ⟨fun e => (mem_avoids.mp (sub ht)).2 (e ▸ hz),
        mem_sdiff.mpr ⟨w.inside (sf ht) hz,?_⟩⟩,hz,miss⟩
      intro hz'
      have ne : T ≠ I := fun e => bad T ht (e.symm ▸ line.ap)
      exact miss ⟨T ∩ I,inter_subset_left,w.good (sf ht) mem ne,
        mem_inter.mpr ⟨sx ht,hx⟩,mem_inter.mpr ⟨sy ht,hy⟩,mem_inter.mpr ⟨hz,hz'⟩⟩
    intro T ht S hs z _ h1 h2
    have a := (mem_filter.mp ht).1
    have b := (mem_filter.mp hs).1
    exact w.good.unique (sf a) (sf b) (sx a) (sy a) h1.1 (sx b) (sy b) h2.1 h1.2
  have occupied := card_pos.mpr (show (board n \ I).Nonempty from ⟨c,outside⟩)
  rw [card_erase_of_mem outside] at privateCount
  rw [card_sdiff_of_subset (w.inside mem),card_board] at privateCount occupied
  suffices V.card ≤ 21 by omega
  have hx' := w.inside mem hx
  have hy' := w.inside mem hy
  have := mem_board.mp hx'
  have := mem_board.mp hy'
  have hg : g < 60 := by
    have width := line.width_ge hx hy
    rw [Nat.cast_one,mul_one] at width
    unfold g
    omega
  let C := fun d => exts G x y d false ∪ exts G x y d true
  refine le_trans (count_cover (B := g.divisors) C ?_) ?_
  · intro T ht
    obtain ⟨ht,miss⟩ := mem_filter.mp ht
    rcases certificates lt (sx ht) (sy ht) miss with ⟨r,hr⟩ | ⟨r,p,b,hp⟩
    · have atOne : joins I x y 1 := ⟨I,Subset.rfl,line,hx,hy⟩
      exact (ADSharp.forbidden w.good lt (sf ht) mem hr (subray atOne (one_dvd r) hr.dv
        (Nat.pos_of_dvd_of_pos hr.dv (by omega)))).elim
    refine ⟨r,Nat.mem_divisors.mpr ⟨hp.dv,by unfold g; omega⟩,?_⟩
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,p,hp⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,p,hp⟩)
  refine (sum_le_sum fun d _ => exact_cost (w.good.sub sf) (w.inside.sub sf)
    hu lt hx' hy' d).trans ?_
  change (∑ d ∈ g.divisors, budget g (x-1).toNat d) ≤ 21
  by_cases special : g = 36
  · rw [special]
    exact budgets.2 _ (mem_range.mpr (by unfold g at special; omega))
  simpa only [budget,special,↓reduceIte,exterior] using budgets.1 g (mem_range.mpr hg) special

end

theorem first (w : Witness F n c W) (hu : n ≤ 89) (hi : I ∈ visitors F c 1)
    (small : I.card ≤ 60) (ne : x ≠ y) (hx : x ∈ I) (hy : y ∈ I) :
    (rows (avoidRows F c) x y ∅).card ≤ n-I.card + 20 := by
  let G := rows (avoidRows F c) x y ∅
  have sg : G ⊆ avoidRows F c := filter_subset ..
  have sx : Star G x := fun _ ht => (mem_filter.mp ht).2.1
  have sy : Star G y := fun _ ht => (mem_filter.mp ht).2.2.1
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact interval_lt w hu hi small lt hx hy sg sx sy
  exact interval_lt w hu hi small gt hy hx sg sy sx

theorem cross (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 89)
    (price : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (hi : I ∈ visitors F c 1) (long : L < I.card) (top : L ≤ 56) :
    (avoidRows F c).card ≤ 3*M-2 ∨
    (avoidRows F c).card ≤ 3*M-4 + (n-(L+1)) + 20 := by
  by_cases big : 60 < I.card
  · have := ADJointCross.cross w r hk high hn (by omega) price enough hi
    omega
  by_cases few : (avoidRows F c).card ≤ 3*M-2
  · exact Or.inl few
  right
  have g := graph w r hk (by omega)
  have cv := crooked_covers w
  have ma := g.matching cv price (by omega) (lt_of_not_ge few)
  obtain ⟨step,miss⟩ := mem_avoids.mp hi
  have off := mem_avoids.mpr ⟨step_sub (F := F) Subset.rfl 1 step,miss⟩
  obtain ⟨a,b,z,t,ab,zt,az,at',bz,bt,ha,hz⟩ :=
    ADLowerFive.orient g (ADDoubleFive.separate g ma) (avoider_cover w off)
  let U := avoidRows F c
  let A := rows U a z ∅
  let D := rows U a t {z}
  let H := rows U b z {a}
  let K := rows U b t {a,z}
  have ha' : A.card ≤ n-I.card+20 := first w hu hi (by omega) az ha hz
  have hd : D.card ≤ M-1 := price.one at' (g.left zt) az (g.ne zt).symm
  have hh : H.card ≤ M-1 := price.one bz (g.left ab) (g.ne ab).symm az.symm
  have hK : K.card ≤ M-2 := price.two bt (g.left ab) (g.left zt) az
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
  change U.card ≤ _
  omega

end
end Conjectures.Erdos272.Middle.ADJointCrossLow
