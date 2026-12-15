module

public import LeanNext.ADJointCrossLow

/-! paper/tex/pairs.tex, Lemmas lem:pairs-clipped and lem:pairs-graph,
and Proposition prop:pairs-long. At each occupied exterior step and
side the first marked position is spanned. If it is outside the
ordinary interval it cannot be a private point. Subtract it once
from the corresponding prime-factor allowance. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointOuter
open Finset WorstPoint CoverGraph ReserveGrid PairRay
open scoped BigOperators Classical
noncomputable section

variable {n L M k t d l r : ℕ} {F G : Family} {W Y I S A : Block}
  {c u x y : ℤ} {b : Bool}

def used (G : Family) (n : ℕ) (c : ℤ) (I : Block) (x y : ℤ) :=
  ((board n \ I).erase c).filter fun z => ∃ S ∈ G, Spans S x y z

def marks (A : Block) (x y : ℤ) (d : ℕ) :=
  A.filter fun z => z = mark x y d false ∨ z = mark x y d true

def debit (A : Block) (x y : ℤ) (d : ℕ) (b : Bool) :=
  if mark x y d b ∈ A then 1 else 0

theorem distinct (lt : x < y) (A : Block) (D : Finset ℕ) :
    (∑ d ∈ D, (marks A x y d).card) ≤ A.card := by
  apply count_disjoint
  · exact fun _ _ => filter_subset ..
  intro d _ e _ z hz hz'
  have h := (mem_filter.mp hz).2
  have h' := (mem_filter.mp hz').2
  simp only [mark,Bool.false_eq_true,↓reduceIte] at h h'
  omega

theorem two_marks (lt : x < y) (A : Block) (d : ℕ) :
    debit A x y d false + debit A x y d true ≤ (marks A x y d).card := by
  have a (h : mark x y d false ∈ A) : mark x y d false ∈ marks A x y d :=
    mem_filter.mpr ⟨h,Or.inl rfl⟩
  have b (h : mark x y d true ∈ A) : mark x y d true ∈ marks A x y d :=
    mem_filter.mpr ⟨h,Or.inr rfl⟩
  unfold debit
  split
  next h =>
    split
    next h' =>
      exact one_lt_card.mpr ⟨_,a h,_,b h',by simp [mark]; omega⟩
    exact card_pos.mpr ⟨_,a h⟩
  split
  next h => exact card_pos.mpr ⟨_,b h⟩
  exact Nat.zero_le _

theorem spans_mark {p : ℕ} (h : Outer S x y d p b) :
    Spans S x y (mark x y d b) := by
  obtain ⟨z,hz,⟨P,hp,line,hx,hy,hz'⟩,_⟩ := h.ext_pt
  refine ⟨P,hp,line.ap,hx,hy,?_⟩
  cases b
  · exact line.prev hz' hx (show z < x from hz)
  exact line.next hy hz' (show y < z from hz)

theorem used_mark (w : Witness F n c W) (sub : G ⊆ avoidRows F c)
    (h : S ∈ exts G x y d b) (miss : mark x y d b ∉ I) :
    mark x y d b ∈ used G n c I x y := by
  obtain ⟨hs,p,cert⟩ := mem_filter.mp h
  have span := spans_mark cert
  have hm : mark x y d b ∈ S := by
    obtain ⟨_,inc,_,_,_,hz⟩ := span
    exact inc hz
  obtain ⟨hf,hc⟩ := mem_avoids.mp (sub hs)
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hc (e ▸ hm),
    mem_sdiff.mpr ⟨w.inside (mem_crooked.mp hf).1 hm,miss⟩⟩,S,hs,span⟩

def allowance (margin d : ℕ) : ℕ :=
  if d ≤ margin then d.primeFactors.card else d.primeFactors.card-1

def cost (g l r d : ℕ) : ℕ :=
  allowance l d + allowance r d - (if g = 30 ∧ d = 30 then 2 else 0)

def Pass (t k : ℕ) : Prop :=
  ∀ g ∈ range t, ∀ l ∈ range (t-g), (∑ d ∈ g.divisors, cost g l (t-1-g-l) d) ≤ k

instance (t k : ℕ) : Decidable (Pass t k) := by unfold Pass; infer_instance

section
set_option maxRecDepth 9000
set_option maxHeartbeats 15000000
theorem low : Pass 42 17 := by decide +kernel
theorem wide : Pass 52 19 := by decide +kernel
end

theorem one_side (w : Witness F n c W) (lt : x < y) (sub : G ⊆ avoidRows F c)
    (b : Bool) (margin d : ℕ) (inside : mark x y d b ∈ I → d ≤ margin) :
    (exts G x y d b).card ≤ allowance margin d + debit (used G n c I x y) x y d b := by
  have sf : G ⊆ F := fun _ hs => (mem_crooked.mp (mem_avoids.mp (sub hs)).1).1
  have := exts_bound (w.good.sub sf) lt d b
  unfold allowance
  split
  · omega
  next h =>
    by_cases ne : (exts G x y d b).Nonempty
    · obtain ⟨S,hs⟩ := ne
      have hm := used_mark w sub hs (fun hx => h (inside hx))
      rw [debit,ite_eq_left hm]
      omega
    rw [not_nonempty_iff_eq_empty.mp ne,card_empty]
    exact Nat.zero_le _

theorem thirty (w : Witness F n c W) (hu : n ≤ 89) (lt : x < y)
    (sub : G ⊆ avoidRows F c) (gap : (y-x).natAbs = 30) :
    (exts G x y 30 false).card = 0 ∨ (exts G x y 30 true).card = 0 := by
  have off : OffBoard G (board n) x y := fun _ hs _ hz _ _ =>
    w.inside (mem_crooked.mp (mem_avoids.mp (sub hs)).1).1 hz
  by_contra! h
  obtain ⟨S,hs⟩ := card_pos.mp (Nat.pos_of_ne_zero h.1)
  obtain ⟨T,ht⟩ := card_pos.mp (Nat.pos_of_ne_zero h.2)
  obtain ⟨hs,p,hp⟩ := mem_filter.mp hs
  obtain ⟨ht,q,hq⟩ := mem_filter.mp ht
  have a := mem_board.mp (mem_filter.mp (hp.mark_mem lt hs off)).1
  have b := mem_board.mp (mem_filter.mp (hq.mark_mem lt ht off)).1
  simp only [mark,Bool.false_eq_true,↓reduceIte] at a b
  omega

theorem both_sides (w : Witness F n c W) (hu : n ≤ 89) (lt : x < y)
    (sub : G ⊆ avoidRows F c) (left : mark x y d false ∈ I → d ≤ l)
    (right : mark x y d true ∈ I → d ≤ r) :
    (exts G x y d false ∪ exts G x y d true).card ≤
      cost (y-x).natAbs l r d + (marks (used G n c I x y) x y d).card := by
  have a := one_side w lt sub false l d left
  have b := one_side w lt sub true r d right
  have h := two_marks lt (used G n c I x y) d
  refine (card_union_le _ _).trans ?_
  unfold cost
  split
  next h' =>
    obtain ⟨gap,rfl⟩ := h'
    have := thirty w hu lt sub gap
    have count : (30:ℕ).primeFactors.card = 3 := by decide +kernel
    have hl : 2 ≤ allowance l 30 := by unfold allowance; split <;> omega
    have hr : 2 ≤ allowance r 30 := by unfold allowance; split <;> omega
    omega
  omega

theorem private_points (w : Witness F n c W) (hi : I ∈ visitors F c 1)
    (hx : x ∈ I) (hy : y ∈ I) (sub : G ⊆ avoidRows F c)
    (sx : Star G x) (sy : Star G y) :
    (G.filter fun S => AP (reach S x y)).card + (used G n c I x y).card + 1 ≤ n-I.card := by
  obtain ⟨step,missC⟩ := mem_avoids.mp hi
  have mem := step_sub (F := F) Subset.rfl 1 step
  have line := byStep_line (F := F) Subset.rfl step
  have sf : G ⊆ F := fun _ ht => (mem_crooked.mp (mem_avoids.mp (sub ht)).1).1
  have bad : ∀ T ∈ G, ¬ AP T := fun _ ht => (mem_crooked.mp (mem_avoids.mp (sub ht)).1).2
  let U := G.filter fun T => AP (reach T x y)
  let A := used G n c I x y
  let B := (board n \ I).erase c
  have outside : c ∈ board n \ I := mem_sdiff.mpr ⟨w.point,missC⟩
  have privateCount : U.card ≤ (B \ A).card := by
    apply count_cert (fun T z => z ∈ T ∧ ¬ Spans T x y z)
    · intro T ht
      obtain ⟨ht,hap⟩ := mem_filter.mp ht
      obtain ⟨z,hz,miss⟩ : ∃ z ∈ T, ¬ Spans T x y z := by
        by_contra! h
        have eq : reach T x y = T := filter_true_of_mem h
        rw [eq] at hap
        exact bad T ht hap
      have unique (S : Block) (hs : S ∈ G) (hzs : z ∈ S) : T = S :=
        w.good.unique (sf ht) (sf hs) (sx ht) (sy ht) hz (sx hs) (sy hs) hzs miss
      refine ⟨z,mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => (mem_avoids.mp (sub ht)).2 (e ▸ hz),
        mem_sdiff.mpr ⟨w.inside (sf ht) hz,?_⟩⟩,?_⟩,hz,miss⟩
      · intro hz'
        have ne : T ≠ I := fun e => bad T ht (e.symm ▸ line.ap)
        exact miss ⟨T ∩ I,inter_subset_left,w.good (sf ht) mem ne,
          mem_inter.mpr ⟨sx ht,hx⟩,mem_inter.mpr ⟨sy ht,hy⟩,mem_inter.mpr ⟨hz,hz'⟩⟩
      intro h
      obtain ⟨_,S,hs,span⟩ := mem_filter.mp h
      have hzs : z ∈ S := by
        obtain ⟨Q,inc,_,_,_,hq⟩ := span
        exact inc hq
      exact miss ((unique S hs hzs).symm ▸ span)
    intro T ht S hs z _ h1 h2
    have a := (mem_filter.mp ht).1
    have b := (mem_filter.mp hs).1
    exact w.good.unique (sf a) (sf b) (sx a) (sy a) h1.1 (sx b) (sy b) h2.1 h1.2
  have count := card_sdiff_add_card_eq_card (show A ⊆ B from filter_subset ..)
  have size : B.card+1 = n-I.card := by
    unfold B
    rw [card_erase_add_one outside,card_sdiff_of_subset (w.inside mem),card_board]
  change U.card + A.card + 1 ≤ _
  omega

theorem interval_lt (w : Witness F n c W) (hu : n ≤ 89)
    (hi : I ∈ visitors F c 1) (small : I.card ≤ t) (pass : Pass t k) (lt : x < y)
    (hx : x ∈ I) (hy : y ∈ I) (sub : G ⊆ avoidRows F c)
    (sx : Star G x) (sy : Star G y) : G.card + 1 ≤ n-I.card + k := by
  have step := (mem_avoids.mp hi).1
  have mem := step_sub (F := F) Subset.rfl 1 step
  have line := byStep_line (F := F) Subset.rfl step
  have sf : G ⊆ F := fun _ ht => (mem_crooked.mp (mem_avoids.mp (sub ht)).1).1
  let g := (y-x).natAbs
  let l := (x-lo I).toNat
  let r := t-1-g-l
  let U := G.filter fun T => AP (reach T x y)
  let V := G.filter fun T => ¬ AP (reach T x y)
  let A := used G n c I x y
  have part : U.card + V.card = G.card :=
    card_filter_add_card_filter_not (fun T => AP (reach T x y))
  have privateCount : U.card + A.card + 1 ≤ n-I.card := private_points w hi hx hy sub sx sy
  suffices V.card ≤ k + A.card by omega
  have width := line.width
  rw [Nat.cast_one,mul_one] at width
  have := lo_le hx
  have := le_hi hy
  have hg : g < t := by unfold g; omega
  have hl : l < t-g := by unfold l g; omega
  let C := fun d => exts G x y d false ∪ exts G x y d true
  refine le_trans (count_cover (B := g.divisors) C ?_) ?_
  · intro T ht
    obtain ⟨ht,miss⟩ := mem_filter.mp ht
    rcases certificates lt (sx ht) (sy ht) miss with ⟨a,ha⟩ | ⟨a,p,b,hp⟩
    · have atOne : joins I x y 1 := ⟨I,Subset.rfl,line,hx,hy⟩
      exact (ADSharp.forbidden w.good lt (sf ht) mem ha (subray atOne (one_dvd a) ha.dv
        (Nat.pos_of_dvd_of_pos ha.dv (by omega)))).elim
    refine ⟨a,Nat.mem_divisors.mpr ⟨hp.dv,by unfold g; omega⟩,?_⟩
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,p,hp⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,p,hp⟩)
  have per (d : ℕ) (_hd : d ∈ g.divisors) :
      (C d).card ≤ cost g l r d + (marks A x y d).card := by
    apply both_sides w hu lt sub
    · intro h
      have h' := lo_le h
      simp only [mark,Bool.false_eq_true,↓reduceIte] at h'
      unfold l
      omega
    intro h
    have h' := le_hi h
    simp only [mark,↓reduceIte] at h'
    unfold r l g
    omega
  have sum := sum_le_sum per
  rw [sum_add_distrib] at sum
  exact sum.trans (Nat.add_le_add (pass g (mem_range.mpr hg) l (mem_range.mpr hl))
    (distinct lt A g.divisors))

theorem first (w : Witness F n c W) (hu : n ≤ 89) (hi : I ∈ visitors F c 1)
    (small : I.card ≤ t) (pass : Pass t k) (ne : x ≠ y) (hx : x ∈ I) (hy : y ∈ I) :
    (rows (avoidRows F c) x y ∅).card + 1 ≤ n-I.card + k := by
  let G := rows (avoidRows F c) x y ∅
  have sg : G ⊆ avoidRows F c := filter_subset ..
  have sx : Star G x := fun _ ht => (mem_filter.mp ht).2.1
  have sy : Star G y := fun _ ht => (mem_filter.mp ht).2.2.1
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact interval_lt w hu hi small pass lt hx hy sg sx sy
  exact interval_lt w hu hi small pass gt hy hx sg sy sx

theorem limit (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 89)
    (price : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (hi : I ∈ visitors F c 1) (long : L < I.card)
    (pass : Pass t k) (room : L+21 ≤ t+k) (fit : t ≤ 56) :
    (avoidRows F c).card ≤ 3*M-2 ∨
    (avoidRows F c).card ≤ 3*M-4 + (n-(L+1)) + (k-1) := by
  by_cases big : t < I.card
  · have := ADJointCrossLow.cross w r hk high hn hu price enough hi big fit
    omega
  by_cases few : (avoidRows F c).card ≤ 3*M-2
  · exact Or.inl few
  right
  have g := graph w r hk (by omega)
  have cv := crooked_covers w
  have ma := g.matching cv price (by omega) (lt_of_not_ge few)
  obtain ⟨step,miss⟩ := mem_avoids.mp hi
  have off := mem_avoids.mpr ⟨step_sub (F := F) Subset.rfl 1 step,miss⟩
  obtain ⟨a,b,z,q,ab,zq,az,aq,bz,bq,ha,hz⟩ :=
    ADLowerFive.orient g (ADDoubleFive.separate g ma) (avoider_cover w off)
  let U := avoidRows F c
  let A := rows U a z ∅
  let D := rows U a q {z}
  let H := rows U b z {a}
  let K := rows U b q {a,z}
  have ha' : A.card + 1 ≤ n-I.card+k := first w hu hi (by omega) pass az ha hz
  have hd : D.card ≤ M-1 := price.one aq (g.left zq) az (g.ne zq).symm
  have hh : H.card ≤ M-1 := price.one bz (g.left ab) (g.ne ab).symm az.symm
  have hK : K.card ≤ M-2 := price.two bq (g.left ab) (g.left zq) az
    (g.ne ab).symm bz aq.symm (g.ne zq).symm
  have sub : U ⊆ (A ∪ D) ∪ (H ∪ K) := by
    intro S hs
    apply mem_union.mpr
    by_cases sa : a ∈ S
    · left
      apply mem_union.mpr
      by_cases sz : z ∈ S
      · exact Or.inl (by simp [A,rows,hs,sa,sz])
      have sq := (cv S hs zq).resolve_left sz
      exact Or.inr (by simp [D,rows,hs,sa,sq,sz])
    right
    have sb := (cv S hs ab).resolve_left sa
    apply mem_union.mpr
    by_cases sz : z ∈ S
    · exact Or.inl (by simp [H,rows,hs,sb,sz,sa])
    have sq := (cv S hs zq).resolve_left sz
    exact Or.inr (by simp [K,rows,hs,sb,sq,sa,sz])
  have h₁ := (card_le_card sub).trans (card_union_le (A ∪ D) (H ∪ K))
  have h₂ := card_union_le A D
  have h₃ := card_union_le H K
  change U.card ≤ _
  omega

theorem cross (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 89)
    (price : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (hi : I ∈ visitors F c 1) (long : L < I.card) (top : L ≤ 38) :
    (avoidRows F c).card ≤ 3*M-2 ∨
    (avoidRows F c).card ≤ 3*M-4 + (n-(L+1)) + 16 :=
  limit w r hk high hn hu price enough hi long low (by omega) (by decide)

theorem crossWide (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (high : 5 ≤ W.card) (hn : 80 ≤ n) (hu : n ≤ 89)
    (price : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (hi : I ∈ visitors F c 1) (long : L < I.card) (top : L ≤ 50) :
    (avoidRows F c).card ≤ 3*M-2 ∨
    (avoidRows F c).card ≤ 3*M-4 + (n-(L+1)) + 18 :=
  limit w r hk high hn hu price enough hi long wide (by omega) (by decide)

end
end Conjectures.Erdos272.Middle.ADJointOuter
