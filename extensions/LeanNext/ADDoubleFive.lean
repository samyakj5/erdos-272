module

public import LeanNext.ADLowerFive
public import LeanNext.ADLongHoles

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular
and Lemma lem:pairs-graph. For boards with 80 to 93 points, use
two distinct classes paid by long ordinary intervals. If three
fixed board points are absent from all these intervals, the missing
length charge itself pays for the reduction. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADDoubleFive
open Finset WorstPoint CoverGraph ADLowerFive
open scoped BigOperators Classical
noncomputable section

variable {n j : ℕ} {F : Family} {W Y I P : Block} {c u x y : ℤ}

def Long (F : Family) (n j : ℕ) (I : Block) : Prop :=
  I ∈ longProgressions F 5 1 ∧ n-j < I.card

def Present (F : Family) (n j : ℕ) (x y : ℤ) : Prop :=
  ∃ I, Long F n j I ∧ x ∈ I ∧ y ∈ I

def Rich (F : Family) (n j : ℕ) : Prop :=
  ∀ X ⊆ board n, X.card = 3 → ∃ I, Long F n j I ∧ ∃ x ∈ X, x ∈ I

theorem Long.mem (h : Long F n j I) : I ∈ F :=
  step_sub Subset.rfl 1 (mem_filter.mp h.1).1

theorem Long.line (h : Long F n j I) : Line I 1 :=
  byStep_line (F := F) Subset.rfl (mem_filter.mp h.1).1

section
open PairRay

/-- Gap sixty is the unique gap at which maximizing separately for
each divisor is too costly. Retain the actual left margin there. -/
def budget (g l d : ℕ) : ℕ :=
  if g = 60 then
    (if d ≤ l then d.primeFactors.card else 0) +
    (if d ≤ 32-l then d.primeFactors.card else 0)
  else slots 93 g d

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 6000 in
theorem budgets : (∀ g ∈ range 93, g ≠ 60 → exterior 93 g ≤ 24) ∧
    (∀ l ∈ range 33, (∑ d ∈ (60:ℕ).divisors, budget 60 l d) ≤ 24) := by decide +kernel

theorem exact_cost {G : Family} (hf : Good G) (hb : Inside n G) (hu : n ≤ 93)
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

theorem interval_lt (w : Witness F n c W) (hu : n ≤ 93)
    (hi : Long F n j I) (lt : x < y) (hx : x ∈ I) (hy : y ∈ I)
    {G : Family} (sub : G ⊆ F) (sx : Star G x) (sy : Star G y)
    (bad : ∀ T ∈ G, ¬ AP T) : G.card ≤ n-I.card + 24 := by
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
      rw [card_sdiff_of_subset (w.inside hi.mem),card_board]]
    apply count_cert (fun T z => z ∈ T ∧ ¬ Spans T x y z)
    · intro T ht
      obtain ⟨ht,hap⟩ := mem_filter.mp ht
      obtain ⟨z,hz,miss⟩ : ∃ z ∈ T, ¬ Spans T x y z := by
        by_contra! h
        have eq : reach T x y = T := filter_true_of_mem h
        rw [eq] at hap
        exact bad T ht hap
      refine ⟨z,mem_sdiff.mpr ⟨w.inside (sub ht) hz,?_⟩,hz,miss⟩
      intro hz'
      have ne : T ≠ I := fun e => bad T ht (e.symm ▸ hi.line.ap)
      exact miss ⟨T ∩ I,inter_subset_left,w.good (sub ht) hi.mem ne,
        mem_inter.mpr ⟨sx ht,hx⟩,mem_inter.mpr ⟨sy ht,hy⟩,mem_inter.mpr ⟨hz,hz'⟩⟩
    intro T ht S hs z _ h1 h2
    have a := (mem_filter.mp ht).1
    have b := (mem_filter.mp hs).1
    exact w.good.unique (sub a) (sub b) (sx a) (sy a) h1.1 (sx b) (sy b) h2.1 h1.2
  have hx' := w.inside hi.mem hx
  have hy' := w.inside hi.mem hy
  have := mem_board.mp hx'
  have := mem_board.mp hy'
  have hg : g < 93 := by unfold g; omega
  let C := fun d => exts G x y d false ∪ exts G x y d true
  refine le_trans (count_cover (B := g.divisors) C ?_) ?_
  · intro T ht
    obtain ⟨ht,miss⟩ := mem_filter.mp ht
    rcases certificates lt (sx ht) (sy ht) miss with ⟨r,hr⟩ | ⟨r,p,b,hp⟩
    · have atOne : joins I x y 1 := ⟨I,Subset.rfl,hi.line,hx,hy⟩
      exact (ADSharp.forbidden w.good lt (sub ht) hi.mem hr (subray atOne (one_dvd r) hr.dv
        (Nat.pos_of_dvd_of_pos hr.dv (by omega)))).elim
    refine ⟨r,Nat.mem_divisors.mpr ⟨hp.dv,by unfold g; omega⟩,?_⟩
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨ht,p,hp⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,p,hp⟩)
  refine (sum_le_sum fun d _ => exact_cost (w.good.sub sub) (w.inside.sub sub)
    hu lt hx' hy' d).trans ?_
  change (∑ d ∈ g.divisors, budget g (x-1).toNat d) ≤ 24
  by_cases sixty : g = 60
  · rw [sixty]
    exact budgets.2 _ (mem_range.mpr (by unfold g at sixty; omega))
  simpa only [budget,sixty,↓reduceIte,exterior] using budgets.1 g (mem_range.mpr hg) sixty

end

theorem pair (w : Witness F n c W) (_hn : 80 ≤ n) (hu : n ≤ 93)
    (hit : Present F n j x y) (ne : x ≠ y)
    {G : Family} (sub : G ⊆ F) (sx : Star G x) (sy : Star G y)
    (bad : ∀ T ∈ G, ¬ AP T) : G.card ≤ j + 23 := by
  obtain ⟨I,hi,hx,hy⟩ := hit
  have bound : G.card ≤ n-I.card + 24 := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact interval_lt w hu hi lt hx hy sub sx sy bad
    exact interval_lt w hu hi gt hy hx sub sy sx bad
  have := hi.2
  have card := card_le_card (w.inside hi.mem)
  rw [card_board] at card
  omega

theorem cross (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 93)
    (hit : Present F n j x y) (ne : x ≠ y) (Z : Block) :
    (rows (avoidRows F c) x y Z).card ≤ j+23 := by
  apply pair w hn hu hit ne
  · intro T ht
    exact (mem_crooked.mp (mem_avoids.mp (mem_filter.mp ht).1).1).1
  · exact fun _ ht => (mem_filter.mp ht).2.1
  · exact fun _ ht => (mem_filter.mp ht).2.2.1
  exact fun _ ht => (mem_crooked.mp (mem_avoids.mp (mem_filter.mp ht).1).1).2

/-- Select an initial set of contacts and retain the full subtraction
for the residual first-hit estimate. -/
theorem roots (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 93)
    (subP : P ⊆ W) (full : ∀ z ∈ P, Present F n j c z) :
    (crooked (through F c)).card + (n-1-W.card).choose 2 ≤
      P.card*(j+23) + (n-1-P.card).choose 2 := by
  obtain ⟨hw,miss⟩ := mem_avoids.mp w.misses
  let G := crooked (through F c)
  let V := G.filter fun S => Disjoint S P
  let U := G.filter fun S => ∃ z ∈ P, z ∈ S
  have split : G.card ≤ U.card + V.card := by
    apply count_union
    intro S hs
    by_cases hit : ∃ z ∈ P, z ∈ S
    · exact .inl (mem_filter.mpr ⟨hs,hit⟩)
    exact .inr (mem_filter.mpr ⟨hs,disjoint_left.mpr fun z hz hz' => hit ⟨z,hz',hz⟩⟩)
  have sub : G ⊆ through F c := filter_subset ..
  have tot := sub.trans (through_sub F c)
  have star := (star_through F c).sub sub
  have boardW : W ⊆ (board n).erase c := by
    intro z hz
    exact mem_erase.mpr ⟨fun e => miss (e ▸ hz),w.inside hw hz⟩
  have head : U.card ≤ P.card*(j+23) := by
    refine count_cover_le (through G) ?_ _ ?_
    · intro S hs
      obtain ⟨hs,z,hz,hzs⟩ := mem_filter.mp hs
      exact ⟨z,hz,mem_through.mpr ⟨hs,hzs⟩⟩
    intro z hz
    exact pair w hn hu (full z hz) (fun e => miss (e.symm ▸ subP hz))
      ((through_sub G z).trans tot) (star.sub (through_sub G z)) (star_through G z)
      (fun _ ht => (mem_crooked.mp (through_sub G z ht)).2)
  have tail : V.card + (((board n).erase c \ P).card - (W \ P).card).choose 2 ≤
      ((board n).erase c \ P).card.choose 2 := by
    have sv : V ⊆ G := filter_subset ..
    apply PairRay.first_hit (w.good.sub (sv.trans tot)) (star.sub sv)
      (fun e => notMem_erase _ _ (mem_sdiff.mp e).1)
      (fun _ ht => (mem_crooked.mp (sv ht)).2)
    · intro T ht z hz hzc
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨hzc,w.inside (tot (sv ht)) hz⟩,
        disjoint_left.mp (mem_filter.mp ht).2 hz⟩
    · intro z hz
      exact mem_sdiff.mpr ⟨boardW (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩
    intro T ht
    obtain ⟨z,hz,hzt⟩ := w.good.hits hw (tot (sv ht)) (w.good.ne w.many hw)
    exact ⟨z,mem_sdiff.mpr ⟨hz,disjoint_left.mp (mem_filter.mp ht).2 hzt⟩,hzt⟩
  rw [card_sdiff_of_subset (subP.trans boardW),card_sdiff_of_subset subP,
    card_erase_of_mem w.point,card_board] at tail
  have := card_le_card subP
  rw [show n-1-P.card-(W.card-P.card) = n-1-W.card by omega] at tail
  change G.card + _ ≤ _
  omega

theorem shift (n : ℕ) (hn : 2 ≤ n) :
    (n-1).choose 2 = n-2 + (n-2).choose 2 := by
  have grow := Nat.choose_succ_succ (n-2) 1
  rw [show (n-2).succ=n-1 by omega,Nat.choose_one_right] at grow
  exact grow

theorem root_one (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 93)
    (hx : x ∈ W) (hit : Present F n j c x) :
    (crooked (through F c)).card + (n-1-W.card).choose 2 + (n-2) ≤
      (n-1).choose 2 + (j+23) := by
  have price := roots (P := {x}) w hn hu (singleton_subset_iff.mpr hx)
    (j := j) (by simpa using hit)
  rw [card_singleton,one_mul,show n-1-1=n-2 by omega] at price
  have := shift n (by omega)
  omega

theorem root_two (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 93)
    (hx : x ∈ W) (hit : Present F n j c x) (hy : y ∈ W)
    (hit' : Present F n j c y) (ne : x ≠ y) :
    (crooked (through F c)).card + (n-1-W.card).choose 2 + (n-2) + (n-3) ≤
      (n-1).choose 2 + 2*(j+23) := by
  have price := roots (P := {x,y}) w hn hu (insert_subset hx (singleton_subset_iff.mpr hy))
    (j := j) (by simp only [mem_insert,mem_singleton]; rintro z (rfl|rfl) <;> assumption)
  rw [card_insert_of_notMem (by simpa using ne : x ∉ ({y} : Block)),card_singleton,
    show n-1-(1+1)=n-3 by omega] at price
  have grow := shift (n-1) (by omega)
  rw [show n-1-1=n-2 by omega,show n-1-2=n-3 by omega] at grow
  have := shift n (by omega)
  omega

theorem separate {V : Block} {E : ℤ → ℤ → Prop} (g : Graph V E) (ma : Matching E) :
    Separate E := by
  rcases g.classify with h|⟨a,b,z,ab,az,bz,_⟩
  · exact h
  exact (g.ne bz (ma ab az)).elim

/-- If every selected interval misses c, the two unused endpoints
of disjoint edges together with c force a second cross class. -/
theorem crossed (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 93)
    (high : 5 ≤ W.card) (g : Graph ((board n).erase c) (adj F n c))
    (ma : Matching (adj F n c)) (hi : Long F n j I) (hc : c ∉ I) :
    (avoidRows F c).card + (n-4) ≤ 4*(n-4)-4 + (j+23) ∧
    (Rich F n j → (∀ J, Long F n j J → c ∉ J) →
      (avoidRows F c).card + 2*(n-4) ≤ 4*(n-4)-4 + 2*(j+23) + 2) := by
  obtain ⟨a,b,z,t,ab,zt,az,at',bz,bt,ha,hz⟩ :=
    orient g (separate g ma) (avoider_cover w (mem_avoids.mpr ⟨hi.mem,hc⟩))
  let U := avoidRows F c
  let A := rows U a z ∅
  let D := rows U a t {z}
  let H := rows U b z {a}
  let K := rows U b t {a,z}
  have cv := crooked_covers w
  have p := CoreDivisors.price_lt w high
  have ha' : A.card ≤ j+23 := cross w hn hu ⟨I,hi,ha,hz⟩ az ∅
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
  constructor
  · change U.card + _ ≤ _
    omega
  intro rich off
  have bv := mem_erase.mp (g.left (g.flip ab))
  have tv := mem_erase.mp (g.left (g.flip zt))
  have subX : ({b,t,c} : Block) ⊆ board n :=
    insert_subset bv.2 (insert_subset tv.2 (singleton_subset_iff.mpr w.point))
  obtain ⟨J,hj,x,hx,hxj⟩ := rich _ subX (by simp [bt,bv.1,tv.1])
  have cover := avoider_cover w (mem_avoids.mpr ⟨hj.mem,off J hj⟩)
  change U.card + _ ≤ _
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · rcases cover zt with hz'|ht
    · have : H.card ≤ j+23 := cross w hn hu ⟨J,hj,hxj,hz'⟩ bz {a}
      omega
    have : K.card ≤ j+23 := cross w hn hu ⟨J,hj,hxj,ht⟩ bt {a,z}
    omega
  · rcases cover ab with ha''|hb
    · have : D.card ≤ j+23 := cross w hn hu ⟨J,hj,ha'',hxj⟩ at' {z}
      omega
    have : K.card ≤ j+23 := cross w hn hu ⟨J,hj,hb,hxj⟩ bt {a,z}
    omega
  exact (off J hj hxj).elim

/-- Two adjacent edges and an edge missing the common endpoint
give only three classes. The interval covers at least one of them. -/
theorem adjacent (w : Witness F n c W) (hn : 80 ≤ n) (hu : n ≤ 93)
    (high : 5 ≤ W.card) (g : Graph ((board n).erase c) (adj F n c))
    (ma : ¬ Matching (adj F n c)) (hi : Long F n j I) (hc : c ∉ I) :
    (avoidRows F c).card ≤ 2*(n-4) + (j+23) := by
  unfold Matching at ma
  push Not at ma
  obtain ⟨a,b,z,ab,az,bz⟩ := ma
  obtain ⟨d,e,de,ad,ae⟩ := g.avoid a
  let U := avoidRows F c
  let D := rows U a d ∅
  let E := rows U a e ∅
  let B := rows U b z ∅
  have cv := crooked_covers w
  have p := CoreDivisors.price_lt w high
  have hd : D.card ≤ n-4 := p.base ad
  have he : E.card ≤ n-4 := p.base ae
  have hb : B.card ≤ n-4 := p.base bz
  have sub : U ⊆ (D ∪ E) ∪ B := by
    intro S hs
    apply mem_union.mpr
    by_cases sa : a ∈ S
    · left
      rcases cv S hs de with sd|se
      · exact mem_union_left _ (by simp [D,rows,hs,sa,sd])
      exact mem_union_right _ (by simp [E,rows,hs,sa,se])
    have sb := (cv S hs ab).resolve_left sa
    have sz := (cv S hs az).resolve_left sa
    exact Or.inr (by simp [B,rows,hs,sb,sz])
  have h₁ := (card_le_card sub).trans (card_union_le _ _)
  have h₂ := card_union_le D E
  have cover := avoider_cover w (mem_avoids.mpr ⟨hi.mem,hc⟩)
  change U.card ≤ _
  by_cases ha : a ∈ I
  · rcases cover de with dx|ex
    · have : D.card ≤ j+23 := cross w hn hu ⟨I,hi,ha,dx⟩ ad ∅
      omega
    have : E.card ≤ j+23 := cross w hn hu ⟨I,hi,ha,ex⟩ ae ∅
    omega
  have : B.card ≤ j+23 :=
    cross w hn hu ⟨I,hi,(cover ab).resolve_left ha,(cover az).resolve_left ha⟩ bz ∅
  omega

theorem double (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 80 ≤ n) (hu : n ≤ 93) (hm : 5 ≤ W.card) (small : W.card ≤ 10) (rich : Rich F n j) :
    (avoidRows F c).card + (crooked (through F c)).card + (n-1-W.card).choose 2 +
      (smallProgressions F 4).card + 2*(n-4) ≤
      4*(n-4)-4 + (n-1).choose 2 + min W.card (smallProgressions F 4).card + 2*(j+23) + 2 := by
  have hw := (mem_avoids.mp w.misses).1
  have bw := w.inside hw
  have g := graph w r hk (by omega)
  have p := CoreDivisors.price_lt w hm
  have cv := crooked_covers w
  have root := PairRay.rooted w.good w.inside w.point w.misses
  obtain ⟨X,hx,hsize⟩ := exists_subset_card_eq (show 3 ≤ W.card by omega)
  obtain ⟨I,hi,_⟩ := rich X (hx.trans bw) hsize
  by_cases ma : Matching (adj F n c)
  · have triples := (UnequalEnd.all_triples w (by omega) g).trans
      (g.matching_card ma (avoider_cover w w.misses))
    by_cases hit : ∃ a ∈ W, Present F n j c a
    · obtain ⟨a,ha,live⟩ := hit
      obtain ⟨Z,hz,hcard⟩ := exists_subset_card_eq (show 3 ≤ (W.erase a).card by
        rw [card_erase_of_mem ha]; omega)
      obtain ⟨J,hj,b,hb,hbj⟩ := rich Z (hz.trans ((erase_subset _ _).trans bw)) hcard
      by_cases hc : c ∈ J
      · have := root_two w hn hu ha live (mem_erase.mp (hz hb)).2
          ⟨J,hj,hc,hbj⟩ (mem_erase.mp (hz hb)).1.symm
        have := g.total cv p (by omega)
        omega
      have := root_one w hn hu ha live
      have := (crossed w hn hu hm g ma hj hc).1
      omega
    have off (J : Block) (hj : Long F n j J) : c ∉ J := by
      intro hc
      obtain ⟨x,hx,hxj⟩ := w.good.hits hw hj.mem (w.good.ne w.many hw)
      exact hit ⟨x,hx,J,hj,hc,hxj⟩
    have := (crossed w hn hu hm g ma hi (off I hi)).2 rich off
    omega
  have triples := UnequalEnd.regular_triples w (by omega)
  by_cases hc : c ∈ I
  · have count : (avoidRows F c).card ≤ 3*(n-4)-2 :=
      le_of_not_gt fun big => ma (g.matching cv p (by omega) big)
    obtain ⟨x,hx,hxi⟩ := w.good.hits hw hi.mem (w.good.ne w.many hw)
    have := root_one w hn hu hx (show Present F n j c x from ⟨I,hi,hc,hxi⟩)
    omega
  have := adjacent w hn hu hm g ma hi hc
  omega

/-- Choose the threshold from the unused part of the regular
budget. The short initial cases keep the final rounding exact. -/
def cutoff (D : ℕ) : ℕ := if D = 0 then 1 else D/3+2

set_option maxHeartbeats 2000000 in
theorem rounded : ∀ D ∈ range 127,
    2*cutoff D ≤ D+3 ∧ 3*cutoff D ≤ D+6 ∧
    D < (cutoff D+1).choose 2 - (cutoff D-3+1).choose 2 := by decide +kernel

theorem charge (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 80 ≤ n) (hu : n ≤ 86) (hm : W.card = 5) :
    (avoidRows F c).card + (crooked (through F c)).card + (n-1-W.card).choose 2 +
      (regular F).card + (2*n-59) ≤
      4*(n-4)-4 + (n-1).choose 2 + 35 + ADNine.longCost n 5 := by
  let D := (smallProgressions F 5).card + ADNine.longCost n 5 - (regular F).card
  have reg := ADNine.long_bound w (by decide : 2 ≤ 5)
  have short := ADNine.short_bound w (by decide : 4 ≤ 5) hm.ge
  rw [hm,show (5:ℕ).choose 3 = 10 by decide] at short
  have paid : (regular F).card + D ≤
      (smallProgressions F 4).card + 30 + ADNine.longCost n 5 := by
    unfold D
    omega
  by_cases enough : 2*n-59 ≤ D
  · have := ADNine.matching w r hk hm.ge (by omega)
    have := PairRay.rooted w.good w.inside w.point w.misses
    omega
  obtain ⟨cap,small,lack⟩ := rounded D (mem_range.mpr (by omega))
  have rich : Rich F n (cutoff D) := by
    intro X hx size
    by_contra miss
    have claim := ADLongGap.holes w (by decide : 2 ≤ 5) (by omega) (cutoff D)
      (by omega) X hx size (by
        intro I hi len
        exact disjoint_left.mpr fun z hz hz' => miss ⟨I,⟨hi,len⟩,z,hz',hz⟩)
    have low : (cutoff D+1).choose 2 - (cutoff D-3+1).choose 2 ≤ D := by
      change _ ≤ (smallProgressions F 5).card + ADNine.longCost n 5 - (regular F).card
      omega
    exact lack.not_ge low
  have := double w r hk hn (by omega) hm.ge (by omega) rich
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem paid : ∀ i ∈ range 7, let n := 80+i
    1+ADNine.longCost n 5+35+(4*(n-4)-4) ≤
      n+(n-1)/4+UnequalHigh.pairCount (n-1-5)+(2*n-59) := by decide +kernel

theorem lower_five (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 80 ≤ n) (hu : n ≤ 86) (hm : W.card = 5) :
    F.card ≤ szabo n := by
  have pass := paid (n-80) (mem_range.mpr (by omega))
  dsimp only at pass
  rw [show 80+(n-80)=n by omega,UnequalHigh.pair_eq] at pass
  have cost := charge w r hk hn hu hm
  rw [hm] at cost
  have := UnequalHigh.partition w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  omega

end
end Conjectures.Erdos272.Middle.ADDoubleFive

namespace Conjectures.Erdos272.Middle.ADLowerFive
open WorstPoint

theorem five {F : Family} {n : ℕ} {W Y : Block} {c u : ℤ}
    (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 80 ≤ n) (hu : n ≤ 93) (hm : W.card = 5) : F.card ≤ szabo n := by
  by_cases low : n ≤ 86
  · exact ADDoubleFive.lower_five w r hk hn low hm
  exact upper_five w r hk (by omega) hu hm

end Conjectures.Erdos272.Middle.ADLowerFive
