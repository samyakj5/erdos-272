module

public import LeanNext.ADJointMarks

/-! paper/tex/pairs.tex, Lemmas lem:pairs-clipped and lem:pairs-graph.
The shorter side of a gap has at most half of the remaining board.
After debiting the marks on both sides, use the resulting cross-class
bound together with the two-anchor prices on the other three classes. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointBoth
open Finset WorstPoint CoverGraph ReserveGrid PairRay
open ADJointMarks (cost)
open scoped BigOperators Classical
noncomputable section

variable {n L M k t : ℕ} {F G : Family} {W Y I : Block} {c u x y : ℤ}

def Pass (t k : ℕ) : Prop :=
  ∀ g l r, g+l+r < t → cost g l ((82-g)/2) + cost g r (82-g) ≤ k

set_option maxHeartbeats 1600000 in
theorem interval_lt (w : Witness F n c W) (hu : n ≤ 83)
    (hi : I ∈ visitors F c 1) (small : I.card ≤ t) (pass : Pass t k) (lt : x < y)
    (hx : x ∈ I) (hy : y ∈ I) (sub : G ⊆ avoidRows F c)
    (sx : Star G x) (sy : Star G y) : G.card + 1 ≤ n-I.card + k := by
  have step := (mem_avoids.mp hi).1
  have mem := step_sub (F := F) Subset.rfl 1 step
  have line := byStep_line (F := F) Subset.rfl step
  have sf : G ⊆ F := fun _ ht => (mem_crooked.mp (mem_avoids.mp (sub ht)).1).1
  let g := (y-x).natAbs
  let l := (x-lo I).toNat
  let r := (Conjectures.Erdos272.hi I-y).toNat
  let U := G.filter fun T => AP (reach T x y)
  let V := G.filter fun T => ¬ AP (reach T x y)
  let A := ADJointOuter.used G n c I x y
  have part : U.card + V.card = G.card :=
    card_filter_add_card_filter_not (fun T => AP (reach T x y))
  have privateCount : U.card + A.card + 1 ≤ n-I.card := ADJointOuter.private_points w hi hx hy sub sx sy
  suffices V.card ≤ k + A.card by omega
  have width := line.width
  rw [Nat.cast_one,mul_one] at width
  have := lo_le hx
  have := le_hi hy
  have hl : g+l+r < t := by unfold l r g; omega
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
  have bx := mem_board.mp (w.inside mem hx)
  have by' := mem_board.mp (w.inside mem hy)
  have south (i : ℕ) (s : (x-1).toNat ≤ i) :
      (∑ d ∈ g.divisors, (exts G x y d false).card) ≤
        cost g l i + (ADJointMarks.part A x y false).card :=
    ADJointMarks.side w hi lt hx hy sub false l rfl s
  have north (i : ℕ) (s : ((n:ℤ)-y).toNat ≤ i) :
      (∑ d ∈ g.divisors, (exts G x y d true).card) ≤
        cost g r i + (ADJointMarks.part A x y true).card :=
    ADJointMarks.side w hi lt hx hy sub true r rfl s
  have both := ADJointMarks.parts lt A
  have cover (d : ℕ) (_hd : d ∈ g.divisors) : (C d).card ≤
      (exts G x y d false).card + (exts G x y d true).card := card_union_le _ _
  have sum := sum_le_sum cover
  rw [sum_add_distrib] at sum
  by_cases left : (x-1).toNat ≤ (82-g)/2
  · have := south _ left
    have := north (82-g) (by unfold g; omega)
    have := pass g l r hl
    omega
  have := south (82-g) (by unfold g; omega)
  have := north ((82-g)/2) (by unfold g at *; omega)
  have := pass g r l (by omega)
  omega

theorem first (w : Witness F n c W) (hu : n ≤ 83) (hi : I ∈ visitors F c 1)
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
    (high : 5 ≤ W.card) (hu : n ≤ 83)
    (price : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (hi : I ∈ visitors F c 1) (long : L < I.card)
    (pass : Pass t k) (fit : I.card ≤ t) :
    (avoidRows F c).card ≤ 3*M-2 ∨
    (avoidRows F c).card ≤ 3*M-4 + (n-(L+1)) + (k-1) := by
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

end
end Conjectures.Erdos272.Middle.ADJointBoth
