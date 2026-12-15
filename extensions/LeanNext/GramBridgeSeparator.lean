module

public import LeanNext.SevenBridgeThird
public import Conjectures.Erdos272.AtollVisible

/-!
A separator for rows with at most two labels. At an interior point
left of the pivot we ask for two ordinary intervals. The first
contains the point. The second starts one unit to the right, and
its right endpoint is at least two core steps inside the first.
A symmetric test applies on the other side. Unless the exterior
can hide most of the core, at least one label fails its test.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset CloseRows ShortBound Holes
open scoped BigOperators Classical
noncomputable section

variable {n k d : ℕ} {G H A : Family} {S J Z : Block} {a x y z : ℤ}

def Left (A : Family) (d : ℕ) (y : ℤ) : Prop :=
  ∃ J ∈ A, y ∈ J ∧ ∃ I ∈ A, lo I = y+1 ∧ hi I+2*(d:ℤ) ≤ hi J

def Right (A : Family) (d : ℕ) (z : ℤ) : Prop :=
  ∃ J ∈ A, z ∈ J ∧ ∃ I ∈ A, hi I = z-1 ∧ lo J+2*(d:ℤ) ≤ lo I

def failed (n d : ℕ) (A : Family) (a : ℤ) :=
  (board n).filter fun y => ¬ ((y < a ∧ Left A d y) ∨ (a < y ∧ Right A d y))

theorem extendRight (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (small : (exterior n A).card < (k-6)*d ∨ 4 ≤ (core S ∩ region A).card) (hs : S ∈ H)
    (hy : y ∈ fringe S) (left : y < a) (hj : J ∈ A) (yj : y ∈ J) :
    hi J < hi (core S) := by
  by_contra! low
  have mid : a ∈ region A := mem_region.mpr ⟨J,hj,l.atlas.centre hj⟩
  have cap := Atoll.side_cost l h sub hs hy (Atoll.left_solid l.atlas mid)
  have bound : core S ∩ away n A y ⊆ Atoll.leftPart n A a := by
    intro x hx
    obtain ⟨xp,away⟩ := mem_inter.mp hx
    obtain ⟨xb,miss⟩ := mem_away.mp away
    have lt : x < y := by
      by_contra! le
      exact miss J hj yj (segment (l.atlas.line hj) yj (hi_mem (l.atlas.line hj).ne)
        le ((le_hi xp).trans low))
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨xb,?_⟩,by omega⟩
    intro vis
    obtain ⟨I,hi,xi⟩ := mem_region.mp vis
    exact miss I hi (segment (l.atlas.line hi) xi (l.atlas.centre hi) lt.le left.le) xi
  rcases small with small|big
  case inr =>
    have vis : core S ∩ region A ⊆ core S \ away n A y := by
      intro u hu
      obtain ⟨up,reg⟩ := mem_inter.mp hu
      exact mem_sdiff.mpr ⟨up,fun miss =>
        (mem_sdiff.mp (mem_filter.mp (bound (mem_inter.mpr ⟨up,miss⟩))).1).2 reg⟩
    have max := outside_card l.good l.inside subset_union_right (fun _ hI => l.atlas.line hI)
      (mem_union_left A (sub hs)) (l.crooked (sub hs)) (core_longest (h.ne hs)) (h.line hs) hy
    have pay := (card_le_card vis).trans (max.trans (Nat.add_le_add_right (h.count hs) 1))
    omega
  have payy := cap bound
  rw [show k-2*2-2 = k-6 by omega] at payy
  have := Atoll.sides n A a
  omega

theorem extendLeft (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (small : (exterior n A).card < (k-6)*d ∨ 4 ≤ (core S ∩ region A).card) (hs : S ∈ H)
    (hz : z ∈ fringe S) (right : a < z) (hj : J ∈ A) (zj : z ∈ J) :
    lo (core S) < lo J := by
  by_contra! low
  have mid : a ∈ region A := mem_region.mpr ⟨J,hj,l.atlas.centre hj⟩
  have cap := Atoll.side_cost l h sub hs hz (Atoll.right_solid l.atlas mid)
  have bound : core S ∩ away n A z ⊆ Atoll.rightPart n A a := by
    intro x hx
    obtain ⟨xp,away⟩ := mem_inter.mp hx
    obtain ⟨xb,miss⟩ := mem_away.mp away
    have lt : z < x := by
      by_contra! le
      exact miss J hj zj (segment (l.atlas.line hj) (lo_mem (l.atlas.line hj).ne) zj
        (low.trans (lo_le xp)) le)
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨xb,?_⟩,by omega⟩
    intro vis
    obtain ⟨I,hi,xi⟩ := mem_region.mp vis
    exact miss I hi (segment (l.atlas.line hi) (l.atlas.centre hi) xi right.le lt.le) xi
  rcases small with small|big
  case inr =>
    have vis : core S ∩ region A ⊆ core S \ away n A z := by
      intro u hu
      obtain ⟨up,reg⟩ := mem_inter.mp hu
      exact mem_sdiff.mpr ⟨up,fun miss =>
        (mem_sdiff.mp (mem_filter.mp (bound (mem_inter.mpr ⟨up,miss⟩))).1).2 reg⟩
    have max := outside_card l.good l.inside subset_union_right (fun _ hI => l.atlas.line hI)
      (mem_union_left A (sub hs)) (l.crooked (sub hs)) (core_longest (h.ne hs)) (h.line hs) hz
    have pay := (card_le_card vis).trans (max.trans (Nat.add_le_add_right (h.count hs) 1))
    omega
  have payz := cap bound
  rw [show k-2*2-2 = k-6 by omega] at payz
  have := Atoll.sides n A a
  omega

private theorem occupied (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (hs : S ∈ H) (hy : y ∈ fringe S) (hj : J ∈ A) (yj : y ∈ J)
    (hx : x ∈ core S) (nx : x+d ∈ core S) (low : lo J ≤ x) (high : x+d ≤ hi J) :
    ∃ w ∈ fringe S, x < w ∧ w < x+d := by
  have hd := h.step_pos
  have line := l.atlas.line hj
  have lj := lo_mem line.ne
  have uj := hi_mem line.ne
  exact pay_gap l.good (mem_union_left A (sub hs)) (l.crooked (sub hs))
    (core_longest (h.ne hs)) (h.line hs) hy hx nx (mem_union_right G hj) line
    (segment line lj uj low (by omega)) (segment line lj uj (by omega) high) yj

private theorem atMostTwo {u v w : ℤ} (h : Batch n k 2 d Z H) (hs : S ∈ H)
    (hu : u ∈ fringe S) (hv : v ∈ fringe S) (hw : w ∈ fringe S)
    (lt : u < v) (lt' : v < w) : False := by
  have sub : ({u,v,w} : Block) ⊆ fringe S :=
    insert_subset hu (insert_subset hv (singleton_subset_iff.mpr hw))
  have card : ({u,v,w} : Block).card = 3 := by
    rw [card_insert_of_notMem (by simp [lt.ne,(lt.trans lt').ne]),card_pair lt'.ne]
  have cap : (fringe S).card ≤ 2 := h.count hs
  have := card_le_card sub
  omega

private theorem forward (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (small : (exterior n A).card < (k-6)*d ∨ 4 ≤ (core S ∩ region A).card) (hs : S ∈ H)
    (hy : y ∈ fringe S) (left : y < a) (good : Left A d y) :
    ∃ z ∈ fringe S, y < z ∧ ∃ J ∈ A, y ∈ J ∧ z+2*(d:ℤ) ≤ hi J := by
  obtain ⟨J,hj,yj,I,hi,low,up⟩ := good
  obtain ⟨z,hz,zi⟩ := l.good.hits (mem_union_left A (sub hs)) (mem_union_right G hi)
    (h.ne hs)
  have yz := lo_le zi
  have zy := le_hi zi
  refine ⟨z,mem_sdiff.mpr ⟨hz,?_⟩,by omega,J,hj,yj,by omega⟩
  intro zp
  have last := extendRight l h sub small hs hy left hj yj
  have first := lo_le yj
  have lp := h.line hs
  have zp' := lp.next zp (hi_mem lp.ne) (by omega)
  have zp'' := lp.next zp' (hi_mem lp.ne) (by omega)
  obtain ⟨u,hu,xu,ux⟩ := occupied l h sub hs hy hj yj zp zp' (by omega) (by omega)
  obtain ⟨v,hv,xv,_⟩ := occupied l h sub hs hy hj yj zp' zp'' (by omega) (by omega)
  exact atMostTwo h hs hy hu hv (by omega) (by omega)

private theorem backward (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (small : (exterior n A).card < (k-6)*d ∨ 4 ≤ (core S ∩ region A).card) (hs : S ∈ H)
    (hz : z ∈ fringe S) (right : a < z) (good : Right A d z) :
    ∃ y ∈ fringe S, y < z ∧ ∃ J ∈ A, z ∈ J ∧ lo J+2*(d:ℤ) ≤ y := by
  obtain ⟨J,hj,zj,I,hi,up,low⟩ := good
  obtain ⟨y,hy,yi⟩ := l.good.hits (mem_union_left A (sub hs)) (mem_union_right G hi)
    (h.ne hs)
  have yz := le_hi yi
  have zy := lo_le yi
  refine ⟨y,mem_sdiff.mpr ⟨hy,?_⟩,by omega,J,hj,zj,by omega⟩
  intro yp
  have first := extendLeft l h sub small hs hz right hj zj
  have last := le_hi zj
  have lp := h.line hs
  have yp' := lp.prev (lo_mem lp.ne) yp (by omega)
  have yp'' := lp.prev (lo_mem lp.ne) yp' (by omega)
  have h1 : y-(d:ℤ)+(d:ℤ) ∈ core S := by simpa using yp
  have h2 : y-(d:ℤ)-d+d ∈ core S := by simpa using yp'
  obtain ⟨u,hu,xu,ux⟩ := occupied l h sub hs hz hj zj yp' h1 (by omega) (by omega)
  obtain ⟨v,hv,_,vx⟩ := occupied l h sub hs hz hj zj yp'' h2 (by omega) (by omega)
  exact atMostTwo h hs hv hu hz (by omega) (by omega)

theorem separated_aux (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (small : (exterior n A).card < (k-6)*d ∨ 4 ≤ (core S ∩ region A).card) (hs : S ∈ H) :
    ∃ y ∈ failed n d A a, y ∈ fringe S := by
  by_contra! no
  have passed (x : ℤ) (hx : x ∈ fringe S) :
      (x < a ∧ Left A d x) ∨ (a < x ∧ Right A d x) := by
    by_contra miss
    exact no x (mem_filter.mpr ⟨h.inside hs (mem_sdiff.mp hx).1,miss⟩) hx
  have ne := card_pos.mp (h.positive hs)
  let y := lo (fringe S)
  let z := hi (fringe S)
  have hy : y ∈ fringe S := lo_mem ne
  have hz : z ∈ fringe S := hi_mem ne
  have left : y < a ∧ Left A d y := by
    refine (passed y hy).resolve_right ?_
    rintro ⟨right,g⟩
    obtain ⟨x,hx,lt,_⟩ := backward l h sub small hs hy right g
    exact lt.not_ge (lo_le hx)
  have right : a < z ∧ Right A d z := by
    refine (passed z hz).resolve_left ?_
    rintro ⟨ll,g⟩
    obtain ⟨x,hx,lt,_⟩ := forward l h sub small hs hz ll g
    exact lt.not_ge (le_hi hx)
  obtain ⟨x,hx,lt,J,hj,yj,up⟩ := forward l h sub small hs hy left.1 left.2
  have xz : x = z := by
    refine le_antisymm (le_hi hx) (le_of_not_gt ?_)
    intro lt'
    exact atMostTwo h hs hy hx hz lt lt'
  subst x
  obtain ⟨u,hu,lt',I,hI,zi,down⟩ := backward l h sub small hs hz right.1 right.2
  have bottom := extendLeft l h sub small hs hz right.1 hI zi
  have top := extendRight l h sub small hs hy left.1 hj yj
  have uLow : y ≤ u := lo_le hu
  have uy : u = y := by
    refine le_antisymm (le_of_not_gt ?_) uLow
    intro lt''
    exact atMostTwo h hs hy hu hz lt'' lt'
  subst u
  let K := (core S).filter fun x => z < x
  have lp := h.line hs
  have kn : K.Nonempty := ⟨hi (core S),mem_filter.mpr ⟨hi_mem lp.ne,by omega⟩⟩
  obtain ⟨xp,zx⟩ := mem_filter.mp (lo_mem kn)
  have close : lo K ≤ z+(d:ℤ) := by
    by_contra! far
    have prev := lp.prev (lo_mem lp.ne) xp (by omega)
    have less : lo K ≤ lo K-d := lo_le (mem_filter.mpr ⟨prev,by omega⟩ : lo K-d ∈ K)
    have := lp.pos
    omega
  change lo K ∈ core S at xp
  change z < lo K at zx
  have next := lp.next xp (hi_mem lp.ne) (by omega)
  have low := lo_le yj
  obtain ⟨w,hw,xw,_⟩ := occupied l h sub hs hy hj yj xp next (by omega) (by omega)
  have : w ≤ z := le_hi hw
  omega

theorem separated (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (small : (exterior n A).card < (k-6)*d) (hs : S ∈ H) :
    ∃ y ∈ failed n d A a, y ∈ fringe S :=
  separated_aux l h sub (.inl small) hs

theorem separated_visible (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (hs : S ∈ H) (visible : 4 ≤ (core S ∩ region A).card) :
    ∃ y ∈ failed n d A a, y ∈ fringe S :=
  separated_aux l h sub (.inr visible) hs

end
end Conjectures.Erdos272.Middle.GramBridge
