module

public import LeanNext.GramBridgeSeparator

/-!
Each failed label on the left gives one missing ordinary cell for
every sufficiently distant right endpoint. The corresponding count
from the right can share at most one cell per pair of failed labels.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.GramBridge
open Finset CloseRows ShortBound Holes
open scoped BigOperators Classical
noncomputable section

variable {n d : ℕ} {A : Family} {a x y u v : ℤ} {p q : Pair}

private def seen (A : Family) (u v : ℤ) : Prop :=
  ∃ I ∈ A, lo I ≤ u ∧ v ≤ hi I

private theorem weaken (h : seen A x y) (left : x ≤ u) (right : v ≤ y) : seen A u v := by
  obtain ⟨I,hi,hx,hy⟩ := h
  exact ⟨I,hi,hx.trans left,right.trans hy⟩

private def tagL (A : Family) (d : ℕ) (p q : Pair) : Prop :=
  (¬seen A p.1 p.2 ∧ q.1 = p.1 ∧ q.2 = p.2) ∨
  (seen A p.1 p.2 ∧ q.1 = p.1+1 ∧ q.2 = p.2-2*(d:ℤ))

private def tagR (A : Family) (d : ℕ) (p q : Pair) : Prop :=
  (¬seen A p.1 p.2 ∧ q.1 = p.1 ∧ q.2 = p.2) ∨
  (seen A p.1 p.2 ∧ q.1 = p.1+2*(d:ℤ) ∧ q.2 = p.2-1)

private theorem injL {r : Pair} (h : tagL A d p r) (g : tagL A d q r) : p = q := by
  rcases h with hh|hh <;> rcases g with gg|gg
  · exact Prod.ext (by omega) (by omega)
  · exact False.elim (hh.1 (weaken gg.1 (by omega) (by omega)))
  · exact False.elim (gg.1 (weaken hh.1 (by omega) (by omega)))
  exact Prod.ext (by omega) (by omega)

private theorem injR {r : Pair} (h : tagR A d p r) (g : tagR A d q r) : p = q := by
  rcases h with hh|hh <;> rcases g with gg|gg
  · exact Prod.ext (by omega) (by omega)
  · exact False.elim (hh.1 (weaken gg.1 (by omega) (by omega)))
  · exact False.elim (gg.1 (weaken hh.1 (by omega) (by omega)))
  exact Prod.ext (by omega) (by omega)

private theorem column (hd : 0 < d) (h : tagL A d (x,u) p) (g : tagL A d (x,v) q)
    (small : p.2 ≤ q.2+1) (small' : q.2 ≤ p.2+1) : p.1 = q.1 := by
  simp only [tagL] at h g
  rcases h with hh|hh <;> rcases g with gg|gg
  · omega
  · exact False.elim (hh.1 (weaken gg.1 le_rfl (by omega)))
  · exact False.elim (gg.1 (weaken hh.1 le_rfl (by omega)))
  omega

private theorem row (hd : 0 < d) (h : tagR A d (u,y) p) (g : tagR A d (v,y) q)
    (small : p.1 ≤ q.1+1) (small' : q.1 ≤ p.1+1) : p.2 = q.2 := by
  simp only [tagR] at h g
  rcases h with hh|hh <;> rcases g with gg|gg
  · omega
  · exact False.elim (hh.1 (weaken gg.1 (by omega) le_rfl))
  · exact False.elim (gg.1 (weaken hh.1 (by omega) le_rfl))
  omega

private def clash (A : Family) (d : ℕ) (p r : Pair) : Prop :=
  ∃ u v, tagL A d (r.1,u) p ∧ tagR A d (v,r.2) p

private theorem unique {r : Pair} (hd : 0 < d)
    (h : clash A d p r) (g : clash A d q r) : p = q := by
  obtain ⟨i,j,l,r'⟩ := h
  obtain ⟨i',j',l',r''⟩ := g
  have e : p.1 = q.1 := by
    apply column hd l l' <;> simp only [tagR] at r' r'' <;> omega
  exact Prod.ext e (row hd r' r'' (by omega) (by omega))

def cell (I : Block) : Pair := (lo I,hi I)

def missing (n : ℕ) (A : Family) (a : ℤ) :=
  ((Icc 1 a) ×ˢ Icc a (n:ℤ)) \ A.image cell

def badL (_n d : ℕ) (A : Family) (a : ℤ) :=
  (Ico 1 a).filter fun y => ¬Left A d y

def badR (n d : ℕ) (A : Family) (a : ℤ) :=
  (Ioc a (n:ℤ)).filter fun y => ¬Right A d y

private theorem missL (h : Atlas n A a) (hx : x ∈ badL n d A a)
    (hv : v ∈ Icc (a+2*(d:ℤ)) n) :
    ∃ p ∈ missing n A a, tagL A d (x,v) p := by
  obtain ⟨hx,bad⟩ := mem_filter.mp hx
  obtain ⟨loX,ax⟩ := mem_Ico.mp hx
  obtain ⟨va,hiV⟩ := mem_Icc.mp hv
  by_cases good : seen A x v
  · refine ⟨(x+1,v-2*(d:ℤ)),mem_sdiff.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩,
      .inr ⟨good,rfl,rfl⟩⟩
    intro mem
    obtain ⟨I,hI,eq⟩ := mem_image.mp mem
    obtain ⟨J,hj,low,up⟩ := good
    simp only [cell,Prod.mk.injEq] at eq
    have line := h.line hj
    have xj := segment line (lo_mem line.ne) (hi_mem line.ne) low (show x ≤ hi J by omega)
    exact bad ⟨J,hj,xj,I,hI,eq.1,by omega⟩
  refine ⟨(x,v),mem_sdiff.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨loX,ax.le⟩,mem_Icc.mpr ⟨by omega,hiV⟩⟩,?_⟩,.inl ⟨good,rfl,rfl⟩⟩
  intro mem
  obtain ⟨I,hi,eq⟩ := mem_image.mp mem
  simp only [cell,Prod.mk.injEq] at eq
  exact good ⟨I,hi,eq.1.le,eq.2.ge⟩

private theorem missR (h : Atlas n A a) (hu : u ∈ Icc 1 (a-2*(d:ℤ)))
    (hy : y ∈ badR n d A a) :
    ∃ p ∈ missing n A a, tagR A d (u,y) p := by
  obtain ⟨hy,bad⟩ := mem_filter.mp hy
  obtain ⟨ay,hiY⟩ := mem_Ioc.mp hy
  obtain ⟨loU,au⟩ := mem_Icc.mp hu
  by_cases good : seen A u y
  · refine ⟨(u+2*(d:ℤ),y-1),mem_sdiff.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_⟩,
      .inr ⟨good,rfl,rfl⟩⟩
    intro mem
    obtain ⟨I,hi,eq⟩ := mem_image.mp mem
    obtain ⟨J,hj,low,up⟩ := good
    simp only [cell,Prod.mk.injEq] at eq
    have line := h.line hj
    have yj := segment line (lo_mem line.ne) (hi_mem line.ne) (show lo J ≤ y by omega) up
    exact bad ⟨J,hj,yj,I,hi,eq.2,by omega⟩
  refine ⟨(u,y),mem_sdiff.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr ⟨loU,by omega⟩,mem_Icc.mpr ⟨ay.le,hiY⟩⟩,?_⟩,.inl ⟨good,rfl,rfl⟩⟩
  intro mem
  obtain ⟨I,hi,eq⟩ := mem_image.mp mem
  simp only [cell,Prod.mk.injEq] at eq
  exact good ⟨I,hi,eq.1.le,eq.2.ge⟩

theorem rectangles (h : Atlas n A a) (hd : 0 < d) :
    let l := (Icc 1 (a-2*(d:ℤ))).card
    let r := (Icc (a+2*(d:ℤ)) (n:ℤ)).card
    let x := (badL n d A a).card
    let y := (badR n d A a).card
    let m := (missing n A a).card
    x*r ≤ m ∧ l*y ≤ m ∧ x*r+l*y ≤ m+x*y := by
  let M := missing n A a
  let L := badL n d A a ×ˢ Icc (a+2*(d:ℤ)) (n:ℤ)
  let R := Icc 1 (a-2*(d:ℤ)) ×ˢ badR n d A a
  let B := M.filter fun p => ∃ q ∈ L, tagL A d q p
  let C := M.filter fun p => ∃ q ∈ R, tagR A d q p
  have ls : L.card ≤ B.card := by
    apply count_cert (tagL A d)
    · intro q hq
      obtain ⟨x,v⟩ := q
      obtain ⟨hx,hv⟩ := mem_product.mp hq
      obtain ⟨p,hp,t⟩ := missL h hx hv
      exact ⟨p,mem_filter.mpr ⟨hp,(x,v),hq,t⟩,t⟩
    exact fun _ _ _ _ _ _ t u => injL t u
  have rs : R.card ≤ C.card := by
    apply count_cert (tagR A d)
    · intro q hq
      obtain ⟨u,y⟩ := q
      obtain ⟨hu,hy⟩ := mem_product.mp hq
      obtain ⟨p,hp,t⟩ := missR h hu hy
      exact ⟨p,mem_filter.mpr ⟨hp,(u,y),hq,t⟩,t⟩
    exact fun _ _ _ _ _ _ t u => injR t u
  have overlap : (B ∩ C).card ≤ (badL n d A a ×ˢ badR n d A a).card := by
    apply count_cert (clash A d)
    · intro p hp
      obtain ⟨b,c⟩ := mem_inter.mp hp
      obtain ⟨_,⟨x,u⟩,hu,left⟩ := mem_filter.mp b
      obtain ⟨_,⟨v,y⟩,hv,right⟩ := mem_filter.mp c
      exact ⟨(x,y),mem_product.mpr ⟨(mem_product.mp hu).1,(mem_product.mp hv).2⟩,
        u,v,left,right⟩
    exact fun _ _ _ _ _ _ t u => unique hd t u
  have bc : B ⊆ M := filter_subset ..
  have cc : C ⊆ M := filter_subset ..
  have un := card_le_card (union_subset bc cc)
  have ic := card_union_add_card_inter B C
  have bs := card_le_card bc
  have cs := card_le_card cc
  rw [card_product] at overlap
  unfold L at ls
  unfold R at rs
  rw [card_product] at ls rs
  unfold M at un
  exact ⟨ls.trans bs,rs.trans cs,by omega⟩

end
end Conjectures.Erdos272.Middle.GramBridge
