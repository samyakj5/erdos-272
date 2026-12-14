module

public import Conjectures.Erdos272.Totals

/-! Filling the rectangle of endpoint choices. Every uncovered charge uses a different missing cell. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k t c p : ℕ} {S T U B C : Block} {F G A : Family} {x y z : ℤ}

variable {l r m : ℕ} {P Q V : Pool} {u v : Pair}


def slab (l m r : ℕ) : Pool := Icc (-(l:ℤ)) 0 ×ˢ Icc (m:ℤ) (r:ℤ)
def Sees (V : Pool) (u : Pair) : Prop := ∃ v ∈ V, v.1 ≤ u.1 ∧ u.2 ≤ v.2

theorem mem_slab : u ∈ slab l m r ↔
    (-(l:ℤ) ≤ u.1 ∧ u.1 ≤ 0) ∧ (m ≤ u.2 ∧ u.2 ≤ r) := by
  simp [slab]

theorem slab_size (hm : m ≤ r) (l : ℕ) :
    (slab l m r).card ≤ l*(r-m)+(l+r+1) := by
  rw [slab,card_product,Int.card_Icc,Int.card_Icc]
  rw [show ((0:ℤ)+1- -↑l).toNat = l+1 by omega,
    show ((r:ℤ)+1-↑m).toNat = r-m+1 by omega]
  rw [add_mul,mul_add,one_mul,mul_one]
  omega

theorem Grid.unseen (h : Grid V l r) (hm : ∀ v ∈ V, (m:ℤ) ≤ v.2)
    (hu : u ∈ pairs (marks l r)) (hn : ¬ Sees V u) : u ∈ slab l m r \ V := by
  obtain ⟨hx,hy,hlt⟩ := mem_pairs.mp hu
  rw [mem_marks] at hx hy
  have hu' : u ∉ V := fun hv => hn ⟨u,hv,le_rfl,le_rfl⟩
  have h1 : u.1 < 0 := by
    by_contra! hh
    obtain ⟨v,hv,he⟩ := h.right
    have := mem_box.mp (h.cells hv)
    exact hn ⟨_,hv,by omega⟩
  have h2 : (m:ℤ) < u.2 := by
    by_contra! hh
    obtain ⟨v,hv,he⟩ := h.left
    have := hm v hv
    exact hn ⟨_,hv,by omega⟩
  exact mem_sdiff.mpr ⟨mem_slab.mpr (by omega),hu'⟩

theorem Grid.fill (h : Grid V l r) (hm : ∀ v ∈ V, (m:ℤ) ≤ v.2)
    (hs : P ⊆ pairs (marks l r)) (f : Pair → Pair) (hi : Function.Injective f)
    (hc : ∀ u ∈ P, Sees V u → f u ∈ Q) :
    V.card + P.card ≤ l*(r-m)+(l+r+1)+Q.card := by
  classical
  have hr : m ≤ r := by
    obtain ⟨v,hv,he⟩ := h.right
    have := hm v hv; omega
  have hv : V ⊆ slab l m r := by
    intro v hv
    have hh := mem_box.mp (h.cells hv)
    exact mem_slab.mpr ⟨hh.1,hm v hv,hh.2.2⟩
  have ha : (P.filter (Sees V)).card ≤ Q.card := by
    apply count_inj f
    · exact fun u hu => hc u (mem_filter.mp hu).1 (mem_filter.mp hu).2
    exact fun _ _ _ _ he => hi he
  have hb : P.filter (fun u => ¬ Sees V u) ⊆ slab l m r \ V :=
    fun _ hu => h.unseen hm (hs (mem_filter.mp hu).1) (mem_filter.mp hu).2
  have := card_le_card hb
  have := card_filter_add_card_filter_not (s := P) (Sees V)
  have := card_sdiff_add_card_eq_card hv
  have := slab_size hr l
  omega

structure Frame (A : Family) (c p d l m r : ℕ) : Prop where
  slice : Slice A c d
  grid : Grid (cells A c d) l r
  stop : ∀ v ∈ cells A c d, (m:ℤ) ≤ v.2
  pivot : (p:ℤ) ≤ pix c d m

theorem Slice.frame (h : Slice A c d) (hp : Pivot A p) (ha : A.Nonempty) :
    ∃ l m r, Frame A c p d l m r := by
  obtain ⟨l,r,hg⟩ := h.grid ha
  obtain ⟨u,hu,hmin⟩ := exists_min_image (cells A c d) Prod.snd (ha.image _)
  have he : (u.2.toNat:ℤ) = u.2 := Int.toNat_of_nonneg (mem_box.mp (hg.cells hu)).2.1
  refine ⟨l,u.2.toNat,r,h,hg,fun v hv => he.symm ▸ hmin v hv,?_⟩
  rw [he]
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hu
  rw [(h.line hs).pix_hi (h.star hs)]
  exact (hp hs).2

theorem Frame.order (h : Frame A c p d l m r) : m ≤ r := by
  obtain ⟨v,hv,he⟩ := h.grid.right
  have := h.stop v hv; omega

theorem Frame.widths (h : Frame A c p d l m r) (hb : Inside n A) :
    l*d ≤ c ∧ (r-m)*d ≤ n-p ∧ (l+r)*d < n := by
  have hx := h.slice.bounds hb h.grid
  have hp := h.pivot
  unfold pix at hx hp
  refine ⟨?_,?_,hx.2.2⟩
  · apply Int.ofNat_le.mp
    rw [Nat.cast_mul]
    linarith only [hx.1]
  · have he : p+(r-m)*d ≤ n := by
      apply Int.ofNat_le.mp
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h.order]
      linarith only [hx.2.1,hp]
    omega

theorem Frame.occupied (h : Frame A c p d l m r) (hd : 0 < d)
    (hu : u ∈ pairs (marks l r)) (hs : Sees (cells A c d) u) :
    expandPair c d u ∈ covered A c := by
  obtain ⟨hx,hy,hl⟩ := mem_pairs.mp hu
  obtain ⟨v,hv,h1,h2⟩ := hs
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hv
  have hL := h.slice.line hS
  have hc := h.slice.star hS
  have he : ∀ i : ℤ, i ≠ 0 → pix c d i ≠ (c:ℤ) :=
    fun i hi e => hi (pix_inj _ hd (e.trans (pix_zero ..).symm))
  exact mem_covered.mpr ⟨S,hS,mem_links.mpr ⟨(hL.pix_iff hc).mpr ⟨h1,by omega⟩,
    (hL.pix_iff hc).mpr ⟨by omega,h2⟩,he _ (mem_marks.mp hx).1,he _ (mem_marks.mp hy).1,
    (pix_lt hd).mpr hl⟩⟩

end
end Conjectures.Erdos272
