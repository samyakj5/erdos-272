module

public import Conjectures.Erdos272.Grid

/-! Rescaling a progression through a specified centre and lifting pairs back to the board. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {p q : Pair} {l r : ℕ}

def pix (c : ℤ) (d : ℕ) (x : ℤ) : ℤ := c + d*x
def idx (c : ℤ) (d : ℕ) (x : ℤ) : ℤ := (x-c)/d
def cell (c : ℤ) (d : ℕ) (S : Block) : Pair := (idx c d (lo S),idx c d (hi S))
def expandPair (c : ℤ) (d : ℕ) (p : Pair) : Pair := (pix c d p.1, pix c d p.2)
def spanStep (c : ℤ) (p : Pair) := Int.gcd (p.1-c) (p.2-c)
def tokens (F : Family) (c : ℤ) (d : ℕ) : Pool :=
  (covered F c).filter fun p => spanStep c p = d

@[simp] theorem mem_tokens : p ∈ tokens F c d ↔ p ∈ covered F c ∧ spanStep c p = d := by
  rw [tokens,mem_filter]

@[simp] theorem pix_zero (c : ℤ) (d : ℕ) : pix c d 0 = c := by simp [pix]
theorem pix_le (hd : 0 < d) : pix c d x ≤ pix c d y ↔ x ≤ y := by
  simp only [pix,add_le_add_iff_left, mul_le_mul_iff_right₀ (show (0:ℤ) < d by omega)]
theorem pix_lt (hd : 0 < d) : pix c d x < pix c d y ↔ x < y := by
  simp only [pix,add_lt_add_iff_left,mul_lt_mul_iff_right₀ (show (0:ℤ) < d by omega)]

theorem pix_inj (c : ℤ) (hd : 0 < d) : Function.Injective (pix c d) := by
  intro x y he
  exact le_antisymm ((pix_le hd).mp he.le) ((pix_le hd).mp he.ge)

theorem pair_inj (c : ℤ) (hd : 0 < d) : Function.Injective (expandPair c d) := by
  intro p q he
  exact Prod.ext (pix_inj c hd (congrArg Prod.fst he)) (pix_inj c hd (congrArg Prod.snd he))

theorem pix_idx (h : (d:ℤ) ∣ x-c) : pix c d (idx c d x) = x := by
  rw [pix,idx,Int.mul_ediv_cancel' h]
  omega

theorem idx_pix (hd : 0 < d) : idx c d (pix c d x) = x := by
  rw [idx,pix,add_sub_cancel_left,Int.mul_ediv_cancel_left _ (by omega)]

theorem Line.pix_lo (h : Line S d) (hc : c ∈ S) :
    pix c d (cell c d S).1 = lo S := pix_idx (h.divides hc (lo_mem h.ne))

theorem Line.pix_hi (h : Line S d) (hc : c ∈ S) :
    pix c d (cell c d S).2 = hi S := pix_idx (h.divides hc (hi_mem h.ne))

theorem Line.cell_inj (h : Line S d) (h' : Line T d) (hc : c ∈ S) (hc' : c ∈ T)
    (he : cell c d S = cell c d T) : S = T := by
  apply h.ext h'
  · rw [← h.pix_lo hc,← h'.pix_lo hc',he]
  · rw [← h.pix_hi hc,← h'.pix_hi hc',he]

theorem Line.pix_iff (h : Line S d) (hc : c ∈ S) :
    pix c d x ∈ S ↔ (cell c d S).1 ≤ x ∧ x ≤ (cell c d S).2 := by
  rw [h.mem_iff hc,← h.pix_lo hc,← h.pix_hi hc,pix_le h.pos,pix_le h.pos]
  simp [pix]

theorem Line.cell_zero (h : Line S d) (hc : c ∈ S) :
    (cell c d S).1 ≤ 0 ∧ 0 ≤ (cell c d S).2 := by
  exact (h.pix_iff hc).mp (by simpa using hc)

theorem Line.cell_width (h : Line S d) (hc : c ∈ S) :
    (cell c d S).2 - (cell c d S).1 = (S.card:ℤ) - 1 := by
  have hw := h.width
  rw [← h.pix_hi hc, ← h.pix_lo hc,pix,pix] at hw
  apply mul_right_cancel₀ (show (d:ℤ) ≠ 0 by have := h.pos; omega)
  linarith

theorem Line.mem_cell (h : Line S d) (hc : c ∈ S) (hx : x ∈ S) :
    ∃ t, (cell c d S).1 ≤ t ∧ t ≤ (cell c d S).2 ∧ pix c d t = x := by
  have he := pix_idx (h.divides hc hx)
  exact ⟨_, ((h.pix_iff hc).mp (he.symm ▸ hx : pix c d (idx c d x) ∈ S)).1,
    ((h.pix_iff hc).mp (by rw [he]; exact hx)).2, he⟩

structure Slice (F : Family) (c : ℤ) (d : ℕ) : Prop where
  line : ∀ ⦃S⦄, S ∈ F → Line S d
  star : Star F c
  size : ∀ ⦃S⦄, S ∈ F → 3 ≤ S.card

def cells (F : Family) (c : ℤ) (d : ℕ) : Pool := F.image (cell c d)

theorem Slice.count (h : Slice F c d) : (cells F c d).card = F.card := by
  rw [cells,card_image_iff.mpr]
  exact fun S hs T ht he => (h.line hs).cell_inj (h.line ht) (h.star hs) (h.star ht) he

theorem Slice.grid (h : Slice F c d) (hf : F.Nonempty) :
    ∃ l r, Grid (cells F c d) l r := by
  let U := cells F c d
  have hu : U.Nonempty := hf.image _
  have hz (p : Pair) (hp : p ∈ U) : p.1 ≤ 0 ∧ 0 ≤ p.2 ∧ p.1+2 ≤ p.2 := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
    have h0 := (h.line hs).cell_zero (h.star hs)
    have h1 := (h.line hs).cell_width (h.star hs)
    have h2 := h.size hs
    omega
  obtain ⟨x,hx,hl⟩ := exists_min_image U Prod.fst hu
  obtain ⟨y,hy,hr⟩ := exists_max_image U Prod.snd hu
  have h1 := hz x hx
  have h2 := hz y hy
  refine ⟨(-x.1).toNat,y.2.toNat,?_,fun p hp => (hz p hp).2.2,⟨x,hx,by omega⟩,⟨y,hy,by omega⟩⟩
  intro p hp
  have h3 := hz p hp
  have h4 := hl _ hp
  have h5 := hr _ hp
  exact mem_box.mpr (by omega)

theorem Slice.bounds (h : Slice F c d) (hb : Inside n F) (hg : Grid (cells F c d) l r) :
    1 ≤ pix c d (-(l:ℤ)) ∧ pix c d r ≤ n ∧ (l+r)*d < n := by
  obtain ⟨x,hx,hl⟩ := hg.left
  obtain ⟨y,hy,hr⟩ := hg.right
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hx
  obtain ⟨T,ht,rfl⟩ := mem_image.mp hy
  have lo' := ((h.line hs).bounds (hb hs)).1
  have hi' := ((h.line ht).bounds (hb ht)).2.1
  rw [← (h.line hs).pix_lo (h.star hs),hl] at lo'
  rw [← (h.line ht).pix_hi (h.star ht),hr] at hi'
  refine ⟨lo',hi',?_⟩
  apply Int.ofNat_lt.mp
  rw [Nat.cast_mul,Nat.cast_add]
  unfold pix at lo' hi'
  linarith

theorem Slice.lift (h : Slice F c d) (hd : 0 < d)
    (hp : p ∈ bills (cells F c d) l r) : expandPair c d p ∈ tokens F c d := by
  obtain ⟨hp,q,hq,hx,hy⟩ := mem_filter.mp hp
  obtain ⟨hm,hn,hlt,hg⟩ := mem_prim.mp hp
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hq
  have hs' := h.line hs
  have hc := h.star hs
  refine mem_tokens.mpr ⟨mem_covered.mpr ⟨S,hs,mem_links.mpr ?_⟩,?_⟩
  · have he : ∀ i : ℤ, i ≠ 0 → pix c d i ≠ c :=
      fun i hi e => hi (pix_inj c hd (e.trans (pix_zero c d).symm))
    exact ⟨(hs'.pix_iff hc).mpr ⟨hx,by omega⟩,(hs'.pix_iff hc).mpr ⟨by omega,hy⟩,
      he _ (mem_marks.mp hm).1,he _ (mem_marks.mp hn).1,(pix_lt hd).mpr hlt⟩
  · simp [spanStep,expandPair,pix,Int.gcd_mul_left,hg]

theorem Slice.bill_le (h : Slice F c d) (hd : 0 < d) (l r : ℕ) :
    (bills (cells F c d) l r).card ≤ (tokens F c d).card :=
  count_inj (expandPair c d) (fun _ => h.lift hd) fun _ _ _ _ he => pair_inj c hd he

end
end Conjectures.Erdos272
