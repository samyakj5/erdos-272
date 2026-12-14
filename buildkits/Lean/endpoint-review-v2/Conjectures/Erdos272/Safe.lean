module

public import Conjectures.Erdos272.Redirect

/-! An interval reaching a reserved pair has enough covered pairs on its long side. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

variable {n d e k : ℕ} {S T U : Block} {F G : Family} {a b c x y z : ℤ}


variable {l r u : ℕ} {p : Pair} {A : Family} {Q : Pool}

theorem Grid.right_covered (h : Grid Q l r) (hp : p ∈ prim 0 r) :
    p ∈ bills Q l r := by
  obtain ⟨ha,hb,hlt,hc⟩ := mem_prim.mp hp
  obtain ⟨q,hq,he⟩ := h.right
  have := mem_box.mp (h.cells hq)
  rw [mem_marks] at ha hb
  exact h.charge hq (by omega) (by omega) hlt ha.1 hb.1 hc

theorem right_many (hu : 1 ≤ u) (hl : l ≤ u) (hr : 16*u ≤ r) :
    (box l r).card + u*r ≤ (prim 0 r).card := by
  have hh := prim_density 0 r
  rw [zero_add] at hh
  rw [card_box]
  have h1 : 16*(u*r) ≤ r*r := by nlinarith [Nat.mul_le_mul_right r hr]
  have h2 : l*r ≤ u*r := Nat.mul_le_mul_right _ hl
  have h3 : 16*r ≤ r*r := by nlinarith [Nat.mul_le_mul_right r (show 16 ≤ r by omega)]
  rw [sq] at hh
  omega

theorem Band.long_indices (h : Band n k c) (hs : Slice A c d)
    (hg : Grid (cells A c d) l r) (hb : Inside n A)
    (hp : p ∈ tokens A c d) (ha : Across n k c p) :
    1 ≤ k/d ∧ l ≤ k/d ∧ 16*(k/d) ≤ r := by
  obtain ⟨U,hU,hm⟩ := mem_covered.mp (mem_tokens.mp hp).1
  obtain ⟨hx,hy,_⟩ := mem_links.mp hm
  have hv := hs.line hU
  have hc := hs.star hU
  have hd := hv.pos
  have h1 := hv.sep hc hx ha.1
  have h2 := ha.2.1
  have h3 := ha.2.2.1
  have h4 := h.low
  have h5 := h.edge
  have h6 := h.room
  have h7 := (hs.bounds hb hg).1
  simp only [pix,mul_neg,← sub_eq_add_neg] at h7
  have h8 : ↑(l*d) = (d:ℤ)*l := by rw [Nat.cast_mul,mul_comm]
  have h9 : 1 ≤ k/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  refine ⟨h9,(Nat.le_div_iff_mul_le hd).mpr (by omega),?_⟩
  obtain ⟨i,_,hi',he⟩ := hv.mem_cell hc hy
  have hm' : cell c d U ∈ cells A c d := mem_image_of_mem _ hU
  have hr := hi'.trans (mem_box.mp (hg.cells hm')).2.2
  have hu := (pix_le (c := c) hd).mpr hr
  rw [he,pix] at hu
  have hr' : 16*k ≤ r*d := by
    have : ↑(r*d) = (d:ℤ)*r := by rw [Nat.cast_mul,mul_comm]
    omega
  apply le_of_mul_le_mul_right _ hd
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left 16 (Nat.div_mul_le_self _ _)).trans hr'

theorem Band.safe (h : Band n k c) (hb : Inside n G) (F : Family) :
    Safe n G c (gates F n k c) := by
  intro d hd A hA hs hq
  have hpos : 0 < d := (mem_Icc.mp hd).1
  obtain ⟨p,hp⟩ := hq
  obtain ⟨hp,ha⟩ := mem_inter.mp hp
  have hn : A.Nonempty := by
    obtain ⟨S,hS,_⟩ := mem_covered.mp (mem_tokens.mp hp).1
    exact ⟨S,hS⟩
  obtain ⟨l,r,hg⟩ := hs.grid hn
  obtain ⟨hu,hl,hr⟩ := h.long_indices hs hg (hb.sub hA) hp (gate_across ha)
  let R := Icc (1:ℤ) ↑(k/d) ×ˢ Icc (1:ℤ) ↑r
  have cR : R.card = k/d*r := by simp only [R,card_product,Int.card_Icc,add_sub_cancel_right,Int.toNat_natCast]
  have sub : prim 0 r \ R ⊆ bills (cells A c d) l r :=
    fun _ ht => hg.right_covered (mem_sdiff.mp ht).1
  have he : (prim 0 r \ R).card ≤ (tokens A c d \ gates F n k c).card := by
    apply count_inj (expandPair c d) _ (fun _ _ _ _ h => pair_inj c hpos h)
    intro q hq
    refine mem_sdiff.mpr ⟨hs.lift hpos (sub hq),?_⟩
    intro hq'
    have hx : pix c d q.1 ≤ k := (gate_across hq').2.1
    obtain ⟨hm,hn,hlt,_⟩ := mem_prim.mp (mem_sdiff.mp hq).1
    rw [mem_marks] at hm hn
    have hx' : q.1.toNat ≤ k/d := by
      rw [Nat.le_div_iff_mul_le hpos]
      apply Int.ofNat_le.mp
      rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega),mul_comm]
      unfold pix at hx
      have := h.low
      omega
    exact (mem_sdiff.mp hq).2 (mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩)
  have h0 := card_le_card hg.cells
  rw [hs.count] at h0
  have h1 := right_many hu hl hr
  have h2 := card_le_card_sdiff_add_card (s := prim 0 r) (t := R)
  omega

end
end Conjectures.Erdos272
