module

public import Conjectures.Erdos272.PairRayGateBase

/-! Charging rooted progressions to primitive pairs outside the reserved interval endpoints. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace GatePay
open scoped Classical

variable {n d e k l r q : ℕ} {c a b x y z t p : ℤ} {S T U B C : Block}
variable {F G A : Family} {V Q : Pool} {i j : Pair}

private theorem sieve_short : ∀ w ∈ range 26,
    (w+1)*(w+1)/4 + (∑ a ∈ sieve w, (w/a).choose 2) ≤ w.choose 2 + 1 := by
  set_option maxHeartbeats 1000000 in
    set_option maxRecDepth 4000 in decide +kernel

theorem grid_density (l r : ℕ) :
    (l+r+1)*(l+r+1)/4 ≤ (prim l r).card+1 := by
  by_cases h : 26 ≤ l+r
  · have h1 : 25 * ((l+r+1)*(l+r+1)) ≤ 27 * (l+r)^2 := by nlinarith
    have h2 := prim_density l r
    omega
  have h1 := bad_cover l r
  have h2 : (∑ a ∈ sieve (l+r), (pairs (mults l r a)).card)
      ≤ ∑ a ∈ sieve (l+r), ((l+r)/a).choose 2 := by
    apply sum_le_sum
    intro a ha
    rw [card_pairs]
    exact Nat.choose_le_choose 2 (mults_le' (by have := sieve_lb ha; omega))
  have h3 := sieve_short (l+r) (mem_range.mpr (by omega))
  omega

def crossBox (l r q : ℕ) : Pool := Icc (-(l:ℤ)) q ×ˢ Icc ((q:ℤ)+1) r

theorem crossBox_card (hq : q < r) (l : ℕ) :
    (crossBox l r q).card ≤ (prim l r).card + 1 := by
  rw [crossBox,card_product,Int.card_Icc,Int.card_Icc]
  rw [show ((q:ℤ)+1- -↑l).toNat = l+q+1 by omega,
      show ((r:ℤ)+1-(↑q+1)).toNat = r-q by omega]
  have h := product_bound (l+q+1) (r-q)
  rw [show l+q+1+(r-q)=l+r+1 by omega] at h
  exact h.trans (grid_density l r)

/-- On the scaled grid, all actual endpoint cells reach past q. Endpoints of
reserved intervals cross this same cut in the opposite part of the rectangle. -/
structure AcrossGrid (V : Pool) (l r q : ℕ) : Prop extends Grid V l r where
  reaches : ∀ i ∈ V, (q:ℤ) < i.2

theorem AcrossGrid.card_lt (h : AcrossGrid V l r q) : q < r := by
  obtain ⟨i,hi,he⟩ := h.right
  have := h.reaches _ hi
  omega

theorem AcrossGrid.cells_sub (h : AcrossGrid V l r q) : V ⊆ crossBox l r q := by
  intro i hi
  have := mem_box.mp (h.cells hi)
  have := h.reaches _ hi
  exact mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩

theorem AcrossGrid.absent (h : AcrossGrid V l r q) (hi : i ∈ prim l r \ bills V l r) :
    i ∈ crossBox l r q \ V ∧ i.1 < 0 := by
  obtain ⟨hb,hv,hx,_⟩ := h.toGrid.absent hi
  rw [mem_box] at hb
  obtain ⟨j,hj,hj'⟩ := h.left
  have hjq := h.reaches _ hj
  have hy : (q : ℤ) < i.2 := by
    by_contra! hn
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,j,hj,by omega⟩)
  exact ⟨mem_sdiff.mpr ⟨mem_product.mpr
    ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩,hv⟩,hx⟩

theorem AcrossGrid.gain (h : AcrossGrid V l r q)
    (hq : ∀ i ∈ Q, 0 < i.1 ∧ i.1 ≤ q ∧ (q:ℤ) < i.2)
    (hne : ((q:ℤ),(q:ℤ)+1) ∉ Q) :
    V.card ≤ (bills V l r \ Q).card := by
  let P := bills V l r \ Q
  let X := prim l r \ P
  let u : Pair := (q,(q:ℤ)+1)
  have hu : u ∉ V := by
    intro hh
    have := h.long _ hh
    unfold u at this
    dsimp only at this
    omega
  have hin : ∀ i ∈ X, i ∈ crossBox l r q \ V ∧ i ≠ u := by
    intro i hi
    obtain ⟨him,hout⟩ := mem_sdiff.mp hi
    by_cases hb : i ∈ bills V l r
    · have hin : i ∈ Q := by
        by_contra hn
        exact hout (mem_sdiff.mpr ⟨hb,hn⟩)
      obtain ⟨h1,h2,h3⟩ := hq _ hin
      have hm := mem_marks.mp (mem_prim.mp him).2.1
      have hne' : i ∉ V := by
        intro hv
        have := mem_box.mp (h.cells hv)
        omega
      exact ⟨mem_sdiff.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩,hne'⟩,fun he => hne (show u ∈ Q from he ▸ hin)⟩
    obtain ⟨hm,hn⟩ := h.absent (mem_sdiff.mpr ⟨him,hb⟩)
    exact ⟨hm,fun he => by rw [he] at hn; dsimp [u] at hn; omega⟩
  have h0 := h.card_lt
  have hux : u ∉ X := fun he => (hin _ he).2 rfl
  have hu' : u ∈ crossBox l r q \ V := mem_sdiff.mpr
    ⟨mem_product.mpr ⟨mem_Icc.mpr (by dsimp [u]; omega),mem_Icc.mpr (by dsimp [u]; omega)⟩,hu⟩
  have hw := card_le_card (insert_subset hu' (show X ⊆ crossBox l r q \ V from
    fun _ he => (hin _ he).1))
  rw [card_insert_of_notMem hux] at hw
  have h1 := card_sdiff_add_card_eq_card h.cells_sub
  have h2 : X.card + P.card = (prim l r).card :=
    card_sdiff_add_card_eq_card ((sdiff_subset ..).trans (filter_subset ..))
  have h3 := crossBox_card h0 l
  change V.card ≤ P.card
  omega

theorem Cut.regular_pay (h : Cut F n c a) (hf : Good F) (hs : Slice A c d)
    (hsub : A ⊆ through F c) (hd : 0 < d) :
    A.card ≤ (tokens A c d \ openings F n c).card := by
  by_cases ha : A.Nonempty
  · obtain ⟨l,r,hg⟩ := hs.grid ha
    obtain ⟨q,hq,hq'⟩ := cut_index hd h.pos
    let V := cells A c d
    have hx : AcrossGrid V l r q := by
      refine ⟨hg,?_⟩
      intro i hi
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hi
      apply (pix_lt (c := c) hd).mp
      rw [(hs.line hS).pix_hi (hs.star hS)]
      exact hq.trans_lt (h.reaches _ (hsub hS))
    let M := openings F n c
    let Q := (bills V l r).filter fun i => expandPair c d i ∈ M
    have hcross : ∀ i ∈ Q, 0 < i.1 ∧ i.1 ≤ q ∧ (q:ℤ) < i.2 := by
      intro i hi
      have hm := (mem_filter.mp hi).2
      obtain ⟨h1,h2⟩ := h.across _ hm
      have h3 := open_start hm
      change pix c d i.1 ≤ a at h1
      change a < pix c d i.2 at h2
      change c < pix c d i.1 at h3
      have h4 := (pix_lt (c := c) hd).mp (h1.trans_lt hq')
      have h5 := (pix_lt (c := c) hd).mp (hq.trans_lt h2)
      have h6 := (pix_lt (c := c) (x := 0) hd).mp (by rw [pix_zero]; exact h3 :
        pix c d 0 < pix c d i.1)
      omega
    have hne : ((q:ℤ),(q:ℤ)+1) ∉ Q := by
      intro hm
      obtain ⟨S,hS⟩ := ha
      exact no_opening hf (through_sub _ _ (hsub hS)) (hs.star hS) (hs.line hS)
        (hs.star hS) (q:ℤ) (fun _ ht _ => ht) (mem_filter.mp hm).2
    rw [← hs.count]
    apply le_trans (hx.gain hcross hne)
    apply count_inj (expandPair c d)
    · intro i hi
      obtain ⟨hb,hn⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨hs.lift hd hb,fun he => hn (mem_filter.mpr ⟨hb,he⟩)⟩
    · exact fun _ _ _ _ he => pair_inj c hd he
  · simp [not_nonempty_iff_eq_empty.mp ha]

end GatePay

end
end Conjectures.Erdos272
