module

public import LeanNext.OpeningCharge

/-! paper/tex/pairs.tex, the crossing rectangle in the proof of
lem:pairs-ordinary and the first charge of eq:pairs-two in prop:pairs-long.
Strengthen the 11:10 count for a prescribed cut by retaining the cells
with positive left index. In the corner nearest the cut, even a primitive
pair cannot represent an opening, by the first avoidance minimum. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.OpeningStrip
open Finset WorstPoint GatePay
open scoped BigOperators Classical
noncomputable section

variable {F A : Family} {B : Block} {n d l r q e p : ℕ} {c : ℤ} {V Q : Pool}

/-- Rows through the centre have nonpositive left index. -/
theorem row_cap (h : AcrossGrid V l r q) : V.card ≤ (l+1)*(r-q) := by
  let R : Pool := Icc (-(l:ℤ)) 0 ×ˢ Icc ((q:ℤ)+1) r
  have sub : V ⊆ R := by
    intro i hi
    have := mem_box.mp (h.cells hi)
    have := h.reaches _ hi
    exact mem_product.mpr ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩
  have bound := card_le_card sub
  unfold R at bound
  rw [card_product,Int.card_Icc,Int.card_Icc,
    show ((0:ℤ)+1- -↑l).toNat = l+1 by omega,
    show ((r:ℤ)+1-(↑q+1)).toNat = r-q by omega] at bound
  exact bound

private def corner (q r e : ℕ) : Pool :=
  Icc ((q:ℤ)+1-↑(min q e)) q ×ˢ Icc ((q:ℤ)+1) ((q:ℤ)+↑(min (r-q) e))

private theorem corner_card (q r e : ℕ) :
    (corner q r e).card = min q e * min (r-q) e := by
  rw [corner,card_product,Int.card_Icc,Int.card_Icc,
    show ((q:ℤ)+1-(↑q+1-↑(min q e))).toNat = min q e by omega,
    show ((q:ℤ)+↑(min (r-q) e)+1-(↑q+1)).toNat = min (r-q) e by omega]

/-- A positive-index pair crossing the cut but separated by at most
twice e cannot be among the openings if 2ed is at most the height. -/
theorem opening_width (w : Witness F n c B) {i : Pair}
    (h : expandPair c d i ∈ openings F n c) (hd : 0 < d) :
    2 * ((B.card/(2*d) : ℕ) : ℤ) < i.2 - i.1 := by
  have ha := open_start h
  have hm := open_mem h
  dsimp only [expandPair] at ha hm
  have avoid : Ioo (pix c d i.1) (pix c d i.2) ∈ avoids F c := by
    refine mem_avoids.mpr ⟨hm,?_⟩
    intro hc
    exact (mem_Ioo.mp hc).1.not_ge ha.le
  have lo := w.lower _ avoid
  rw [Int.card_Ioo] at lo
  have two := w.two
  by_contra! small
  have bound := mul_le_mul_of_nonneg_left small (show (0 : ℤ) ≤ d by omega)
  have div := Int.ofNat_le.mpr (Nat.div_mul_le_self B.card (2*d))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at div
  have width : pix c d i.2 - pix c d i.1 ≤ (B.card : ℤ) := by
    unfold pix
    linarith only [bound,div]
  omega

/-- The strip of q positive left indices saves one unit per cell.
The short corner additionally saves ten units per cell because it
is unavailable even for missing primitive pairs. -/
theorem grid_gain (h : AcrossGrid V l r q)
    (cross : ∀ i ∈ Q, 0 < i.1 ∧ i.1 ≤ q ∧ (q:ℤ) < i.2)
    (wide : ∀ i ∈ Q, 2*(e:ℤ) < i.2-i.1) :
    11*V.card + q*(r-q) + 10*(min q e)*(min (r-q) e) ≤
      10*(bills V l r \ Q).card + OpeningCharge.fee (l+r) + 11 := by
  let P := bills V l r \ Q
  let X := prim l r \ P
  have pos := h.card_lt
  have corner_sub : corner q r e ⊆ crossBox l r q \ V := by
    intro i hi
    obtain ⟨x,y⟩ := mem_product.mp hi
    rw [mem_Icc] at x y
    refine mem_sdiff.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩,?_⟩
    intro vi
    have := mem_box.mp (h.cells vi)
    omega
  have missing (i : Pair) (hi : i ∈ X) :
      i ∈ crossBox l r q \ V ∧ i ∉ corner q r e := by
    obtain ⟨him,hout⟩ := mem_sdiff.mp hi
    by_cases hb : i ∈ bills V l r
    · have hin : i ∈ Q := by
        by_contra hn
        exact hout (mem_sdiff.mpr ⟨hb,hn⟩)
      obtain ⟨h1,h2,h3⟩ := cross _ hin
      have hm := mem_marks.mp (mem_prim.mp him).2.1
      have outside : i ∉ V := by
        intro hv
        have := mem_box.mp (h.cells hv)
        omega
      refine ⟨mem_sdiff.mpr ⟨mem_product.mpr
        ⟨mem_Icc.mpr (by omega),mem_Icc.mpr (by omega)⟩,outside⟩,?_⟩
      intro hc
      have width := wide i hin
      obtain ⟨x,y⟩ := mem_product.mp hc
      rw [mem_Icc] at x y
      omega
    obtain ⟨hm,hn⟩ := h.absent (mem_sdiff.mpr ⟨him,hb⟩)
    refine ⟨hm,?_⟩
    intro hc
    have := mem_Icc.mp (mem_product.mp hc).1
    omega
  have dis : Disjoint X (corner q r e) :=
    disjoint_left.mpr fun i hi => (missing i hi).2
  have sub : X ∪ corner q r e ⊆ crossBox l r q \ V :=
    union_subset (fun i hi => (missing i hi).1) corner_sub
  have used := card_le_card sub
  rw [card_union_of_disjoint dis,corner_card] at used
  have complement := card_sdiff_add_card_eq_card h.cells_sub
  have splitX : X.card + P.card = (prim l r).card :=
    card_sdiff_add_card_eq_card ((sdiff_subset ..).trans (filter_subset ..))
  have area : (crossBox l r q).card = (l+q+1)*(r-q) := by
    rw [crossBox,card_product,Int.card_Icc,Int.card_Icc,
      show ((q:ℤ)+1- -↑l).toNat = l+q+1 by omega,
      show ((r:ℤ)+1-(↑q+1)).toNat = r-q by omega]
  have bound := product_bound (l+q+1) (r-q)
  rw [show l+q+1+(r-q)=l+r+1 by omega,← area] at bound
  rw [show l+q+1 = (l+1)+q by omega,Nat.add_mul] at area
  have cap := row_cap h
  have density := OpeningCharge.density l r
  change 11*V.card + q*(r-q) + 10*(min q e)*(min (r-q) e) ≤
    10*P.card + OpeningCharge.fee (l+r) + 11
  rw [Nat.mul_assoc 10]
  omega

private theorem offset (hd : 0 < d) (ha : c < c+p-1) :
    pix c d ((p-1)/d : ℕ) ≤ c+p-1 ∧
    c+p-1 < pix c d ((((p-1)/d : ℕ) : ℤ)+1) := by
  have pos : 1 ≤ p := by omega
  have l := Int.ofNat_le.mpr (Nat.div_mul_le_self (p-1) d)
  have r := Int.ofNat_lt.mpr (Nat.lt_div_mul_add (a := p-1) hd)
  rw [Nat.cast_mul,Nat.cast_sub pos,Nat.cast_one] at l
  rw [Nat.cast_sub pos,Nat.cast_one,Nat.cast_add,Nat.cast_mul] at r
  unfold pix
  constructor <;> linarith

private theorem extents (hc : c ∈ board n) (hd : 0 < d)
    (left : 1 ≤ pix c d (-(l:ℤ))) (right : pix c d r ≤ n) :
    l ≤ (c-1).toNat/d ∧ r ≤ (n-c.toNat)/d := by
  have := mem_board.mp hc
  unfold pix at left right
  constructor
  · apply (Nat.le_div_iff_mul_le hd).mpr
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Int.toNat_of_nonneg (by omega)]
    linarith
  · apply (Nat.le_div_iff_mul_le hd).mpr
    apply Int.ofNat_le.mp
    rw [Nat.cast_mul,Nat.cast_sub (show c.toNat ≤ n by omega),
      Int.toNat_of_nonneg (by omega)]
    linarith

/-- For the actual slice one can retain its reached height v, and
therefore the entire short-corner saving, even if the cut is not
attained by one of the open intervals. -/
theorem slice (cut : Cut F n c (c+p-1)) (w : Witness F n c B) (hs : Slice A c d)
    (sub : A ⊆ through F c) (hd : 0 < d) :
    let q := (p-1)/d
    let e := B.card/(2*d)
    ∃ v : ℕ, v ≤ (n-c.toNat)/d-q ∧ A.card ≤ ((c-1).toNat/d+1)*v ∧
      11*A.card + (q*v + 10*(min q e)*(min v e)-11) ≤
        10*(tokens A c d \ openings F n c).card + OpeningCharge.rate n d := by
  let q := (p-1)/d
  let e := B.card/(2*d)
  by_cases ha : A.Nonempty
  · obtain ⟨l,r,hg⟩ := hs.grid ha
    obtain ⟨hl,hr,hn⟩ := hs.bounds (w.inside.sub (sub.trans (through_sub F c))) hg
    obtain ⟨left,right⟩ := extents w.point hd hl hr
    obtain ⟨hq,hq'⟩ := offset hd cut.pos
    let V := cells A c d
    have hx : AcrossGrid V l r q := by
      refine ⟨hg,?_⟩
      intro i hi
      obtain ⟨S,hS,rfl⟩ := mem_image.mp hi
      apply (pix_lt (c := c) hd).mp
      rw [(hs.line hS).pix_hi (hs.star hS)]
      exact hq.trans_lt (cut.reaches _ (sub hS))
    have count : V.card = A.card := hs.count
    refine ⟨r-q,Nat.sub_le_sub_right right q,?_,?_⟩
    · rw [← count]
      exact (row_cap hx).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right left 1))
    let Q := (bills V l r).filter fun i => expandPair c d i ∈ openings F n c
    have cross : ∀ i ∈ Q, 0 < i.1 ∧ i.1 ≤ q ∧ (q:ℤ) < i.2 := by
      intro i hi
      have hm := (mem_filter.mp hi).2
      obtain ⟨h1,h2⟩ := cut.across _ hm
      have h3 := open_start hm
      change pix c d i.1 ≤ c+p-1 at h1
      change c+p-1 < pix c d i.2 at h2
      change c < pix c d i.1 at h3
      have h4 := (pix_lt (c := c) hd).mp (h1.trans_lt hq')
      have h5 := (pix_lt (c := c) hd).mp (hq.trans_lt h2)
      have h6 := (pix_lt (c := c) (x := 0) hd).mp (by rw [pix_zero]; exact h3 :
        pix c d 0 < pix c d i.1)
      change 0 < i.1 ∧ i.1 ≤ (((p-1)/d : ℕ) : ℤ) ∧ (((p-1)/d : ℕ) : ℤ) < i.2
      omega
    have wide : ∀ i ∈ Q, 2*(e:ℤ) < i.2-i.1 := by
      intro i hi
      exact opening_width w (mem_filter.mp hi).2 hd
    have lifted : (bills V l r \ Q).card ≤ (tokens A c d \ openings F n c).card := by
      apply count_inj (expandPair c d)
      · intro i hi
        obtain ⟨hp,ho⟩ := mem_sdiff.mp hi
        exact mem_sdiff.mpr ⟨hs.lift hd hp,fun he => ho (mem_filter.mpr ⟨hp,he⟩)⟩
      exact fun _ _ _ _ he => pair_inj c hd he
    have cost : OpeningCharge.fee (l+r) ≤ OpeningCharge.rate n d := by
      have room : ∀ k ≤ l+r, ReserveGrid.room n k d = 1 := fun k hk =>
        ite_eq_left (lt_of_le_of_lt (Nat.mul_le_mul_right _ hk) hn)
      have h2 := room 2 (ReserveGrid.grid_long hg)
      unfold OpeningCharge.fee OpeningCharge.rate
      split
      · omega
      have h4 := room 4 (by omega)
      split
      · omega
      have h6 := room 6 (by omega)
      omega
    have extra := grid_gain hx cross wide
    rw [count] at extra
    have base := OpeningCharge.slice cut w.good w.inside hs sub hd
    change 11*A.card + (q*(r-q) + 10*(min q e)*(min (r-q) e)-11) ≤ _
    omega
  refine ⟨0,Nat.zero_le _,?_,?_⟩ <;> simp [not_nonempty_iff_eq_empty.mp ha]

end
end Conjectures.Erdos272.Middle.OpeningStrip
