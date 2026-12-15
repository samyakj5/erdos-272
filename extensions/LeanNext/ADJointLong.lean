module

public import LeanNext.PairWindow
public import LeanNext.UnequalHigh

/-!
Count omitted cells at both corners of an aligned visitor rectangle.
The long corner receives one cell for each pair x < y in [0,j],
where j is clipped by the two side lengths and the excess over the
longest allowed visitor. These cells are disjoint from all the short
cells and all actual visitors.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointLong
open Finset WorstPoint ReserveGrid PairCells
open scoped Classical
noncomputable section

variable {F : Family} {W : Block} {n d L : ℕ} {c α p q β : ℤ}

def cut (α p q β : ℤ) (L : ℕ) :=
  min (min ((p-α).toNat + 1) ((β-q).toNat + 1)) ((β-α+1).toNat - L)

private theorem long_corner_price (low : α ≤ p) (mid : p ≤ q) (high : q ≤ β) (L : ℕ) :
    UnequalHigh.pairCount (cut α p q β L + 1) ≤
      ((ReserveGrid.rect α p q β).filter fun e => e.1 + (L : ℤ) < e.2 + 1).card := by
  let j := cut α p q β L
  let V : Block := Icc 0 (j : ℤ)
  have count : (pairs V).card = UnequalHigh.pairCount (j+1) := by
    have size : V.card = j+1 := by unfold V; rw [Int.card_Icc]; omega
    rw [card_pairs,size,UnequalHigh.pair_eq]
  change UnequalHigh.pairCount (j+1) ≤ _
  rw [← count]
  apply count_inj (fun e => (α + e.1, β - (j : ℤ) + e.2))
  · intro e he
    obtain ⟨hx,hy,lt⟩ := mem_pairs.mp he
    have x := mem_Icc.mp hx
    have y := mem_Icc.mp hy
    have order := low.trans (mid.trans high)
    have first : j ≤ (p-α).toNat + 1 :=
      (min_le_left ..).trans (min_le_left ..)
    have second : j ≤ (β-q).toNat + 1 :=
      (min_le_left ..).trans (min_le_right ..)
    have width : j ≤ (β-α+1).toNat - L := min_le_right ..
    rw [mem_filter,ReserveGrid.mem_rect]
    dsimp only
    omega
  intro e _ f _ eq
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  dsimp only at x y
  exact Prod.ext (by omega) (by omega)

theorem grid (w : Witness F n c W) (act : Aligned F c d)
    (low : α ≤ p) (mid : p ≤ q) (high : q ≤ β) (lo : W.card ≤ L)
    (sub : cells (visitors F c d) c d ⊆ ReserveGrid.rect α p q β)
    (short : shortCells p q W.card ⊆ ReserveGrid.rect α p q β)
    (limit : ∀ S ∈ visitors F c d, S.card ≤ L) :
    (visitors F c d).card + (shortCells p q W.card).card +
      UnequalHigh.pairCount (cut α p q β L + 1) ≤ (ReserveGrid.rect α p q β).card := by
  let V := cells (visitors F c d) c d
  let T := shortCells p q W.card
  let H := (ReserveGrid.rect α p q β).filter fun e => e.1 + (L : ℤ) < e.2 + 1
  have lower : LongEnough V W.card := visitor_lengths act w.lower
  have upper (e : Pair) (he : e ∈ V) : e.2 + 1 ≤ e.1 + (L : ℤ) := by
    obtain ⟨S,hs,rfl⟩ := mem_image.mp he
    have ht := visitors_sub _ _ _ hs
    have line := byStep_line (F := F) Subset.rfl ht
    have length : (cell c d S).2 - (cell c d S).1 = (S.card : ℤ) - 1 := by
      have hw := line.width
      have ep := (act S ht).endpoints line
      rw [← ep.2,← ep.1,pix,pix] at hw
      apply mul_right_cancel₀ (show (d : ℤ) ≠ 0 by have := line.pos; omega)
      linarith
    have := limit S hs
    omega
  have apart : Disjoint V T := by
    apply disjoint_left.mpr
    intro e hv ht
    have := lower e hv
    have := mem_short.mp ht
    omega
  have far : Disjoint (V ∪ T) H := by
    apply disjoint_left.mpr
    intro e he hh
    have over := (mem_filter.mp hh).2
    rcases mem_union.mp he with hv|ht
    · exact over.not_ge (upper e hv)
    have := mem_short.mp ht
    omega
  have room : V ∪ T ∪ H ⊆ ReserveGrid.rect α p q β :=
    union_subset (union_subset sub short) (filter_subset ..)
  have area := card_le_card room
  rw [card_union_of_disjoint far,card_union_of_disjoint apart] at area
  have long : UnequalHigh.pairCount (cut α p q β L + 1) ≤ H.card :=
    long_corner_price low mid high L
  rw [← act.card_visitors]
  exact (Nat.add_le_add_left long _).trans area

theorem bound (w : Witness F n c W) (act : Aligned F c 1)
    (low : α ≤ p) (mid : p ≤ q) (high : q ≤ β) (lo : W.card ≤ L)
    (sub : cells (visitors F c 1) c 1 ⊆ ReserveGrid.rect α p q β)
    (short : shortCells p q W.card ⊆ ReserveGrid.rect α p q β)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    (visitors F c 1).card + (shortCells p q W.card).card +
      UnequalHigh.pairCount (cut α p q β L + 1) ≤ (ReserveGrid.rect α p q β).card :=
  grid w act low mid high lo sub short limit

end
end Conjectures.Erdos272.Middle.ADJointLong
