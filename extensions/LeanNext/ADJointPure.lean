module

public import LeanNext.ADFront
public import LeanNext.ADPure
public import LeanNext.CoverGraph

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-two.
In a through-only step, pay for the primitive pairs at weight 100.
The additional weight 15 is needed only on actual cells. In
particular the three possible triples can be charged separately
to the graph count. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointPure
open Finset WorstPoint ReserveGrid
open StarIntervalTable (scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {n l r d g w v : ℕ} {c : ℤ}

def bonus (w : ℕ) : ℕ :=
  if 4 ≤ w then 3 else if 3 ≤ w then 2 else if 2 ≤ w then 1 else 0

def fee (w : ℕ) := ADPure.rate w - 15*bonus w

def tiny (F : Family) (c : ℤ) (d : ℕ) :=
  ((roots F c d).filter fun S => S.card = 3).card

theorem fee_mono (h : v ≤ w) : fee v ≤ fee w := by
  induction h with
  | refl => exact le_rfl
  | @step i _ ih =>
    refine ih.trans ?_
    by_cases low : i < 4
    · have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases cases with rfl|rfl|rfl|rfl <;> decide
    have a := ADPure.rate_mono (Nat.le_succ i)
    have b : 4 ≤ i := by omega
    have c : 4 ≤ i.succ := by omega
    simp only [fee,bonus,ite_eq_left b,ite_eq_left c]
    omega

private def largeBox (l r : ℕ) :=
  (((PairFlags.longBox l r).erase (-2,0)).erase (-1,1)).erase (0,2)

private def size (l r : ℕ) :=
  (l+1)*(r+1)-1-(if 0 < l then 1 else 0)-(if 0 < r then 1 else 0)

private def large (l r : ℕ) :=
  size l r - (if 2 ≤ l then 1 else 0) - (if 0 < l ∧ 0 < r then 1 else 0) -
    (if 2 ≤ r then 1 else 0)

private theorem erased (U : Pool) (p : Pair) :
    (U.erase p).card = U.card - (if p ∈ U then 1 else 0) := by
  by_cases hp : p ∈ U
  · rw [card_erase_of_mem hp,ite_eq_left hp]
  rw [erase_eq_of_notMem hp,ite_eq_right hp,Nat.sub_zero]

private theorem large_count (l r : ℕ) : (largeBox l r).card = large l r := by
  have a : (-2,0) ∈ PairFlags.longBox l r ↔ 2 ≤ l := by
    simp [PairFlags.longBox,mem_box]
  have b : (-1,1) ∈ (PairFlags.longBox l r).erase (-2,0) ↔ 0 < l ∧ 0 < r := by
    simp [PairFlags.longBox,mem_box]
    omega
  have c : (0,2) ∈ ((PairFlags.longBox l r).erase (-2,0)).erase (-1,1) ↔ 2 ≤ r := by
    simp [PairFlags.longBox,mem_box]
  rw [largeBox,erased,erased,erased,PairFlags.long_count,large,size]
  simp only [a,b,c]

private theorem prim_bound (h : l+r ≤ 86) : StarIntervalTable.root l r ≤ (prim l r).card := by
  have diag (i : ℕ) (hi : i ≤ 574) : Plane.atCell i i / 2 = StarInterval.same 0 i := by
    rw [Plane.verified Plane.checked hi hi, StarInterval.same, StarInterval.rectangle_eq]
    simp only [Plane.pref, StarInterval.ordered, StarInterval.stripe, Nat.zero_add]
  have hl : l ≤ 574 := by omega
  have hr : r ≤ 574 := by omega
  have val := StarInterval.root_lower l r h
  rw [StarInterval.rootPrice,ite_eq_left h] at val
  rw [StarIntervalTable.root,diag l hl,diag r hr,Plane.verified Plane.checked hl hr]
  exact val

private def rectangle (l r : ℕ) : Bool :=
  decide (100*size l r + 15*large l r ≤ 100*StarIntervalTable.root l r + fee (l+r))

private def row (w : ℕ) := scan (fun i => rectangle i (w-i)) (w+1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem verified : scan row 87 = true := by decide +kernel

private theorem through (h : l+r ≤ w) (hu : w ≤ 86) :
    100*(PairFlags.longBox l r).card + 15*(largeBox l r).card ≤
      100*(prim l r).card + fee w := by
  have active := scan_sound verified (show l+r < 87 by omega)
  have pass : rectangle l (l+r-l) = true :=
    scan_sound (f := fun i => rectangle i (l+r-i)) active (show l < l+r+1 by omega)
  rw [Nat.add_sub_cancel_left,rectangle,decide_eq_true_eq] at pass
  have := prim_bound (h.trans hu)
  have := fee_mono h
  rw [large_count,PairFlags.long_count]
  unfold size at pass
  omega

private theorem remaining (hv : Grid (cells (roots F c d) c d) l r ∨
      (cells (roots F c d) c d = ∅ ∧ l = 0 ∧ r = 0)) :
    (cells (roots F c d) c d).card ≤ (largeBox l r).card + tiny F c d := by
  let T := (roots F c d).filter fun S => S.card = 3
  have low : (cells T c d).card ≤ tiny F c d := card_image_le
  refine le_trans (count_union ?_) (Nat.add_le_add_left low _)
  intro p hp
  obtain ⟨S,hs,eq⟩ := mem_image.mp hp
  by_cases three : S.card = 3
  · exact Or.inr (mem_image.mpr ⟨S,mem_filter.mpr ⟨hs,three⟩,eq⟩)
  rcases hv with grid|⟨empty,_,_⟩
  · have slice := roots_slice F c d
    have width := (slice.line hs).cell_width (slice.star hs)
    rw [eq] at width
    have lt := grid.long p hp
    left
    refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,
      PairFlags.long_cell (grid.cells hp) lt⟩⟩⟩
    all_goals
      rintro rfl
      dsimp at width
      omega
  rw [empty] at hp
  exact (notMem_empty p hp).elim

theorem slot (w : Witness F n c W) (hu : n ≤ 87) (B : Finset ℕ) (hd : 0 < d)
    (off : d ∉ ADFront.mixed F c g) :
    ADFront.Slot (fun k => fee k + 15*tiny F c d) F n c B g d 0 := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have hs := pure_slot w.good w.inside c hd l r
  have span : l+r ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have box := through span ((Nat.div_le_self _ _).trans (by omega))
  have lower := PairFlags.long_bound hg (by decide : 100 ≤ 100)
  have actual := remaining hg
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [ite_eq_right off,he,card_empty,card_image_of_injective _ (pair_inj c hd),
    ← (roots_slice F c d).count]
  dsimp only
  omega

end
end Conjectures.Erdos272.Middle.ADJointPure
