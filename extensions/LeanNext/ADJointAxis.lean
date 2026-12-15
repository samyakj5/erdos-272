module

public import LeanNext.ADJointPureSum

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-two.
Missing primitive pairs have strictly negative and strictly positive
coordinates. In particular, neither missing axial triple consumes
a primitive-pair credit. Pay actual triples at weight 100 and
retain 15 units on each potentially missing axis cell. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointAxis
open Finset WorstPoint ReserveGrid StarNegative
open ADSeries (outside)
open StarIntervalTable (scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {n l r d g z w : ℕ} {c : ℤ}

def fee (w : ℕ) := ADJointPure.fee w - 170

def total (n : ℕ) := ADFinal.total (fun d => fee ((n-1)/d)) n

private def axis (l r : ℕ) :=
  ((PairFlags.longBox l r).erase (-2,0)).erase (0,2)

private def largeBox (l r : ℕ) := (axis l r).erase (-1,1)

private def size (l r : ℕ) :=
  (l+1)*(r+1)-1-(if 0 < l then 1 else 0)-(if 0 < r then 1 else 0)

private def axial (l r : ℕ) :=
  size l r - (if 2 ≤ l then 1 else 0) - (if 2 ≤ r then 1 else 0)

private def large (l r : ℕ) :=
  axial l r - (if 0 < l ∧ 0 < r then 1 else 0)

private theorem erased (U : Pool) (p : Pair) :
    (U.erase p).card = U.card - (if p ∈ U then 1 else 0) := by
  by_cases hp : p ∈ U
  · rw [card_erase_of_mem hp,ite_eq_left hp]
  rw [erase_eq_of_notMem hp,ite_eq_right hp,Nat.sub_zero]

private theorem axis_count (l r : ℕ) : (axis l r).card = axial l r := by
  have a : (-2,0) ∈ PairFlags.longBox l r ↔ 2 ≤ l := by
    simp [PairFlags.longBox,mem_box]
  have b : (0,2) ∈ (PairFlags.longBox l r).erase (-2,0) ↔ 2 ≤ r := by
    simp [PairFlags.longBox,mem_box]
  rw [axis,erased,erased,PairFlags.long_count,axial,size]
  simp only [a,b]

private theorem large_count (l r : ℕ) : (largeBox l r).card = large l r := by
  have a : (-1,1) ∈ axis l r ↔ 0 < l ∧ 0 < r := by
    simp [axis,PairFlags.longBox,mem_box]
    omega
  rw [largeBox,erased,axis_count,large]
  simp only [a]

private theorem prim_bound (h : l+r ≤ 86) : StarIntervalTable.root l r ≤ (prim l r).card := by
  have diag (i : ℕ) (hi : i ≤ 574) : Plane.atCell i i / 2 = StarInterval.same 0 i := by
    rw [Plane.verified Plane.checked hi hi,StarInterval.same,StarInterval.rectangle_eq]
    simp only [Plane.pref,StarInterval.ordered,StarInterval.stripe,Nat.zero_add]
  have hl : l ≤ 574 := by omega
  have hr : r ≤ 574 := by omega
  have val := StarInterval.root_lower l r h
  rw [StarInterval.rootPrice,ite_eq_left h] at val
  rw [StarIntervalTable.root,diag l hl,diag r hr,Plane.verified Plane.checked hl hr]
  exact val

private def rectangle (l r : ℕ) : Bool :=
  decide (15*size l r + 85*axial l r + 15*large l r ≤
    100*StarIntervalTable.root l r + fee (l+r))

private def row (w : ℕ) := scan (fun i => rectangle i (w-i)) (w+1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 8000000 in
private theorem verified : scan row 87 = true := by decide +kernel

private theorem envelope (h : l+r ≤ w) (hu : w ≤ 86) :
    15*(PairFlags.longBox l r).card + 85*(axis l r).card + 15*(largeBox l r).card ≤
      100*(prim l r).card + fee w := by
  have active := scan_sound verified (show l+r < 87 by omega)
  have pass : rectangle l (l+r-l) = true :=
    scan_sound (f := fun i => rectangle i (l+r-i)) active (show l < l+r+1 by omega)
  rw [Nat.add_sub_cancel_left,rectangle,decide_eq_true_eq] at pass
  have := prim_bound (h.trans hu)
  have := ADJointPure.fee_mono h
  rw [large_count,axis_count,PairFlags.long_count]
  unfold fee size at pass
  unfold fee
  omega

private def thick (V : Pool) := V.filter fun p => p.2-p.1 ≠ 2

private theorem thick_sub {V : Pool} (grid : Grid V l r) :
    thick V ⊆ largeBox l r := by
  intro p hp
  obtain ⟨hp,hw⟩ := mem_filter.mp hp
  refine mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,
    PairFlags.long_cell (grid.cells hp) (grid.long p hp)⟩⟩⟩
  all_goals
    rintro rfl
    dsimp at hw
    omega

private theorem mixed_only {V : Pool} (grid : Grid V l r) :
    (thick V).card + (prim l r).card ≤ (axis l r).card + (bills V l r).card := by
  have sub : thick V ⊆ axis l r := (thick_sub grid).trans (erase_subset _ _)
  have misses : prim l r \ bills V l r ⊆ axis l r \ thick V := by
    intro p hp
    obtain ⟨hb,miss,neg,pos⟩ := grid.absent hp
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,
      PairFlags.long_cell hb (by omega)⟩⟩,fun h => miss (mem_filter.mp h).1⟩
    · rintro rfl
      exact lt_irrefl _ neg
    rintro rfl
    exact lt_irrefl _ pos
  have := card_le_card misses
  have := card_sdiff_add_card_eq_card sub
  have := card_sdiff_add_card_eq_card (show bills V l r ⊆ prim l r from filter_subset ..)
  omega

private theorem remaining :
    (cells (roots F c d) c d).card ≤ (thick (cells (roots F c d) c d)).card +
      ADJointPure.tiny F c d := by
  let T := (roots F c d).filter fun S => S.card = 3
  have low : (cells T c d).card ≤ ADJointPure.tiny F c d := card_image_le
  refine le_trans (count_union ?_) (Nat.add_le_add_left low _)
  intro p hp
  obtain ⟨S,hs,eq⟩ := mem_image.mp hp
  by_cases three : S.card = 3
  · exact Or.inr (mem_image.mpr ⟨S,mem_filter.mpr ⟨hs,three⟩,eq⟩)
  have slice := roots_slice F c d
  have width := (slice.line hs).cell_width (slice.star hs)
  rw [eq] at width
  exact Or.inl (mem_filter.mpr ⟨hp,by omega⟩)

theorem slot (w : Witness F n c W) (hu : n ≤ 87) (B : Finset ℕ) (hd : 0 < d)
    (off : d ∉ ADFront.mixed F c g) :
    ADFront.Slot (fun k => fee k + 100*ADJointPure.tiny F c d) F n c B g d 0 := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have hs := pure_slot w.good w.inside c hd l r
  have span : l+r ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have box := envelope span ((Nat.div_le_self _ _).trans (by omega))
  have lower := PairFlags.long_bound hg (by decide : 100 ≤ 100)
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [ite_eq_right off,he,card_empty,card_image_of_injective _ (pair_inj c hd),
    ← (roots_slice F c d).count]
  dsimp only
  rcases hg with grid|⟨empty,_,_⟩
  · have := remaining (F := F) (c := c) (d := d)
    have := card_le_card (thick_sub grid)
    have := mixed_only grid
    omega
  rw [empty,card_empty]
  omega

theorem charge (w : Witness F n c W) (hu : n ≤ 87) (hm : 3 ≤ W.card)
    (room : g ≤ n) (v : ADDepth.Valid F c g 0)
    (ok : ADSeries.fits n g z (ADDepthCharge.pay n W.card 0))
    (late : ∀ d, g < d → d ≤ n → StarEarly.fee n W.card d = 0) :
    100*(crooked (through F c)).card + 115*(regular F).card ≤
      100*(n-1).choose 2 + (total n + 100*(smallProgressions F 4).card + 5*z) := by
  have off (d : ℕ) : d ∉ ADFront.mixed F c g := by
    intro hd
    have impossible : 0 < (0:ℕ) := v.1.mpr ⟨d,hd⟩
    exact lt_irrefl _ impossible
  have cap : ∀ d ∈ outside F c g, countAt F c d ≤ ADDepthCharge.pay n W.card 0 d := by
    intro d hd
    have pos := (mem_Icc.mp (mem_filter.mp hd).1).1
    have no : ¬ ADDepth.flagged 0 d := fun h => lt_irrefl _ h.1
    rw [ADDepthCharge.pay,ite_eq_right no]
    exact StarEarly.visit_fee w hm pos
  obtain ⟨B,_,ho,hq,reserve⟩ := ADDepthCharge.scaled w cap ok
  have tail (d : ℕ) (hd : g < d) : 115*countAt F c d ≤ 0 := by
    have upper : StarEarly.fee n W.card d = 0 := by
      by_cases inside : d ≤ n
      · exact late d hd inside
      rw [StarEarly.fee,Nat.div_eq_of_lt (by omega : n-1 < d),capacity,
        ite_eq_left (by omega : 0+1 < W.card)]
    have := StarEarly.visit_fee w hm (by omega : 0 < d)
    omega
  have bill := ADFront.aggregateIndexed (fun d k => fee k + 100*ADJointPure.tiny F c d)
    w room (fun _ => 0) ho hq reserve
    (fun d hd => by
      rw [ite_eq_right (off d)]
      exact slot w hu B hd (off d)) tail
  simp only [sum_add_distrib,← mul_sum,sum_const_zero,add_zero] at bill
  rw [total,ADFinal.total_eq]
  have := ADJointPureSum.tiny_sum F n c
  omega

end
end Conjectures.Erdos272.Middle.ADJointAxis
