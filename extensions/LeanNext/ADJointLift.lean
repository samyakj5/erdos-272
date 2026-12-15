module

public import LeanNext.PairWindow
public import LeanNext.ADJointLong

/-! Retain the missing long visitor cells when enlarging the ordinary
window. Use the existing deduction at weight 100. For the remaining
15 units only cardinalities enter, so all missing long cells in the
enlarged rectangle are available before maximizing the through term. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointLift
open Finset WorstPoint ReserveGrid PairWindow PairCells
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {c α p q β : ℤ} {n L l r : ℕ}

private theorem roots_le
    (hv : Grid (cells (roots F c 1) c 1) l r ∨
      (cells (roots F c 1) c 1 = ∅ ∧ l = 0 ∧ r = 0))
    (reach : ∀ e ∈ cells (roots F c 1) c 1, p ≤ e.2) :
    (roots F c 1).card ≤ (throughCells p l r).card := by
  have free : bills (cells (roots F c 1) c 1) l r ⊆ prim l r := filter_subset ..
  have small := card_le_card free
  have pay := through_bound hv reach (le_refl 100)
  rw [(roots_slice F c 1).count] at pay
  omega

private theorem combined (w : Witness F n c W) (ha : Aligned F c 1)
    (hw : ReserveGrid.Window (cells (visitors F c 1) c 1) α p q β)
    (hv : Grid (cells (roots F c 1) c 1) l r ∨
      (cells (roots F c 1) c 1 = ∅ ∧ l = 0 ∧ r = 0))
    (lo : W.card ≤ L) (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) (B : Finset ℕ) :
    contribution F c 115 1 B α p q β l r +
      15*(UnequalHigh.pairCount (ADJointLong.cut α p q (max β (r:ℤ)) L + 1) : ℤ) ≤
    awayTerm 115 W.card 1 B α p q (max β (r:ℤ)) +
      throughTerm 115 p (active α p q (max β (r:ℤ))) l r := by
  have reach := ha.reach w.good hw
  have base := (actual_price w.good w.inside w.point (by decide : 0 < 1)
    ha hw w.lower (le_refl 100) hv reach B).trans (enlarge hw 100 W.card 1 l r B p)
  have ext : ReserveGrid.rect α p q β ⊆ ReserveGrid.rect α p q (max β (r:ℤ)) := by
    intro e he
    obtain ⟨a,b,d⟩ := mem_rect.mp he
    exact mem_rect.mpr ⟨a,b,d.trans (le_max_left ..)⟩
  have short : shortCells p q W.card ⊆ ReserveGrid.rect α p q (max β (r:ℤ)) := by
    intro e he
    exact ext (mem_sdiff.mp (short_sub hw (visitor_lengths ha w.lower) he)).1
  have visitors_price := ADJointLong.bound w ha hw.lower hw.middle (hw.upper.trans
    (le_max_left β (r:ℤ))) lo (hw.cells.trans ext) short limit
  have roots_price := roots_le hv reach
  unfold contribution awayTerm throughTerm at base ⊢
  rw [show ((100 : ℕ) : ℤ) = 100 by decide] at base
  rw [show ((115 : ℕ) : ℤ) = 115 by decide]
  zify at visitors_price roots_price
  linarith only [base,visitors_price,roots_price]

theorem aligned_window (w : Witness F n c W) (ha : Aligned F c 1) (hr : Right F c)
    (hne : (visitors F c 1).Nonempty) (lo : W.card ≤ L)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) (B : Finset ℕ) :
    ∃ α p q β l r,
      ReserveGrid.Window (cells (visitors F c 1) c 1) α p q β ∧
      (Grid (cells (roots F c 1) c 1) l r ∨
        (cells (roots F c 1) c 1 = ∅ ∧ l = 0 ∧ r = 0)) ∧
      Feasible W.card (rightLimit n c 1) α p q (max β (r : ℤ)) p ∧
      contribution F c 115 1 B α p q β l r +
        15*(UnequalHigh.pairCount (ADJointLong.cut α p q (max β (r:ℤ)) L + 1) : ℤ) ≤
        corrected 115 W.card 1 (leftLimit c 1) B α p q (max β (r : ℤ)) p := by
  obtain ⟨α,p,q,β,hw⟩ := ha.window w.good hr hne
  obtain ⟨l,r,hv,_⟩ := root_bounds w.inside w.point 1
  obtain ⟨hl,hr'⟩ := root_limits w.inside (by decide : 0 < 1) hv
  have h := feasible w.inside (by decide : 0 < 1) ha hw w.lower le_rfl hw.middle hr'
  refine ⟨α,p,q,β,l,r,hw,hv,h,(combined w ha hw hv lo limit B).trans ?_⟩
  unfold corrected
  refine add_le_add le_rfl ?_
  rcases hv with hv | ⟨_,rfl,rfl⟩
  · obtain ⟨e,he,her⟩ := hv.right
    exact through_le_max hl ((ha.reach w.good hw e he).trans_eq her) (le_max_right ..) _ _
  rw [through_zero (h.pos.trans h.lower)]
  exact Int.natCast_nonneg _

end
end Conjectures.Erdos272.Middle.ADJointLift
