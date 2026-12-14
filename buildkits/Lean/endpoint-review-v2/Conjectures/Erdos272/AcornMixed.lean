module

public import Conjectures.Erdos272.AcornPrice

/-! The weighted reserve estimate below 1,000 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d n : ℕ}

variable {l r m : ℕ} {V : Pool}

theorem Frame.acorn_rebate (h : Frame V G α p q β l r)
    (ht : n ≤ 999) (hd : 1 ≤ d) (hm : m*d ≤ n) (hm3 : 3 ≤ m)
    (hw : l+r ≤ m) (hb : β ≤ m) :
    22*((candidates p l r).card + (rect α p q β).card) ≤
      20*supply (foot α p l r) (Ico α p) (Ioc q β) (far q β r) + 16500 := by
  have hp := h.win.pos
  have hl := h.win.lower
  have hq := h.win.middle
  have hu := h.win.upper
  have hA : Thin m (Ico α p) := ico_thin hp (by omega)
  have hM : Thin m (foot α p l r) := by
    unfold foot
    split
    · exact hA
    exact marks_thin hw
  have hR : Thin m (Ioc q β) := ioc_thin (by omega) hb
  have hX : Thin m (far q β r) := ioc_thin (by omega) hb
  rw [candidate_card,h.window_card]
  have hz : DenseSix (foot α p l r) := by
    unfold foot
    split
    · exact ico_six ..
    exact marks_six ..
  have hZ : Refined.Shifted (foot α p l r) := by
    unfold foot
    split
    · exact Refined.ico_shifted _ _
    exact Refined.marks_shifted _ _

  have hm'' : m ≤ 999 := (Nat.le_mul_of_pos_right _ hd).trans (hm.trans ht)
  exact Refined.Acorn.bill_price (f:=16500) (h:=220) (c:=168) Refined.Acorn.really_works Refined.stats1 hm'' hm'' hm3 hz (Refined.ico_six ..)
    (Refined.ioc_six ..) (Refined.ioc_six ..) hM hA hR hX hZ
    (Refined.ico_shifted _ _) (Refined.ioc_shifted _ _) (Refined.ioc_shifted _ _)
    (far_sub ..) l _ h.sizes.1 h.sizes.2

theorem Frame.acorn_paid (h : Frame V G α p q β l r) (hu : n ≤ 999)
    (hd : 1 ≤ d) (hm : m*d ≤ n) (hm3 : 3 ≤ m)
    (hw : l+r ≤ m) (hb : β ≤ m) :
    22*(V.card+G.card) + 20*(spare G α p q β).card ≤
      20*(bills V l r ∪ reserved G α p q β).card + 16500 := by
  have h1 := h.acorn_rebate hu hd hm hm3 hw hb
  have h2 := h.payment
  have h3 := card_sdiff_add_card_eq_card h.root_sub
  have h4 := h.win.spare_card
  omega


end ReserveGrid

end
end Conjectures.Erdos272

