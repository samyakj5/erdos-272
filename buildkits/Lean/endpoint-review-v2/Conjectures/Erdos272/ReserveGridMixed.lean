module

public import Conjectures.Erdos272.ReserveGridHarvest
public import Conjectures.Erdos272.PrimeSumSmall

/-! The cost of aligned steps with avoiders. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace ReserveGrid

variable {G H : Pool} {T S U : Block} {α p q β x y z u v w h : ℤ} {d : ℕ}

variable {n l r : ℕ} {V : Pool}

theorem Frame.bound (h : Frame V G α p q β l r) (hn : 5000 ≤ n)
    (hw : l+r ≤ n) (hb : β ≤ n) :
    21*(V.card+G.card) + 20*(spare G α p q β).card ≤
      20*(bills V l r ∪ reserved G α p q β).card + 36*n := by
  have h1 := h.estimate hn (small_prime_sum hn) hw hb
  have h2 := h.payment
  have h3 := card_sdiff_add_card_eq_card h.root_sub
  have h4 := h.win.spare_card
  omega

theorem mixed_sharp (hn : 5000 ≤ n) (hd : 0 < d) : MixedEstimate n d (36*n) := by
  intro V G α p q β l r hg hw h hb hp
  have hf : Frame V G α p q β l r := ⟨h,hg,hp⟩
  have h1 := Nat.le_mul_of_pos_right (l+r) hd
  have h2 : β ≤ β*(d:ℤ) := by
    have := h.pos
    have := h.lower
    have := h.middle
    have := h.upper
    nlinarith
  exact hf.bound hn (h1.trans hw.le) (h2.trans hb.le)

theorem mixed_estimate (hn : 5000 ≤ n) (hd : 0 < d) : MixedEstimate n d (50*n) := by
  intro V G α p q β l r hg hw h hb hp
  exact (mixed_sharp hn hd _ _ _ _ _ _ _ _ hg hw h hb hp).trans
    (Nat.add_le_add_left (by omega) _)

end ReserveGrid

end
end Conjectures.Erdos272
