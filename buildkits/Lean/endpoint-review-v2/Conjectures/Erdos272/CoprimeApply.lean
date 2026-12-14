module

public import Conjectures.Erdos272.CoprimeSharper
public import Conjectures.Erdos272.DescentFineWeighted

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


variable {G V : Pool} {α p q β : ℤ} {l r n a b : ℕ}

theorem extreme_payment (h : Frame V G α p q β l r) (hc : Checked n) (hr : Eligible a b)
    (hw : l+r ≤ n) (hb : β ≤ n) (ha : 20 ≤ a) :
    a*(V.card+G.card) + 20*(spare G α p q β).card ≤
      20*(bills V l r ∪ reserved G α p q β).card + b := by
  have h1 : a*((candidates p l r).card + (rect α p q β).card) ≤
      20*supply (foot α p l r) (Ico α p) (Ioc q β) (far q β r) + b := by
    rw [candidate_card,h.window_card]
    have h1 := h.win.pos
    have h2 := h.win.lower
    have h3 := h.win.middle
    have h4 := h.win.upper
    have e : Ico α p = seg (α-1).toNat (p-1).toNat := by
      ext x
      simp only [seg,mem_Ioc,mem_Ico]
      omega
    have f : Ioc q β = seg q.toNat β.toNat := by
      ext x
      simp only [seg,mem_Ioc]
      omega
    have g : far q β r = seg (min β (max q (r:ℤ))).toNat β.toNat := by
      ext x
      simp only [far,seg,mem_Ioc]
      omega
    by_cases he : r = 0
    · subst r
      have heq : far q β 0 = Ioc q β := by
        unfold far
        rw [max_eq_left (by omega)]
      have hz : width p 0 = 0 := by unfold width; omega
      rw [hz,mul_zero,zero_add,heq,foot,ite_eq_left rfl,e,f]
      exact vacant_price hr (vacant hc (by omega) (by omega) (by omega) (by omega))
    have hs : Strong (foot α p l r) (Ico α p) (Ioc q β) (far q β r) := by
      rw [foot,ite_eq_right he,e,f,g]
      exact strong hc hw (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    exact strong_price hr hs (far_sub ..) h.sizes.1 h.sizes.2
  have h2 := h.payment
  have h3 := card_sdiff_add_card_eq_card h.root_sub
  have h4 := h.win.spare_card
  have hh : V.card+G.card ≤ (candidates p l r).card + (rect α p q β).card := by omega
  have h5 := Nat.mul_le_mul_right ((candidates p l r).card + (rect α p q β).card - (V.card+G.card)) ha
  rw [Nat.mul_sub,Nat.mul_sub] at h5
  have h6 := Nat.mul_le_mul_left a hh
  omega

end
end Conjectures.Erdos272.ReserveGrid.Plane

