module

public import Conjectures.Erdos272.CoprimePrice
public import Conjectures.Erdos272.DescentFineWeighted

@[expose] public section
namespace Conjectures.Erdos272.ReserveGrid.Plane
open Finset
noncomputable section
open scoped Classical


variable {G V : Pool} {α p q β : ℤ} {l r n a b : ℕ}

theorem frame_lower (h : Frame V G α p q β l r) (hc : Checked n) (hw : l+r ≤ n)
    (hb : β ≤ n) : Budget (foot α p l r) (Ico α p) (Ioc q β) (far q β r) := by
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
  have hm : Back (foot α p l r) := by
    unfold foot
    split
    · rw [e]
      exact pairs_lower hc (by omega) (by omega)
    · exact marks_lower hc hw
  rw [e,f,g]
  exact combine hc hm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

theorem payment (h : Frame V G α p q β l r) (hc : Checked n) (hr : Works a b)
    (hw : l+r ≤ n) (hb : β ≤ n) (ha : 20 ≤ a) :
    a*(V.card+G.card) + 20*(spare G α p q β).card ≤
      20*(bills V l r ∪ reserved G α p q β).card + b := by
  have h1 : a*((candidates p l r).card + (rect α p q β).card) ≤
      20*supply (foot α p l r) (Ico α p) (Ioc q β) (far q β r) + b := by
    rw [candidate_card,h.window_card]
    exact price hr (frame_lower h hc hw hb) (far_sub ..) h.sizes.1 h.sizes.2
  have h2 := h.payment
  have h3 := card_sdiff_add_card_eq_card h.root_sub
  have h4 := h.win.spare_card
  have hh : V.card+G.card ≤ (candidates p l r).card + (rect α p q β).card := by omega
  have h5 := Nat.mul_le_mul_right ((candidates p l r).card + (rect α p q β).card - (V.card+G.card)) ha
  rw [Nat.mul_sub,Nat.mul_sub] at h5
  have h6 := Nat.mul_le_mul_left a hh
  omega

theorem pure {U : Pool} (hg : Grid U l r) (hc : Checked n) (hm : l+r ≤ n) :
    22*U.card ≤ 20*(bills U l r).card + 2680 := by
  have bound : ((box l r).card:ℚ) ≤ volume (marks l r).card 0 0 0 / 4 +
      3/2*(marks l r).card + 0 + 9/4 := by
    rw [card_box,marks_card]
    unfold volume
    push_cast
    nlinarith [sq_nonneg ((l:ℚ)-r)]
  have ha := pricing (P:=(box l r).card) works22 (pure_budget (M:=marks l r)
    (marks_lower hc hm)) (Subset.rfl) (by simp) (by simpa using bound)
  have he : supply (marks l r) ∅ ∅ ∅ = (prim l r).card := by
    simp [supply,touching,sift,prim]
  rw [he] at ha
  have hu' := hg.refill
  have hh := card_le_card hg.cells
  omega

end
end Conjectures.Erdos272.ReserveGrid.Plane

