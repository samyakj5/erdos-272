module

public import LeanNext.SevenBridgeCenter

/-!
The hidden-core alternative in the small-step estimates of Proposition
lg:seven. A core cannot meet a centered ordinary interval if the visible
region contains at most three of its terms and there is a three-step
margin on either side of the interval. The row must spend a fringe
label inside that interval.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SevenBridge
open Finset ShortBound CloseRows Holes
open scoped Classical BigOperators
noncomputable section
variable {n k d m : ℕ} {A G H : Family} {a : ℤ} {Z S J : Block}

private theorem four_points {V : Block} {p q r s : ℤ}
    (pq : p < q) (qr : q < r) (rs : r < s)
    (hp : p ∈ V) (hq : q ∈ V) (hr : r ∈ V) (hs : s ∈ V) : 4 ≤ V.card := by
  have sub : ({p,q,r,s} : Block) ⊆ V := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl <;> assumption
  have num : ({p,q,r,s} : Block).card = 4 := by
    rw [card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),
      card_insert_of_notMem (by simp only [mem_insert,mem_singleton]; omega),card_pair rs.ne]
  exact num.ge.trans (card_le_card sub)

private theorem visible (l : Atlas n A a) (h : Batch n k 2 d Z H) (hs : S ∈ H)
    {x : ℤ} (hx : x ∈ core S) (ha : a ∈ region A)
    (left : lo (region A)+3*(d:ℤ) ≤ x)
    (right : x+3*(d:ℤ) ≤ hi (region A)) :
    4 ≤ (core S ∩ region A).card := by
  have pos : (region A).Nonempty := ⟨a,ha⟩
  have entry {y : ℤ} (hy : y ∈ core S) (le : x-3*(d:ℤ) ≤ y) (ge : y ≤ x+3*(d:ℤ)) :
      y ∈ core S ∩ region A :=
    mem_inter.mpr ⟨hy,l.between (lo_mem pos) (hi_mem pos) (by omega) (by omega)⟩
  have line := h.line hs
  have dp := line.pos
  have cap : 5*(d:ℤ) ≤ hi (core S)-lo (core S) := by
    rw [line.width]
    exact mul_le_mul_of_nonneg_right (by have := h.core_size hs; omega) (by omega)
  by_cases r : x+3*(d:ℤ) ≤ hi (core S)
  · have b := line.next hx (hi_mem line.ne) (by omega)
    have c := line.next b (hi_mem line.ne) (by omega)
    have e := line.next c (hi_mem line.ne) (by omega)
    exact four_points (p:=x) (q:=x+d) (r:=x+d+d) (s:=x+d+d+d)
      (by omega) (by omega) (by omega) (entry hx (by omega) (by omega))
      (entry b (by omega) (by omega)) (entry c (by omega) (by omega))
      (entry e (by omega) (by omega))
  have b := line.prev (lo_mem line.ne) hx (by omega)
  have c := line.prev (lo_mem line.ne) b (by omega)
  have e := line.prev (lo_mem line.ne) c (by omega)
  exact four_points (p:=x-d-d-d) (q:=x-d-d) (r:=x-d) (s:=x)
    (by omega) (by omega) (by omega) (entry e (by omega) (by omega))
    (entry c (by omega) (by omega)) (entry b (by omega) (by omega))
    (entry hx (by omega) (by omega))

theorem hidden (l : Data n k A G a) (h : Batch n k 2 d Z H) (sub : H ⊆ G)
    (low : 8 ≤ k) (small : ∀ S ∈ H, (core S ∩ region A).card ≤ 3)
    (gap : Hides n d m A) :
    H.card ≤ m*((exterior n A).card/(k-5)) := by
  rcases gap with large | ⟨R,fit⟩
  · have pay : ∀ S ∈ H, ∃ x ∈ board n, x ∈ fringe S := by
      intro S hs
      obtain ⟨x,hx⟩ := card_pos.mp (h.positive hs)
      exact ⟨x,h.inside hs (mem_sdiff.mp hx).1,hx⟩
    have fee := hidden_hitting l.atlas h low small pay
    rw [card_board] at fee
    exact fee.trans (Nat.mul_le_mul_right _ large)
  have cut := l.atlas.cut
  dsimp only at fit
  rw [show n-(exterior n A).card = (region A).card by omega] at fit
  obtain ⟨sz,wide,lo,hi⟩ := fit
  obtain ⟨J,hj,short,margin⟩ := middle_interval l.atlas wide lo hi
  have ha : a ∈ region A := mem_region.mpr ⟨J,hj,l.atlas.centre hj⟩
  have pay : ∀ S ∈ H, ∃ x ∈ J, x ∈ fringe S := by
    intro S hs
    obtain ⟨x,xs,xj⟩ := l.good.hits (mem_union_left A (sub hs))
      (mem_union_right G hj) (h.ne hs)
    refine ⟨x,xj,mem_sdiff.mpr ⟨xs,?_⟩⟩
    intro xc
    have many := visible l.atlas h hs xc ha (margin x xj).1 (margin x xj).2
    exact (small S hs).not_gt many
  exact (hidden_hitting l.atlas h low small pay).trans
    (Nat.mul_le_mul_right _ (short.trans sz))

end
end Conjectures.Erdos272.Middle.SevenBridge
