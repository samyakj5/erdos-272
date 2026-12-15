module

public import LeanNext.ADFront
public import LeanNext.ADCommonPrice

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
Use a flat price at step one. At other steps use the certified width
and the actual minimum length. An occupied step fits a whole positive
visitor, so costs beyond the board width can be replaced by zero. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADSchedule
open Finset WorstPoint ReserveGrid PairAggregate StarNegative PairWindow
open ADFront (mixed Slot)
open ADNarrow (Chart)
open ADCommonPrice (Ready check)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {n d g N first : ℕ} {c : ℤ} {D H : Chart}

def Schedule (F : Family) (n : ℕ) (c : ℤ) (g : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (B : Finset ℕ) (d : ℕ), d ∈ mixed F c g → Slot (fun _ => 0) F n c B g d (C d)

def First (F : Family) (n : ℕ) (c : ℤ) (a : ℕ) : Prop :=
  ∀ B, 1 ∈ StarEarly.active F c → ADMultiCharge.SlotAt (fun _ => 0) F n c B 1 a

theorem first_of_flat (w : Witness F n c W) (hr : Right F c)
    (ready : Ready D N) (width : n-1 ≤ N) (valid : ADCommonPrice.flat D N first = true) :
    First F n c first := by
  intro B act
  exact ADCommonPrice.flat_slot w hr B act ready (by simpa using width) valid

def amount (D H : Chart) (first n h d : ℕ) :=
  if d = 1 then first else
    let t := (n-1)/d
    if t < h then 0 else if d = 2 then D.price t (t-h) else H.price t (t-h)

theorem single (w : Witness F n c W) (hr : Right F c) (hm : 5 ≤ W.card)
    (B : Finset ℕ) (act : d ∈ mixed F c g) (ready : Ready D N)
    (width : (n-1)/d ≤ N) (valid : check D ((n-1)/d) = true) :
    Slot (fun _ => 0) F n c B g d (D.price ((n-1)/d) ((n-1)/d-W.card)) := by
  obtain ⟨hd1,_,ha,hv⟩ := ADFront.mem_mixed.mp act
  obtain ⟨α,p,q,β,l,r,window,_,feasible,price⟩ :=
    aligned_window w.good w.inside w.point hd1 ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) B
  have hs := mixed_slot w.good w.inside w.point hd1 ha window l r
  have hp := price.trans (ADCommonPrice.corrected_bound ready valid feasible hm
    (StarWidths.room w.point d) width)
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [ite_eq_left act,countAt]
  unfold contribution PairCells.rowsAt at hp
  omega

theorem length (w : Witness F n c W) (hr : Right F c) (act : d ∈ mixed F c g) :
    W.card ≤ (n-1)/d := by
  obtain ⟨hd,_,ha,hv⟩ := ADFront.mem_mixed.mp act
  obtain ⟨α,p,q,β,l,r,_,_,feasible,_⟩ :=
    aligned_window w.good w.inside w.point hd ha hr (card_pos.mp hv) w.lower
      (by decide : 100 ≤ 115) ∅
  have room := StarWidths.room w.point d
  have geom := (ADNarrow.geometry feasible ((Nat.le_add_left _ _).trans room)).2.1
  omega

theorem schedule (w : Witness F n c W) (hr : Right F c) (hm : 5 ≤ W.card)
    (hn : 94 ≤ n) (hu : n ≤ 99) (lo : 6 ≤ g) (hi : g ≤ 10)
    (step : First F n c first)
    (medium : Ready D 49) (mcheck : ∀ j, 46 ≤ j → j ≤ 49 → check D j = true)
    (small : Ready H 32) (scheck : ∀ j, 9 ≤ j → j ≤ 32 → check H j = true) :
    Schedule F n c g (amount D H first n W.card) := by
  intro B i act
  have range := mem_Icc.mp (mem_filter.mp act).1
  by_cases one : i = 1
  · subst i
    rw [amount,ite_eq_left rfl]
    exact ADFront.lift_slot lo (by decide) (step B (mem_filter.mpr
      ⟨by decide,(mem_filter.mp act).2⟩))
  have height := length w hr act
  simp only [amount,ite_eq_right one,ite_eq_right (not_lt.mpr height)]
  by_cases two : i = 2
  · rw [ite_eq_left two]
    exact single w hr hm B act medium (by subst i; omega)
      (mcheck _ (by subst i; omega) (by subst i; omega))
  rw [ite_eq_right two]
  have low : 9 ≤ (n-1)/i :=
    (Nat.le_div_iff_mul_le (show 0 < i by omega)).mpr (by omega)
  have top : (n-1)/i ≤ 32 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (show 0 < i by omega)).mpr (by omega))
  exact single w hr hm B act small top (scheck _ low top)

end
end Conjectures.Erdos272.Middle.ADSchedule
