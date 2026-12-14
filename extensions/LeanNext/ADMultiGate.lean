module

public import LeanNext.ADBelow

/-!
A right-hand refinement of eq:pairs-pr in Proposition prop:pairs-long,
paper/tex/pairs.tex. If an aligned avoider is present, all through
progressions, of every step, extend to the right. The missing column
of endpoint cells cannot include any missed primitive pair. This lets
the whole column be removed before estimating the through price.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADMultiGate
open Finset WorstPoint ReserveGrid
open StarIntervalTable (scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {c : ℤ} {n l r d w u i : ℕ} {V : Pool}

def rate (w : ℕ) : ℕ :=
  if 12 ≤ w then 215 else if 10 ≤ w then 135 else if 8 ≤ w then 85
  else if 4 ≤ w then 75 else if 3 ≤ w then 45 else if 2 ≤ w then 15 else 0

theorem flat (h : 12 ≤ w) : rate w = 215 := by rw [rate,ite_eq_left h]

theorem mono (h : w ≤ u) : rate w ≤ rate u := by
  have rising : scan (fun j => decide (rate j ≤ rate (j+1))) 12 = true := by decide +kernel
  have step (j : ℕ) : rate j ≤ rate (j+1) := by
    by_cases low : j < 12
    · exact of_decide_eq_true (scan_sound rising low)
    rw [flat (show 12 ≤ j by omega), flat (show 12 ≤ j+1 by omega)]
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (step _)

private def test (l r : ℕ) : Bool :=
  decide (115*((l+1)*r-1) ≤ 100*StarIntervalTable.root l r + rate (l+r))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
private theorem small : scan (fun l => scan (test l) (48-l)) 48 = true := by
  decide +kernel

private theorem narrow (h : l+r < 48) :
    115*((l+1)*r-1) ≤ 100*(prim l r).card + rate (l+r) := by
  have pass := scan_sound small (show l < 48 by omega)
  have check : test l r = true := scan_sound pass (show r < 48-l by omega)
  have value := StarInterval.root_lower l r (show l+r ≤ 48 by omega)
  rw [StarInterval.rootPrice,ite_eq_left (show l+r ≤ 48 by omega)] at value
  have first (a : ℕ) (ha : a ≤ 574) : Plane.atCell a a / 2 = StarInterval.same 0 a := by
    rw [Plane.verified Plane.checked ha ha,StarInterval.same,StarInterval.rectangle_eq]
    simp only [Plane.pref,StarInterval.ordered,StarInterval.stripe,Nat.zero_add]
  rw [test,decide_eq_true_eq,StarIntervalTable.root,first l (by omega),first r (by omega),
    Plane.verified Plane.checked (by omega : l ≤ 574) (by omega : r ≤ 574)] at check
  have root : StarInterval.same 0 l + StarInterval.same 0 r + Plane.pref l r ≤
      (prim l r).card := value
  omega

theorem rectangular (h : l+r ≤ 298) :
    115*((l+1)*r-1) ≤ 100*(prim l r).card + rate (l+r) := by
  by_cases short : l+r < 48
  · exact narrow short
  have density := ADPure.density h
  have side := product_bound (l+1) r
  rw [show l+1+r = (l+r)+1 by omega,show (l+r+1)*(l+r+1) =
    (l+r)*(l+r)+2*(l+r)+1 by ring] at side
  have large := Nat.mul_le_mul_right (l+r) (show 48 ≤ l+r by omega)
  omega

private def kept (l r : ℕ) : Pool :=
  (Icc (-(l:ℤ)) 0 ×ˢ Icc 1 (r:ℤ)).erase (0,1)

private theorem kept_card (l : ℕ) (hr : 1 ≤ r) : (kept l r).card = (l+1)*r-1 := by
  have inside : ((0,1) : Pair) ∈ Icc (-(l:ℤ)) 0 ×ˢ Icc 1 (r:ℤ) := by
    rw [mem_product,mem_Icc,mem_Icc]
    dsimp only
    omega
  rw [kept,card_erase_of_mem inside,card_product,Int.card_Icc,Int.card_Icc,
    show ((0:ℤ)+1- -↑l).toNat = l+1 by omega,
    show ((r:ℤ)+1-1).toNat = r by omega]

theorem right_price (hv : Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0))
    (right : ∀ e ∈ V, 0 < e.2) (span : l+r ≤ w) (hi : w ≤ 298) :
    115*V.card ≤ 100*(bills V l r).card + rate w := by
  rcases hv with h|⟨rfl,_,_⟩
  swap
  · simp
  obtain ⟨e,he,top⟩ := h.right
  have pos : 1 ≤ r := by have := right e he; omega
  have sub : V ⊆ kept l r := by
    intro p hp
    have box := mem_box.mp (h.cells hp)
    have ht := h.long p hp
    have := right p hp
    refine mem_erase.mpr ⟨?_,mem_product.mpr ⟨mem_Icc.mpr box.1,mem_Icc.mpr (by omega)⟩⟩
    rintro rfl
    norm_num at ht
  have missing : prim l r \ bills V l r ⊆ kept l r \ V := by
    intro p hp
    obtain ⟨box,out,left,high⟩ := h.absent hp
    have loc := mem_box.mp box
    refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨?_,mem_product.mpr
      ⟨mem_Icc.mpr loc.1,mem_Icc.mpr (by omega)⟩⟩,out⟩
    rintro rfl
    norm_num at left
  have paid := card_sdiff_add_card_eq_card (show bills V l r ⊆ prim l r from filter_subset ..)
  have unpaid := card_le_card missing
  have rem := card_sdiff_add_card_eq_card sub
  rw [kept_card l pos] at rem
  have cap := rectangular (span.trans hi)
  have grow := mono span
  omega

/-- A common point of a through progression and this avoider has
positive offset from c, divisible by the avoider's step. -/
theorem meeting (w : Witness F n c W) (hr : Right F c) (act : i ∈ StarEarly.active F c)
    {S : Block} (hs : S ∈ F) :
    ∃ x ∈ S, c < x ∧ (i:ℤ) ∣ x-c := by
  obtain ⟨_,aligned,occupied⟩ := mem_filter.mp act
  obtain ⟨D,hd⟩ := card_pos.mp (show 0 < (visitors F c i).card from occupied)
  obtain ⟨row,miss⟩ := mem_avoids.mp hd
  have on := aligned D row
  obtain ⟨reg,step_eq⟩ := mem_byStep.mp row
  have line := byStep_line (F := F) Subset.rfl row
  have first := hr D reg (by rw [step_eq]; exact on) miss
  obtain ⟨x,hit,hx⟩ := w.good.hits hs (regular_sub _ reg) (w.good.ne w.many hs)
  exact ⟨x,hit,first.trans_le (lo_le hx),on.divides line hx⟩

theorem positive (w : Witness F n c W) (hr : Right F c)
    (act : (StarEarly.active F c).Nonempty) (hd : 0 < d) :
    ∀ e ∈ cells (roots F c d) c d, 0 < e.2 := by
  obtain ⟨i,hi⟩ := act
  intro e he
  obtain ⟨S,hs,rfl⟩ := mem_image.mp he
  have s := roots_slice F c d
  obtain ⟨x,hx,right,_⟩ := meeting w hr hi (step_sub Subset.rfl d (roots_sub F c d hs))
  apply (pix_lt hd).mp
  rw [pix_zero,(s.line hs).pix_hi (s.star hs)]
  exact right.trans_le (le_hi hx)

end
end Conjectures.Erdos272.Middle.ADMultiGate
