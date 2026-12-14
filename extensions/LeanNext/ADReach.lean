module

public import LeanNext.ADMulti

/-!
A refinement of eq:pairs-pr and eq:pairs-two in paper/tex/pairs.tex.
If all through rows reach R positive steps, then so does every missed
primitive cell: the leftmost occupied cell protects every earlier end.
This reduces the through rate to 15 at R=2 and to zero at R≥3.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADReach
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {c : ℤ} {l r n i d s w : ℕ} {V : Pool}

def rate (s w : ℕ) : ℕ :=
  if s = 0 then ADPure.rate w else if s = 1 then ADMultiGate.rate w
  else if s = 2 ∧ 2 ≤ w then 15 else 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem tiny : ∀ l ∈ range 5, ∀ r ∈ range 5, ∀ s ∈ range 5,
    2 ≤ s → s ≤ r → l+r ≤ 4 →
    115*((l+1)*(r+1-s)) ≤ 100*(prim l r).card + (if s = 2 then 15 else 0) := by
  decide +kernel

theorem rectangle (low : 2 ≤ s) (top : s ≤ r) (span : l+r ≤ w) (hu : w ≤ 298) :
    115*((l+1)*(r+1-s)) ≤ 100*(prim l r).card + rate s w := by
  by_cases short : l+r ≤ 4
  · have small := tiny l (mem_range.mpr (by omega)) r (mem_range.mpr (by omega))
      s (mem_range.mpr (by omega)) low top short
    have hr : rate s w = (if s = 2 then 15 else 0) := by
      unfold rate
      split_ifs <;> omega
    rwa [hr]
  have product : (l+1)*(r+1-s) ≤ (l+r)*(l+r)/4 := by
    have limit : l+1+(r+1-s) ≤ l+r := by omega
    exact (product_bound _ _).trans (Nat.div_le_div_right (Nat.mul_le_mul limit limit))
  have density := ADPure.density (span.trans hu)
  have side : 5 ≤ l+r := by omega
  have sq := Nat.mul_le_mul side side
  omega

private def remaining (l r s : ℕ) : Pool := Icc (-(l:ℤ)) 0 ×ˢ Icc (s:ℤ) r

private theorem remaining_card (l r s : ℕ) :
    (remaining l r s).card = (l+1)*(r+1-s) := by
  rw [remaining,card_product,Int.card_Icc,Int.card_Icc,
    show ((0:ℤ)+1- -↑l).toNat = l+1 by omega,
    show ((r:ℤ)+1-s).toNat = r+1-s by omega]

theorem grid_price (hv : Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0))
    (far : ∀ e ∈ V, (s:ℤ) ≤ e.2) (span : l+r ≤ w) (hu : w ≤ 298) :
    115*V.card ≤ 100*(bills V l r).card + rate s w := by
  by_cases zero : s = 0
  · rw [rate,ite_eq_left zero]
    exact ADPure.pure_grid hv span hu
  by_cases one : s = 1
  · rw [rate,ite_eq_right zero,ite_eq_left one]
    exact ADMultiGate.right_price hv (fun e he => by have := far e he; omega) span hu
  rcases hv with h|⟨rfl,_,_⟩
  swap
  · simp
  obtain ⟨x,hx,left⟩ := h.left
  have ext := far x hx
  have loc := mem_box.mp (h.cells hx)
  have top : s ≤ r := by omega
  have sub : V ⊆ remaining l r s := by
    intro p hp
    have pbox := mem_box.mp (h.cells hp)
    exact mem_product.mpr ⟨mem_Icc.mpr pbox.1,mem_Icc.mpr ⟨far p hp,pbox.2.2⟩⟩
  have missing : prim l r \ bills V l r ⊆ remaining l r s \ V := by
    intro p hp
    obtain ⟨pbox,out,_⟩ := h.absent hp
    have pos := mem_box.mp pbox
    have tall : (s:ℤ) ≤ p.2 := by
      by_contra small
      have paid : p ∈ bills V l r :=
        mem_filter.mpr ⟨(mem_sdiff.mp hp).1,x,hx,by omega,by omega⟩
      exact (mem_sdiff.mp hp).2 paid
    exact mem_sdiff.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr pos.1,mem_Icc.mpr ⟨tall,pos.2.2⟩⟩,out⟩
  have paid := card_sdiff_add_card_eq_card (show bills V l r ⊆ prim l r from filter_subset ..)
  have unpaid := card_le_card missing
  have rem := card_sdiff_add_card_eq_card sub
  rw [remaining_card] at rem
  have cap := rectangle (by omega : 2 ≤ s) top span hu
  omega

/-- One aligned visitor forces its individual reach at every step. -/
theorem right_of_active (w : Witness F n c W) (hr : Right F c)
    (act : i ∈ StarEarly.active F c) (hd : 0 < d) :
    ∀ p ∈ cells (roots F c d) c d, (↑(Nat.lcm i d / d) : ℤ) ≤ p.2 := by
  intro p hp
  obtain ⟨S,hs,rfl⟩ := mem_image.mp hp
  have rootsAt := roots_slice F c d
  have line := rootsAt.line hs
  have hc := rootsAt.star hs
  obtain ⟨x,hx,right,grid⟩ := ADMultiGate.meeting w hr act (step_sub Subset.rfl d (roots_sub F c d hs))
  have div : Nat.lcm i d ∣ (x-c).natAbs :=
    Nat.lcm_dvd (Int.natCast_dvd.mp grid) (Int.natCast_dvd.mp (line.divides hc hx))
  have bound := (Nat.div_mul_le_self (Nat.lcm i d) d).trans
    (Nat.le_of_dvd (show 0 < (x-c).natAbs by omega) div)
  have scaled := Int.ofNat_le.mpr bound
  rw [Nat.cast_mul] at scaled
  apply (pix_le hd).mp
  rw [line.pix_hi hc,pix,mul_comm (d:ℤ)]
  have := le_hi hx
  omega

theorem through_price (w : Witness F n c W) (hu : n ≤ 299)
    (B : Finset ℕ) (hd : 0 < d) {a : ℕ}
    (far : ∀ p ∈ cells (roots F c d) c d, (s:ℤ) ≤ p.2)
    (cover : d ∈ StarEarly.active F c → 115*countAt F c d ≤ a) :
    ADMultiCharge.SlotAt (rate s) F n c B d a := by
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have hs := pure_slot w.good w.inside c hd l r
  have span : l+r ≤ (n-1)/d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have hp := grid_price hg far span ((Nat.div_le_self _ _).trans (by omega))
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [he,card_empty,card_image_of_injective _ (pair_inj c hd),← (roots_slice F c d).count]
  split
  next h => have := cover h; omega
  omega

end
end Conjectures.Erdos272.Middle.ADReach
