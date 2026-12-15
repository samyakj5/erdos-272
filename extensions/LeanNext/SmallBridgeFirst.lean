module

public import LeanNext.SmallBridgeReserve

/-! The ordinary grid can bear weight 120 in the mixed reservation.
With no visitors first compare with the whole containing rectangle,
then use its primitive-pair density. All other steps retain weight 115. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.SmallBridgeFirst
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open LargeHeightAnySharp (throughRate)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n d l r : ℕ} {W : Block} {c : ℤ} {V : Pool}

def One (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (d a : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    120*(roots F c d).card + 120*(visitors F c d).card +
      100*(PairCells.assigned F c B d R).card ≤ 100*R.card+a

theorem eligible : Plane.Eligible 24 8400 := by
  norm_num [Plane.Eligible,Plane.rate,Plane.rho]

theorem mixed_price (w : Witness F n c W) (hr : Right F c)
    (hu : n ≤ 299) (B : Finset ℕ) (he : d ∈ StarEarly.active F c) :
    One F n c B d 42000 := by
  obtain ⟨hd,ha,hv⟩ := mem_filter.mp he
  obtain ⟨hd1,_⟩ := mem_Icc.mp hd
  obtain ⟨α,p,q,β,h⟩ := ha.window w.good hr (card_pos.mp hv)
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point d
  have frame : ReserveGrid.Frame (cells (roots F c d) c d)
      (cells (visitors F c d) c d) α p q β l r :=
    ⟨h,hg,ha.reach w.good h⟩
  have h1 : l+r ≤ 574 := by
    have := Nat.mul_le_mul_left (l+r) hd1
    omega
  have h2 : β ≤ (574:ℕ) := by
    have := ha.width w.inside w.point h
    have hpos := h.pos.le.trans (h.lower.trans (h.middle.trans h.upper))
    have hmul := mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ d by omega) hpos
    rw [mul_one] at hmul
    omega
  have hs := mixed_slot w.good w.inside w.point hd1 ha h l r
  have ht := (card_le_card (PairCells.assigned_sub (B := B) hs)).trans
    (trapped_le w.good hd1 h c)
  have pay := Plane.extreme_payment frame Plane.checked eligible h1 h2 (by decide)
  rw [(roots_slice F c d).count,ha.card_visitors] at pay
  have hp : 24*((roots F c d).card+(visitors F c d).card) +
      20*(spare (cells (visitors F c d) c d) α p q β).card ≤
      20*(joint F c d α p q β l r).card + 8400 := pay
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [card_image_of_injective _ (pair_inj c hd1)]
  omega


theorem through120 (hv : Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0))
    (hi : l+r ≤ 298) : 120*V.card ≤ 100*(bills V l r).card + 36000 := by
  have basic := PairFlags.long_bound hv (by decide : 100 ≤ 120)
  rw [PairFlags.long_count] at basic
  have sum := ADPure.density hi
  have shape : 120*((l+1)*(r+1)-1) ≤ 30*((l+r)*(l+r)) + 120*(l+r) := by
    rw [show (l+1)*(r+1)-1 = l*r+(l+r) by
      rw [show (l+1)*(r+1) = l*r+(l+r)+1 by ring]; omega]
    zify
    nlinarith only [sq_nonneg ((l:ℤ)-r)]
  omega

theorem through_price (w : Witness F n c W) (hu : n ≤ 299)
    (B : Finset ℕ) (off : 1 ∉ StarEarly.active F c) : One F n c B 1 36000 := by
  have empty : (visitors F c 1).card = 0 := by
    by_contra! live
    have yes : 0 < countAt F c 1 := Nat.pos_of_ne_zero live
    have mem : 1 ∈ Icc 1 6 := mem_Icc.mpr (by decide)
    have no : ¬ Aligned F c 1 := fun ha => off (mem_filter.mpr ⟨mem,ha,yes⟩)
    have := StarEarly.outside_obstruction
      (show 1 ∈ StarEarly.outside F c from mem_filter.mpr ⟨mem,no,yes⟩)
    omega
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point 1
  have hs := pure_slot w.good w.inside c (by decide : 0 < 1) l r
  have hp := through120 hg (by omega)
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [he,card_empty,card_image_of_injective _ (pair_inj c (by decide : 0 < 1)),
    ← (roots_slice F c 1).count]
  omega

def Plus (rate : ℕ → ℕ) (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (d a : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    115*(roots F c d).card + 115*(if d ∈ StarEarly.active F c then countAt F c d else 0) +
      100*(PairCells.assigned F c B d R).card + (if d = 1 then 5*(ordinary F).card else 0) ≤
      100*R.card + rate ((n-1)/d) + a + (if d = 1 then 36000 else 0)

private theorem extra_one (hn : 220 ≤ n) (hh : d ≤ 27) :
    6000 ≤ LargeHeightAnySharp.extra n d true 1 := by
  simp only [LargeHeightAnySharp.extra,Nat.div_one,ite_eq_left (by decide : (1:ℕ) ≤ 6),
    true_and,ite_eq_left (show d ≤ n-1 by omega),LargeHeightAnySharp.ceiling,
    ite_eq_right (show ¬ n-1 ≤ 69 by omega),ite_eq_right (show ¬ n-1 ≤ 112 by omega),
    ADMultiGate.flat (show 12 ≤ n-1 by omega),StarEarly.fee,capacity,
    ite_eq_right (show ¬ n-1+1 < d by omega),ite_eq_left (show 2*d ≤ n-1+4 by omega)]
  have a := Nat.pow_le_pow_left (show 220 ≤ n-1+2 by omega) 2
  have b := Nat.mul_le_mul (show 2*d ≤ 54 by omega) (show d-1 ≤ 26 by omega)
  omega

theorem slot (w : Witness F n c W) (hr : Right F c) (hn : 220 ≤ n) (hu : n ≤ 299)
    (hm : 16 ≤ W.card) (hh : W.card ≤ 27) (B : Finset ℕ) (hd : 0 < d) {flag : Bool}
    (mark : flag = true ↔ (StarEarly.active F c).Nonempty) :
    Plus (throughRate flag) F n c B d
      (if d ∈ StarEarly.active F c then LargeHeightAnySharp.extra n W.card flag d else 0) := by
  by_cases eq : d = 1
  case neg =>
    obtain ⟨R,sub,label,pay⟩ := SmallBridgeReserve.slot w hr hu hm B hd mark
    refine ⟨R,sub,label,?_⟩
    rw [ite_eq_right eq,ite_eq_right eq,add_zero,add_zero]
    exact pay
  subst d
  have both := visitors_roots F c 1
  change (roots F c 1).card + (visitors F c 1).card = (ordinary F).card at both
  by_cases act : 1 ∈ StarEarly.active F c
  · have fixed := extra_one hn hh
    obtain ⟨R,sub,label,pay⟩ := mixed_price w hr hu B act
    refine ⟨R,sub,label,?_⟩
    simp only [ite_eq_left act,ite_true,
      mark.mpr ⟨1,act⟩,countAt]
    omega
  obtain ⟨R,sub,label,pay⟩ := through_price w hu B act
  refine ⟨R,sub,label,?_⟩
  simp only [ite_eq_right act,ite_true]
  omega

end
end Conjectures.Erdos272.Middle.SmallBridgeFirst
