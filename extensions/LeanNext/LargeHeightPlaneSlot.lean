module

public import LeanNext.LargeHeightPlane
public import LeanNext.SmallBridgeEarly

/-!
Proposition lg:high of paper/tex/large.tex. Charge the first ordinary
step at 118 or 119 while retaining the weight 115 elsewhere. Both
prices leave the same reservation for the later obstacles. The
ordinary step pays its basic mixed fee once.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPlaneSlot
open Finset WorstPoint ReserveGrid PairAggregate StarNegative
open LargeHeightAnySharp (throughRate)
open SmallBridgeExtend (activeSet)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {W : Block} {n h l r d b f : ℕ} {c : ℤ} {V : Pool}

def Offer (b f : ℕ) : Prop := (b = 3 ∧ f = 8100) ∨ (b = 4 ∧ f = 14600)

def One (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (b x : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = 1) ∧
    (115+b)*(roots F c 1).card + (115+b)*(visitors F c 1).card +
      100*(PairCells.assigned F c B 1 R).card ≤ 100*R.card+x

theorem mixed (w : Witness F n c W) (hr : Right F c)
    (hu : n ≤ 299) (B : Finset ℕ) (he : 1 ∈ StarEarly.active F c)
    (price : Offer b f) : One F n c B b (f+12200) := by
  obtain ⟨_,ha,hv⟩ := mem_filter.mp he
  obtain ⟨α,p,q,β,h⟩ := ha.window w.good hr (card_pos.mp hv)
  obtain ⟨l,r,hg,hw⟩ := root_bounds w.inside w.point 1
  have frame : ReserveGrid.Frame (cells (roots F c 1) c 1)
      (cells (visitors F c 1) c 1) α p q β l r :=
    ⟨h,hg,ha.reach w.good h⟩
  have h1 : l+r ≤ 574 := by omega
  have h2 : β ≤ (574:ℕ) := by
    have := ha.width w.inside w.point h
    norm_num at this
    omega
  have hs := mixed_slot w.good w.inside w.point (by decide : 0 < 1) ha h l r
  have ht := (card_le_card (PairCells.assigned_sub (B := B) hs)).trans
    (trapped_le w.good (by decide : 0 < 1) h c)
  have claim : LargeHeightPlane.Eligible (115+b) (f+12200) := by
    rcases price with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · norm_num [LargeHeightPlane.Eligible,LargeHeightPlane.rate,Plane.rho]
    exact LargeHeightPlane.elig119
  have pay := LargeHeightPlane.payment frame Plane.checked claim h1 h2 (by omega)
  rw [(roots_slice F c 1).count,ha.card_visitors] at pay
  have hp : (115+b)*((roots F c 1).card+(visitors F c 1).card) +
      100*(spare (cells (visitors F c 1) c 1) α p q β).card ≤
      100*(joint F c 1 α p q β l r).card + (f+12200) := pay
  refine ⟨_,hs.board,hs.label,?_⟩
  rw [card_image_of_injective _ (pair_inj c (by decide : 0 < 1)),← Nat.mul_add]
  omega

theorem pure (hv : Grid V l r ∨ (V = ∅ ∧ l = 0 ∧ r = 0))
    (hi : l+r ≤ 298) (price : Offer b f) :
    (115+b)*V.card ≤ 100*(bills V l r).card + f := by
  have basic := PairFlags.long_bound hv (show 100 ≤ 115+b by omega)
  rw [PairFlags.long_count] at basic
  have sum := ADPure.density hi
  have cells : (l+1)*(r+1)-1 = l*r+(l+r) := by
    rw [show (l+1)*(r+1) = l*r+(l+r)+1 by ring]
    omega
  rw [cells] at basic
  have shape : (115+b)*(l*r+(l+r)) ≤ 100*(prim l r).card + f := by
    rcases price with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · zify at sum ⊢
      nlinarith only [sum,sq_nonneg ((l:ℤ)-r),sq_nonneg ((l:ℤ)+r-118)]
    zify at sum ⊢
    nlinarith only [sum,sq_nonneg ((l:ℤ)-r),sq_nonneg ((l:ℤ)+r-238)]
  rcases price with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega

theorem inactive (w : Witness F n c W) (hu : n ≤ 299)
    (B : Finset ℕ) (off : 1 ∉ StarEarly.active F c) (price : Offer b f) :
    One F n c B b f := by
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
  have hp := pure hg (by omega) price
  refine ⟨_,hs.board,hs.label,?_⟩
  have he := Subset.antisymm (PairCells.assigned_sub (B := B) hs) (empty_subset _)
  rw [he,card_empty,card_image_of_injective _ (pair_inj c (by decide : 0 < 1)),
    ← (roots_slice F c 1).count,empty,mul_zero,add_zero,mul_zero,add_zero]
  exact hp

def Plus (b f : ℕ) (rate : ℕ → ℕ) (F : Family) (n : ℕ) (c : ℤ) (B : Finset ℕ) (d a : ℕ) : Prop :=
  ∃ R : Pool, R ⊆ links c (board n) ∧ (∀ e ∈ R, spanStep c e = d) ∧
    115*(roots F c d).card + 115*(if d ∈ activeSet F c then countAt F c d else 0) +
      100*(PairCells.assigned F c B d R).card + (if d = 1 then b*(ordinary F).card else 0) ≤
      100*R.card + rate ((n-1)/d) + a + (if d = 1 then f else 0)

theorem extra_one (hn : 160 ≤ n) (hh : h ≤ 30) :
    12200 ≤ throughRate true ((n-1)/1) + SmallBridgeExtend.extra n h true 1 := by
  simp only [SmallBridgeExtend.extra,LargeHeightAnySharp.extra,Nat.div_one,ite_eq_left (by decide : (1:ℕ) ≤ 6),
    true_and,ite_eq_left (show h ≤ n-1 by omega),LargeHeightAnySharp.ceiling,throughRate,ite_true,
    ite_eq_right (show ¬ n-1 ≤ 69 by omega),ite_eq_right (show ¬ n-1 ≤ 112 by omega),
    ADMultiGate.flat (show 12 ≤ n-1 by omega),StarEarly.fee,capacity,
    ite_eq_right (show ¬ n-1+1 < h by omega),ite_eq_left (show 2*h ≤ n-1+4 by omega)]
  have a := Nat.pow_le_pow_left (show 160 ≤ n-1+2 by omega) 2
  have q := Nat.mul_le_mul (show 2*h ≤ 60 by omega) (show h-1 ≤ 29 by omega)
  omega

theorem first (w : Witness F n c W) (hr : Right F c) (hn : 160 ≤ n) (hu : n ≤ 299)
    (hh : W.card ≤ 30) (B : Finset ℕ) (price : Offer b f) {flag : Bool}
    (mark : flag = true ↔ (StarEarly.active F c).Nonempty) :
    Plus b f (throughRate flag) F n c B 1
      (if 1 ∈ activeSet F c then SmallBridgeExtend.extra n W.card flag 1 else 0) := by
  have eq : 1 ∈ activeSet F c ↔ 1 ∈ StarEarly.active F c := by
    simp only [activeSet,StarEarly.active,mem_filter,mem_Icc,show (1:ℕ) ≤ 6 by decide,
      show (1:ℕ) ≤ 10 by decide]
  have both := visitors_roots F c 1
  change (roots F c 1).card + (visitors F c 1).card = (ordinary F).card at both
  have bonus := congrArg (fun z => b*z) both
  rw [Nat.mul_add] at bonus
  by_cases act : 1 ∈ StarEarly.active F c
  · have fixed := extra_one hn hh
    obtain ⟨R,sub,label,pay⟩ := mixed w hr hu B act price
    refine ⟨R,sub,label,?_⟩
    simp only [eq,ite_eq_left act,ite_true,mark.mpr ⟨1,act⟩,countAt]
    rw [Nat.add_mul,Nat.add_mul] at pay
    omega
  obtain ⟨R,sub,label,pay⟩ := inactive w hu B act price
  refine ⟨R,sub,label,?_⟩
  simp only [eq,ite_eq_right act,ite_true]
  rw [Nat.add_mul,Nat.add_mul] at pay
  omega

end
end Conjectures.Erdos272.Middle.LargeHeightPlaneSlot
