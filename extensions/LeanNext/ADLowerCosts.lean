module

public import LeanNext.ADSchedule
public import LeanNext.ADDepthCharge
public import LeanNext.ADClipPrime
public import LeanNext.ADClipSlack
public import LeanNext.ADClipWeight
public import LeanNext.ADClip99

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
Combine the strengthened crooked prices on the lower boards and the
mixed estimates at all occupied steps up to the chosen cutoff. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerCosts
open Finset WorstPoint ReserveGrid PairAggregate StarNegative CoverGraph
open ADFront (mixed Slot)
open ADNarrow (Chart)
open ADCommonPrice (Ready check)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W : Block} {n d g N first : ℕ} {c : ℤ} {D H : Chart}

def price (n h : ℕ) :=
  if 18 ≤ h then n-(h-(27-h)) else
  if 15 ≤ h then n-8 else if 13 ≤ h then n-6 else n-5

theorem price_ok (w : Witness F n c W) (hu : n ≤ 99) (hm : 6 ≤ W.card) :
    Price ((board n).erase c) (avoidRows F c) (price n W.card) := by
  unfold price
  split
  · exact ADClip99.cap w (by omega) hu
  split
  · exact ADClipWeight.eight w (by omega) hu
  split
  · exact ADClipSlack.six w (by omega) hu
  exact ADClipPrime.five w hm

structure Tables (D H : Chart) : Prop where
  medium : Ready D 49
  small : Ready H 32
  mediumOK : ∀ j, 39 ≤ j → j ≤ 46 → check D j = true
  smallOK : ∀ j, 7 ≤ j → j ≤ 30 → check H j = true

def cost (D H : Chart) := ADSchedule.amount D H 6540

theorem ordinary (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (hn : 80 ≤ n) (hu : n ≤ 93) (first : ADSchedule.First F n c 6540)
    (tables : Tables D H) (g : ℕ) (lo : 6 ≤ g) (hi : g ≤ 10) :
    ADDepthCharge.Can F n c g (cost D H n W.card) := by
  intro B _ _ i act
  unfold cost
  have range := mem_Icc.mp (mem_filter.mp act).1
  by_cases one : i = 1
  · subst i
    rw [ADSchedule.amount,ite_eq_left rfl]
    exact ADFront.lift_slot lo (by decide) (first B (mem_filter.mpr
      ⟨by decide,(mem_filter.mp act).2⟩))
  have height := ADSchedule.length w hr act
  simp only [ADSchedule.amount,ite_eq_right one,ite_eq_right (not_lt.mpr height)]
  by_cases two : i = 2
  · rw [ite_eq_left two]
    exact ADSchedule.single w hr (by omega) B act tables.medium (by subst i; omega)
      (tables.mediumOK _ (by subst i; omega) (by subst i; omega))
  rw [ite_eq_right two]
  have low : 7 ≤ (n-1)/i :=
    (Nat.le_div_iff_mul_le (show 0 < i by omega)).mpr (by omega)
  have top : (n-1)/i ≤ 30 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (show 0 < i by omega)).mpr (by omega))
  exact ADSchedule.single w hr (by omega) B act tables.small (by omega) (tables.smallOK _ low top)

end
end Conjectures.Erdos272.Middle.ADLowerCosts
