module

public import LeanNext.ADJointScan
public import LeanNext.ADThirdReserve
public import LeanNext.ADLowerCount
public import LeanNext.ADLowerCosts
public import LeanNext.HeightConclusion

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-budget.
The position-sensitive charges and the direct interval estimate share
a single tree. A third reserve is tried only at small heights. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointTree
open Finset WorstPoint ReserveGrid
open ADDepthCharge (Can)
open ADLowerCosts (price)
open StarIntervalTable (scan scan_block)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h g k : ℕ} {c u : ℤ}
  {C : ℕ → ℕ → ℕ} {D : ADNarrow.Chart} {p : ℕ}

def cost (C : ℕ → ℕ → ℕ) (p n h d : ℕ) :=
  if d = 1 then p else C ((n-1)/d) h

theorem can (w : Witness F n c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (hu : n ≤ 93) (first : ADSchedule.First F n c p) (ready : ADCommonPrice.Ready D 49)
    (ok : ADJointScan.Valid D C) (g : ℕ) (lo : 6 ≤ g) (_hi : g ≤ 10) :
    Can F n c g (cost C p n W.card) := by
  intro B _ _ i act
  have range := mem_Icc.mp (mem_filter.mp act).1
  by_cases one : i = 1
  · subst i
    rw [cost,ite_eq_left rfl]
    exact ADFront.lift_slot lo (by decide) (first B (mem_filter.mpr
      ⟨by decide,(mem_filter.mp act).2⟩))
  rw [cost,ite_eq_right one]
  have top : (n-1)/i ≤ 46 :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (show 0 < i by omega)).mpr (by omega))
  exact ADJointScan.single w hr hm B act ready top ok

def leaf (C : ℕ → ℕ → ℕ) (p n h g k : ℕ) :=
  decide (h ≤ 10 ∧ ∃ t ∈ Icc 4 h, ADLowerCount.test g k n h t = true) ||
    (decide (h ≤ 10 ∧ 7 ≤ g) &&
      ADThirdReserve.test (cost C p n h) g k n h (price n h))

def row (C : ℕ → ℕ → ℕ) (p n h : ℕ) :=
  ADTree.row (cost C p n h) (leaf C p n h) n h (price n h)

def band (C : ℕ → ℕ → ℕ) (p n low len : ℕ) := scan (fun j => row C p n (low+j)) len

theorem band_ok {low len : ℕ} (ok : band C p n low len = true)
    (hl : low ≤ h) (hu : h < low+len) : row C p n h = true :=
  scan_block (f := row C p n) ok hl hu

set_option maxHeartbeats 1200000 in
theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 93) (hm : 6 ≤ W.card)
    (first : ADSchedule.First F n c p) (ready : ADCommonPrice.Ready D 49)
    (ok : ADJointScan.Valid D C)
    (test : W.card ≤ 1+n/2 → row C p n W.card = true) : F.card ≤ szabo n := by
  by_contra! big
  have top := HeightConclusion.height w big
  have cap := ADLowerCosts.price_ok w (by omega) hm
  have enough : 2 ≤ price n W.card := by unfold price; split_ifs <;> omega
  have sched := can w hr hm hu first ready ok
  have pass := test top
  unfold row at pass
  refine big.not_ge (ADLowerTree.of_row w hr r hk hn (by omega) (by omega)
    cap enough sched ?_ pass)
  intro g k lo hi v done
  simp only [leaf,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at done
  rcases done with ⟨small,t,interval,check⟩ | ⟨_,check⟩
  · obtain ⟨atFour,up⟩ := mem_Icc.mp interval
    exact ADLowerCount.from_test w hr r hk hn hu v hm small atFour up check
  exact ADThirdReserve.from_test w hr r hk (by omega) (by omega) (by omega)
    v (sched g lo hi) cap enough check

end
end Conjectures.Erdos272.Middle.ADJointTree
