module

public import LeanNext.ADJointTwin
public import LeanNext.ADJointMarked
public import LeanNext.ADJointAxisGraph

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-budget.
Fix the occupancy of step four before starting the recursive test.
Every larger mask retains this information, so the improved step-two
estimate can be supplied at every level of the recursion. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointPairTree
open Finset WorstPoint ReserveGrid CoverGraph ADCommonData
open ADDepth (Valid flagged)
open ADJointData (amount)
open ADJointTree (cost)
open StarIntervalTable (scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {c u : ℤ} {k p t M : ℕ}

def plan (k w h : ℕ) :=
  if flagged k 4 ∧ w = 40 then ADJointTwin.price h else amount w h

def paid (p h M k : ℕ) :=
  if k = 0 ∧ 14 ≤ h ∧ h ≤ 26 then ADJointAxisGraph.test 82 h 6 M else
  ADTree.tree (cost (plan k) p 82 h) (ADJointShift.leaf (plan k) p 82 h M)
    82 h M 4 6 k

def row (p h M : ℕ) := scan (paid p h M) 33

theorem can (w : Witness F 82 c W) (hr : Right F c) (hm : 6 ≤ W.card)
    (step : ADSchedule.First F 82 c t) (mid : ADCommonPrice.Ready chart49 49)
    (v : Valid F c 6 k) (g : ℕ) (lo : 6 ≤ g) (hi : g ≤ 10) :
    ADDepthCharge.Can F 82 c g (cost (plan k) t 82 W.card) := by
  intro B sub ho i act
  have original := ADJointTree.can w hr hm (by decide) step mid ADJointData.valid
    g lo hi B sub ho i act
  by_cases one : i = 1
  · rw [cost,ite_eq_left one] at original ⊢
    exact original
  rw [cost,ite_eq_right one] at original ⊢
  unfold plan
  split
  next special =>
    have pos := (ADFront.mem_mixed.mp act).1
    have two : i = 2 := by
      by_contra ne
      have low : (82-1)/i < 40 :=
        (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
      omega
    subst i
    have occ := ADDepth.occupied v (by decide) special.1
    have four : 4 ∈ ADFront.mixed F c g :=
      ADFront.mem_mixed.mpr ⟨by decide,by omega,occ⟩
    exact ADJointTwin.slot w hr hm rfl mid B sub ho act four (by omega)
  exact original

set_option maxHeartbeats 1600000 in
theorem of_row (w : Witness F 82 c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : 6 ≤ W.card)
    (cap : Price ((board 82).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (step : ADSchedule.First F 82 c t) (mid : ADCommonPrice.Ready chart49 49)
    (save : ADJointShift.Shift F c 82 W.card M p t)
    (ok : row p W.card M = true) : F.card ≤ szabo 82 := by
  obtain ⟨k,bound,v⟩ := ADDepth.classify F c 6
  have yes := scan_sound (f := paid p W.card M) ok (show k < 33 from bound)
  unfold paid at yes
  split at yes
  next empty =>
    obtain ⟨rfl,_⟩ := empty
    exact ADJointAxisGraph.from_test w r hk (by decide) (by omega) cap enough
      (by decide) v yes
  exact ADJointShift.of_tree (fuel := 4) (g := 6) (k := k)
    (C := plan k) (p := p) (t := t) (M := M)
    w hr r hk (by decide) (by decide) (by omega) cap enough (can w hr hm step mid v)
    save (by decide) (by decide : 6+4 ≤ 10) bound v yes

end
end Conjectures.Erdos272.Middle.ADJointPairTree
