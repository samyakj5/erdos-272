module

public import LeanNext.ADJointCurve
public import LeanNext.ADJointLower
public import LeanNext.ADClip87

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and Lemma lem:pairs-graph.
Use the actual maximum length of an ordinary visiting interval. After
a fixed length threshold, each extra position raises its admissible
fee by 115 and reduces the first cross class by one member. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointFlexible
open Finset WorstPoint ReserveGrid
open CoverGraph (Price avoidRows)
open ADCommonData (chart98 chart49)
open ADJointData (amount)
open StarIntervalTable (scan scan_block)
open UnequalHigh (exceptional pairCount)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h t M a : ℕ} {c u : ℤ}

def saving (h : ℕ) :=
  if 17 ≤ h then h-(24-h) else if 15 ≤ h then 8 else if 13 ≤ h then 6 else 5

theorem price_ok (w : Witness F n c W) (hu : n ≤ 87) (hm : 6 ≤ W.card) :
    Price ((board n).erase c) (avoidRows F c) (n-saving W.card) := by
  unfold saving
  split
  · exact ADClip87.cap w (by omega) hu
  split
  · exact ADClipWeight.eight w (by omega) (by omega)
  split
  · exact ADClipSlack.six w (by omega) (by omega)
  exact ADClipPrime.five w hm

def target (h a : ℕ) :=
  max (3440+115*(20+a-h-8)) (6340-115*(37-a))

def applyCut (n h : ℕ) : Bool :=
  decide (h ≤ 25 ∧ pairCount (n-1)-h-exceptional n ≤ 2*pairCount (n-1-h))

def charge (n h a : ℕ) := if applyCut n h then target h a else 6340

def valid (n h a : ℕ) :=
  if applyCut n h then 8+h ≤ 20+a ∧ a ≤ 25 else True

set_option maxRecDepth 12000 in
set_option maxHeartbeats 14000000 in
theorem fee : ADJointCurve.check chart98 98 8 3440 = true := by decide +kernel

theorem allowed (n h : ℕ) : valid n h (saving h) := by
  unfold valid applyCut
  split
  next ok =>
    rw [decide_eq_true_eq] at ok
    unfold saving
    split_ifs <;> omega
  trivial

theorem ordinary (w : Witness F n c W) (hr : Right F c) (hu : n ≤ 87) (hm : 6 ≤ W.card)
    (one : ADCommonPrice.Ready chart98 98) (_ha : a ≤ 25) (gap : 8+W.card ≤ 20+a)
    (v : ℕ) (limited : v = 37-a ∨ ∀ S ∈ visitors F c 1, S.card ≤ 20+a+v) :
    ADSchedule.First F n c (target W.card a + 115*v) := by
  rcases limited with full|short
  · exact ADJointLower.first_le (ADJointFirst.first w hr hm (by omega) one)
      (by unfold target; omega)
  let z := 20+a-W.card-8+v
  have pass := ADJointCurve.transfer fee (by decide) z
  have step := ADJointLimit.first w hr one (by omega) pass
    (by omega : W.card ≤ 20+a+v) (by unfold z; omega) short
  exact ADJointLower.first_le step (by unfold z target; omega)

set_option maxHeartbeats 1200000 in
theorem choice (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 87) (hm : 6 ≤ W.card)
    (cap : Price ((board n).erase c) (avoidRows F c) (n-a))
    (ok : valid n W.card a) (one : ADCommonPrice.Ready chart98 98) :
    ∃ t, ADSchedule.First F n c t ∧
      ADJointShift.Shift F c n W.card (n-a) (charge n W.card a) t := by
  unfold valid at ok
  unfold charge
  by_cases use : applyCut n W.card = true
  case neg =>
    rw [ite_eq_right use]
    exact ⟨6340,ADJointFirst.first w hr hm (by omega) one,le_rfl,.inl rfl⟩
  rw [ite_eq_left use] at ok ⊢
  obtain ⟨gap,ha⟩ := ok
  rw [applyCut,decide_eq_true_eq,UnequalHigh.pair_eq,UnequalHigh.pair_eq] at use
  by_cases none : ∀ S ∈ visitors F c 1, S.card ≤ 20+a
  · have step := ordinary w hr hu hm one ha gap 0 (.inr (by simpa using none))
    rw [Nat.mul_zero,Nat.add_zero] at step
    exact ⟨_,step,le_rfl,.inl rfl⟩
  push Not at none
  obtain ⟨S,mem,large⟩ := none
  obtain ⟨I,hi,maximal⟩ := exists_max_image (visitors F c 1) Finset.card ⟨S,mem⟩
  have long := large.trans_le (maximal S mem)
  let L := min I.card 57
  let v := L-(20+a)
  have limit : v = 37-a ∨ ∀ T ∈ visitors F c 1, T.card ≤ 20+a+v := by
    by_cases huge : 57 ≤ I.card
    · left
      unfold v L
      omega
    right
    intro T hT
    exact (maximal T hT).trans (by unfold v L; omega)
  have step := ordinary w hr hu hm one ha gap v limit
  have hit := ADJointCrossLow.cross w r hk (by omega) hn (by omega) cap (by omega)
    hi (by unfold L; omega : L-1 < I.card) (by unfold L; omega)
  refine ⟨_,step,Nat.le_add_right ..,.inr ⟨?_,use.2⟩⟩
  unfold v L at *
  omega

def row (n h : ℕ) :=
  ADJointShift.row amount (charge n h (saving h)) n h (n-saving h)

def band (n low len : ℕ) := scan (fun j => row n (low+j)) len

theorem band_ok {low len : ℕ} (ok : band n low len = true)
    (hl : low ≤ h) (hu : h < low+len) : row n h = true :=
  scan_block (f := row n) ok hl hu

end
end Conjectures.Erdos272.Middle.ADJointFlexible
