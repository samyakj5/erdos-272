module

public import LeanNext.ADJointAdvance
public import LeanNext.ADJointOuter

/-! paper/tex/pairs.tex, Lemma lem:pairs-graph and Proposition prop:pairs-long.
Apply the refined first cross-class estimate when the longest visiting
interval has length at most 51. Above this length a coarser estimate
already covers the flat step-one price. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointWide
open Finset WorstPoint ReserveGrid
open CoverGraph (Price avoidRows)
open ADCommonData (chart98 chart49)
open ADJointData (amount)
open UnequalHigh (pairCount exceptional)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h t M a : ℕ} {c u : ℤ}

def baseFee (h : ℕ) := if h = 10 then 2950 else 3200
def target (h a : ℕ) :=
  max (baseFee h+115*(18+a-h-8)) (6340-115*(32-a))

def Limited (F : Family) (n : ℕ) (c : ℤ) (h : ℕ) :=
  ∀ (L v : ℕ), h ≤ L → L ≤ h+8+v → (∀ S ∈ visitors F c 1, S.card ≤ L) →
    ADSchedule.First F n c (baseFee h+115*v)

set_option maxHeartbeats 1200000 in
theorem choice (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 85) (hm : 6 ≤ W.card)
    (cap : Price ((board n).erase c) (avoidRows F c) (n-a))
    (ha : a ≤ 25) (gap : 8+W.card ≤ 18+a)
    (root : (n-1).choose 2-W.card-exceptional n ≤ 2*(n-1-W.card).choose 2)
    (one : ADCommonPrice.Ready chart98 98) (reg : Limited F n c W.card) :
    ∃ t, ADSchedule.First F n c t ∧
      ADJointShift.Shift F c n W.card (n-a) (target W.card a) t := by
  by_cases huge : ∃ I ∈ visitors F c 1, 51 < I.card
  · obtain ⟨I,hi,long⟩ := huge
    have hit := ADJointCrossLow.cross w r hk (by omega) hn (by omega) cap (by omega)
      hi long (by decide)
    have lead := ADJointFirst.first w hr hm (by omega) one
    refine ⟨target W.card a + 115*(32-a),ADJointLower.first_le lead
      (by unfold target; omega),Nat.le_add_right ..,.inr ⟨?_,root⟩⟩
    omega
  push Not at huge
  have useAt (v : ℕ) (small : ∀ S ∈ visitors F c 1, S.card ≤ 18+a+v) :
      ADSchedule.First F n c (target W.card a+115*v) := by
    let z := 18+a-W.card-8+v
    have step := reg (18+a+v) z (by omega) (by unfold z; omega) small
    exact ADJointLower.first_le step (by unfold target z; omega)
  by_cases none : ∀ S ∈ visitors F c 1, S.card ≤ 18+a
  · have step := useAt 0 (by simpa using none)
    rw [Nat.mul_zero,Nat.add_zero] at step
    exact ⟨_,step,le_rfl,.inl rfl⟩
  push Not at none
  obtain ⟨S,mem,large⟩ := none
  obtain ⟨I,hi,maximal⟩ := exists_max_image (visitors F c 1) Finset.card ⟨S,mem⟩
  have long := large.trans_le (maximal S mem)
  have small := huge I hi
  let v := I.card-(18+a)
  have step := useAt v (fun T hT => (maximal T hT).trans (by unfold v; omega))
  have hit := ADJointOuter.crossWide w r hk (by omega) hn (by omega) cap (by omega)
    hi (by omega : I.card-1 < I.card) (by omega)
  refine ⟨_,step,Nat.le_add_right ..,.inr ⟨?_,root⟩⟩
  unfold v
  omega

end
end Conjectures.Erdos272.Middle.ADJointWide
