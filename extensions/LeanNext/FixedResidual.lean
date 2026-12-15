module

public import LeanNext.FixedBlocked
public import LeanNext.FixedMarks

/-! The fixed cost after charging the blocked visitors on the grid
between their common marks. Keep an arbitrary nonnegative allowance
and explicit payments attached to individual obstruction moduli. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedResidual
open Finset ReserveGrid PairBlockers StarNegative
open FixedBlocked (overlaps triples pair_cost triple_cost)
open FixedMarks (amount markedBill)
open scoped Classical BigOperators
noncomputable section

variable {n m g A u i j k extra : ℕ} {B : Finset ℕ} {f : ℕ → ℕ}

def Paid (n m g : ℕ) (B : Finset ℕ) (f : ℕ → ℕ) (extra : ℕ) : Prop :=
  21 * amount n m g B + 10 * overlaps n B + 20 * triples n B ≤
    10 * (∑ i ∈ B, low n i) + (extra + ∑ i ∈ B, f i) / 5

theorem fixed (dom : StarLow.Domain n m g A B) (hw : u ≤ 105) (pay : Paid n m g B f extra) :
    StarLow.Fixed n m g A u B ((extra + ∑ i ∈ B, f i : ℕ) : ℤ) := by
  intro c x y z h _ _
  have hpool := pair_cost h.point dom.candidates
  have hquota := triple_cost h.point dom.candidates
  have hcap := FixedMarks.marked_bound h B z
  have cost := Nat.mul_le_mul hw ((min_le_right (blockedCap n m B)
    (StarLeaves.markedCost n m g x y z B)).trans hcap)
  have hc := Int.ofNat_le.mpr cost
  rw [Nat.cast_mul,Nat.cast_mul] at hc
  unfold Paid at pay
  unfold StarLeaves.markedOverhead
  omega

theorem paid_empty (n m g : ℕ) (f : ℕ → ℕ) (extra : ℕ) : Paid n m g ∅ f extra := by
  simp [Paid,amount,Blocked,overlaps,triples]

theorem one (h : 21 * amount n m g {i} ≤ 10 * low n i + (extra + f i) / 5) :
    Paid n m g {i} f extra := by
  simpa [Paid,overlaps,triples,before,FixedBlocked.filter_last] using h

theorem two (ij : i < j)
    (h : 21 * amount n m g {i,j} + 10 * upper n (i*j) ≤
      10 * (low n i + low n j) + (extra + (f i + f j)) / 5) :
    Paid n m g {i,j} f extra := by
  simpa [Paid,overlaps,triples,before,filter_insert,FixedBlocked.filter_last,
    ij.ne,ij,not_lt.mpr ij.le] using h

theorem three (ij : i < j) (jk : j < k)
    (h : 21 * amount n m g {i,j,k} +
      10 * (upper n (i*j) + upper n (i*k) + upper n (j*k)) +
      20 * ((n-1)/(i*k) * ((n-1)/(j*k))) ≤
      10 * (low n i + low n j + low n k) + (extra + (f i + f j + f k)) / 5) :
    Paid n m g {i,j,k} f extra := by
  have ik := ij.trans jk
  simpa [Paid,overlaps,triples,before,filter_insert,FixedBlocked.filter_last,ij.ne,ik.ne,jk.ne,
    ij,ik,jk,not_lt.mpr ij.le,not_lt.mpr ik.le,not_lt.mpr jk.le,Nat.add_assoc] using h

end
end Conjectures.Erdos272.Middle.FixedResidual
