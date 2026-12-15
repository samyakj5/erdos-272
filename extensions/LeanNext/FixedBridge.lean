module

public import LeanNext.LargeHeightPrimeShort
public import LeanNext.LargeHeightLookup

/-!
Proposition lg:high, fixed pair below the threshold, in
paper/tex/large.tex after equation lg:lines. Pool the rooted and
avoiding families before charging any exceptional labels. This
pays the label allowance just once. The progression cutoff j
is independent of the cutoff k on crooked rows.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.FixedBridge
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightRoot (rooted)
open LargeHeightPrimeShort (allRows)
open scoped Classical BigOperators
noncomputable section

variable {F : Family} {n k j q t e : ℕ} {c x : ℤ} {W Y : Block}

def tall (F : Family) (c : ℤ) (k : ℕ) :=
  ((rooted F c).filter fun X => k ≤ X.card) ∪ avoidRows F c

theorem sub (F : Family) (c : ℤ) (k : ℕ) :
    tall F c k ⊆ F :=
  union_subset (fun _ h => (mem_through.mp (mem_crooked.mp (mem_filter.mp h).1).1).1)
    (fun _ h => (mem_crooked.mp (mem_avoids.mp h).1).1)

theorem bad (F : Family) (c : ℤ) (k : ℕ) : ∀ X ∈ tall F c k, ¬ AP X := by
  intro X hx
  rcases mem_union.mp hx with hr|hu
  · exact (mem_crooked.mp (mem_filter.mp hr).1).2
  exact (mem_crooked.mp (mem_avoids.mp hu).1).2

theorem large (w : Witness F n c W) (r : Second F c x Y) (hk : k ≤ Y.card) :
    ∀ X ∈ tall F c k, k ≤ X.card := by
  intro X hx
  rcases mem_union.mp hx with hr|hu
  · exact (mem_filter.mp hr).2
  exact hk.trans ((WitnessSplit.second_le w r).trans (w.lower X
    (mem_avoids.mpr ⟨sub F c k hx,(mem_avoids.mp hu).2⟩)))

theorem enough (w : Witness F n c W) (r : Second F c x Y) (hk : k ≤ Y.card) :
    (avoidRows F c).card + (rooted F c).card ≤ (tall F c k).card + (n-2) := by
  have dis : Disjoint ((rooted F c).filter fun X => k ≤ X.card) (avoidRows F c) := by
    apply disjoint_left.mpr
    intro X hx hy
    exact (mem_avoids.mp hy).2 (mem_through.mp (mem_crooked.mp (mem_filter.mp hx).1).1).2
  rw [tall,card_union_of_disjoint dis]
  have short := LargeHeightRoot.short w r hk
  have part : ((rooted F c).filter fun X => k ≤ X.card).card +
      ((rooted F c).filter fun X => ¬ k ≤ X.card).card =
      (rooted F c).card := card_filter_add_card_filter_not (fun X : Block => k ≤ X.card)
  omega

def passes (n j t e : ℕ) : Bool :=
  decide (8*(7*t*allRows n j) >
    8*LargeHeightCap.triples n + 7*LargeHeightGrid.cap n (8*t) +
      8*LargeHeightGrid.cap ((n-1)/2+1) (7*t) + 8*(e + 7*t*(n-2)))

theorem paid (w : Witness F n c W) (r : Second F c x Y)
    (hj : 4 ≤ j) (room : 2*j ≤ n) (cut : j ≤ Y.card) (hk : k ≤ Y.card)
    (rate : 7*t ≤ q)
    (bill : q*(tall F c k).card ≤
      (∑ X ∈ tall F c k, (privateSet X).card) + e)
    (ok : passes n j t e = true) : F.card ≤ szabo n := by
  by_contra! over
  have first := (LargeHeightPrimeShort.required w r hj room cut over).1
  have need : allRows n j ≤ LargeHeightPrimeShort.cells F j + (tall F c k).card + (n-2) := by
    have := enough w r hk
    omega
  have low := Nat.mul_le_mul_left (7*t) need
  rw [mul_add,mul_add] at low
  have line := LargeHeightPrime.pack w.good w.inside (by omega)
    (show longProgressions F j 2 ⊆ byStep (regular F) 2 from filter_subset ..) t
  have cost := (Nat.mul_le_mul_right (tall F c k).card rate).trans (bill.trans
    (Nat.add_le_add_right (sum_le_sum_of_subset (sub F c k)) _))
  unfold LargeHeightPrimeShort.cells at low
  simp only [passes,LargeHeightCap.triples_eq,decide_eq_true_eq] at ok
  omega

def test (n k j : ℕ) :=
  passes n j (LargeHeightLookup.price k/7) (LargeHeightLookup.rebate n k)

theorem checked (w : Witness F n c W) (r : Second F c x Y)
    (hu : n ≤ 299) (hj : 4 ≤ j) (room : 2*j ≤ n) (cut : j ≤ Y.card)
    (lo : 10 ≤ k) (hk : k ≤ Y.card)
    (ok : test n k j = true) : F.card ≤ szabo n := by
  have bill := LargeHeightAnyCost.family (w.good.sub (sub F c k))
    (w.inside.sub (sub F c k)) hu lo (bad F c k) (large w r hk)
  rw [test,LargeHeightLookup.price_eq,LargeHeightLookup.rebate_eq] at ok
  exact paid w r hj room cut hk (by omega) bill ok

end
end Conjectures.Erdos272.Middle.FixedBridge
