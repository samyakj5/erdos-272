module

public import LeanNext.LargeHeightLine

/-!
Proposition lg:high and equations lg:required, lg:boost,
lg:lines of paper/tex/large.tex. A supporting line can pay the
ordinary intervals and the avoiders at a common rate s. The
remaining charge is only on the avoiders. This form has no
assumption on the ordinary count and no iterative calculation.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightLinear
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightCap (saving other triples_eq)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h E q e s : ℕ} {c x : ℤ}

/-- Required combined number of ordinary intervals and crooked
avoiders in any counterexample. -/
def demand (n h : ℕ) := n+(n-1)/4+(saving n h+1)/2-other n-3

def needed (n h E : ℕ) :=
  (230*(n+(n-1)/4)+15*saving n h-2*E+229)/230

def passes (n h E q e s : ℕ) : Bool :=
  decide (s*demand n h + (q-s)*needed n h E + LargeHeightCap.triples (s+3) >
    LargeHeightCap.triples n + s*HighTariff.m0 (s+3) + 1 + e)

theorem lower (w : Witness F n c W) (r : Second F c x Y) (hk : 4 ≤ Y.card)
    (bad : szabo n < F.card) (bill : HighAvoid.Charge F n c E) :
    demand n W.card ≤ (ordinary F).card + (avoidRows F c).card ∧
    needed n W.card E ≤ (avoidRows F c).card := by
  constructor
  · have demand_bound := LargeHeightCap.ordinary_needed w r hk bad le_rfl
    unfold LargeHeightCap.required at demand_bound
    unfold demand
    omega
  have few := HighAvoid.crooked_three w r hk
  have fails : ¬ HighAvoid.Paid n W.card E (avoidRows F c).card (n-2) :=
    fun h => bad.not_ge (HighAvoid.finish w r hk bill le_rfl few h)
  unfold HighAvoid.Paid at fails
  simp only [needed,saving,UnequalHigh.pair_eq]
  omega

theorem compare (w : Witness F n c W) (r : Second F c x Y) (hk : 4 ≤ Y.card)
    (bill : HighAvoid.Charge F n c E)
    (cost : q*(avoidRows F c).card ≤ (∑ X ∈ avoidRows F c, (privateSet X).card)+e)
    (hs : s ≤ q) (test : passes n W.card E q e s = true) : F.card ≤ szabo n := by
  by_contra! bad
  obtain ⟨total,minimum⟩ := lower w r hk bad bill
  have high := LargeHeightLine.line w.good w.inside s
  have sub : avoidRows F c ⊆ F := fun _ h => (mem_crooked.mp (mem_avoids.mp h).1).1
  have subset : (∑ X ∈ avoidRows F c, (privateSet X).card) ≤
      ∑ X ∈ F, (privateSet X).card := sum_le_sum_of_subset sub
  have combined := Nat.mul_le_mul_left s total
  have boost := Nat.mul_le_mul_left (q-s) minimum
  have monotone := Nat.mul_le_mul_right (avoidRows F c).card hs
  rw [Nat.mul_add] at combined
  have split : (q-s)*(avoidRows F c).card = q*(avoidRows F c).card-s*(avoidRows F c).card := by
    rw [Nat.sub_mul]
  simp only [passes,triples_eq,decide_eq_true_eq] at test
  omega

/-- Supporting slope at the ordinary demand left after covering
the required number of crooked avoiders. -/
def slope (n h E q : ℕ) :=
  min q (HighTariff.w0 (demand n h - needed n h E) - 3)

end
end Conjectures.Erdos272.Middle.LargeHeightLinear
