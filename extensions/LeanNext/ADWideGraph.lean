module

public import LeanNext.ADWide
public import LeanNext.UnequalHigh

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and Lemma
lem:pairs-graph. Combine the 23:20 reservation with either the
first-hit charge or the protected-pair charge. In the latter case
the graph alternative bounds the number of triple exceptions. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADWideGraph
open Finset WorstPoint CoverGraph UnequalHigh
open scoped BigOperators Classical
noncomputable section

variable {n h E U J : ℕ} {F : Family} {W Y : Block} {c u : ℤ}

def Checks (n h E : ℕ) : Prop :=
  let j := (n-1-h).choose 2
  let l := (n-1).choose 2
  2*(E + 115*lowBound n) < 230*(n+(n-1)/4) + 15*(2*j) ∧
  2*(E + 115*middleBound n) < 230*(n+(n-1)/4) +
    15*max (2*j) (l-edgeLimit n-exceptional n) ∧
  2*(E + 115*lastBound n) < 230*(n+(n-1)/4) + 15*max (2*j) (l-h-exceptional n)

theorem finish (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (charge : 100*(crooked (through F c)).card + 115*(regular F).card ≤ 100*(n-1).choose 2+E)
    (small : (avoidRows F c).card ≤ U)
    (save : 2*(crooked (through F c)).card + J ≤ 2*(n-1).choose 2)
    (price : 2*(E+115*U) < 230*(n+(n-1)/4) + 15*J) : F.card ≤ szabo n := by
  have rows := partition w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  omega

theorem saved (w : Witness F n c W) (cheap : (triples F).card ≤ J) :
    2*(crooked (through F c)).card +
      max (2*(n-1-W.card).choose 2) ((n-1).choose 2-J-exceptional n) ≤ 2*(n-1).choose 2 := by
  have tiny : (ProtectedPairs.singles F c).card ≤ exceptional n :=
    SinglePair.singles_strong w.good w.inside w.point
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have twice := ProtectedPairs.protected_bound w
  omega

theorem bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 100 ≤ n) (hu : n ≤ 299) (high : 5 ≤ W.card)
    (charge : 100*(crooked (through F c)).card + 115*(regular F).card ≤ 100*(n-1).choose 2+E)
    (checks : Checks n W.card E) : F.card ≤ szabo n := by
  obtain ⟨first,second,last⟩ := checks
  by_cases many : lowBound n < (avoidRows F c).card
  · by_cases large : middleBound n < (avoidRows F c).card
    · have graph := CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w high) (by omega)
      exact finish w r hk charge (show (avoidRows F c).card ≤ lastBound n from graph.1)
        (saved w (graph.2 large).2) last
    have prices := at_size (by omega) hu
    rw [atSize,Bool.and_eq_true,Bool.and_eq_true] at prices
    have few := edge_bound w r hk high many prices.1.1
    exact finish w r hk charge (le_of_not_gt large)
      (saved w (show (triples F).card ≤ edgeLimit n by omega)) second
  have root := PairRay.rooted w.good w.inside w.point w.misses
  exact finish w r hk charge (le_of_not_gt many) (J := 2*(n-1-W.card).choose 2)
    (by omega) first

end
end Conjectures.Erdos272.Middle.ADWideGraph
