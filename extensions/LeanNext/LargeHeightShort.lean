module

public import LeanNext.LargeHeightDouble

/-!
Equation lg:required of paper/tex/large.tex with the fixed-pair count
below each threshold j ≤ k. Round down at each nonordinary step.
For j=4 the three short regular rows are used instead.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightShort
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightCap (saving)
open LargeHeightRoot (rooted)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n h k t j : ℕ} {W Y : Block} {c x : ℤ}

def raw (n j : ℕ) :=
  (if j = 4 then 3 else LargeHeightCap.triples j) +
    ADFinal.total (fun i => capacity j ((n-1)/(i+1))/4) ((n-1)/(j-1)-1)

theorem long_sum (n j t : ℕ) :
    ADFinal.total (fun i => capacity j ((n-1)/(i+1))/4) (t-1) =
      ∑ i ∈ Icc 2 t, capacity j ((n-1)/i)/4 := by
  induction t with
  | zero => simp [ADFinal.total]
  | succ t ih =>
    by_cases zero : t = 0
    · subst t; simp [ADFinal.total]
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero zero
    rw [Nat.succ_sub_one,ADFinal.total,sum_Icc_succ_top (by omega)]
    rw [Nat.succ_sub_one] at ih
    rw [ih]

theorem one (w : Witness F n c W) (r : Second F c x Y)
    (hj : 4 ≤ j) (height : j ≤ Y.card) :
    (regular F).card ≤ (ordinary F).card + raw n j := by
  have before : (smallProgressions F j).card ≤
      if j = 4 then 3 else LargeHeightCap.triples j := by
    split
    next eq => subst j; exact HighAvoid.regular_three w r height
    rw [LargeHeightCap.triples_eq]
    exact r.short_regular w height (WitnessSplit.second_le w r)
  rw [raw,long_sum,← Nat.add_assoc]
  refine (regular_split w (show 2 ≤ j by omega)).trans
    (Nat.add_le_add (Nat.add_le_add_left before _) ?_)
  apply sum_le_sum
  intro d hd
  have lo := (mem_Icc.mp hd).1
  have price := step_capacity w (by omega : 2 ≤ j) (by omega : 0 < d)
  omega

def cap (n k : ℕ) := LargeHeightAnyExact.least (raw n) 4 (k-4)

theorem regular_price (w : Witness F n c W) (r : Second F c x Y)
    (hk : 4 ≤ k) (height : k ≤ Y.card) :
    (regular F).card ≤ (ordinary F).card + cap n k := by
  have price (j : ℕ) (le : 4+j ≤ Y.card) :
      (regular F).card ≤ (ordinary F).card + LargeHeightAnyExact.least (raw n) 4 j := by
    induction j with
    | zero => exact one w r (by decide : 4 ≤ 4) le
    | succ j ih =>
      rw [LargeHeightAnyExact.least]
      have first := ih (by omega)
      have last := one w r (by omega : 4 ≤ 4+(j+1)) le
      omega
  exact price (k-4) (by omega)

def demand (n h k : ℕ) := n+(n-1)/4+(saving n h+1)/2-cap n k

def allRows (n k : ℕ) := UnequalHigh.pairCount (n-1)+n+(n-1)/4-cap n k

theorem required (w : Witness F n c W) (r : Second F c x Y)
    (hk : 4 ≤ k) (height : k ≤ Y.card) (bad : szabo n < F.card) :
    allRows n k ≤ (ordinary F).card+(avoidRows F c).card+(rooted F c).card ∧
    demand n W.card k ≤ (ordinary F).card+(avoidRows F c).card := by
  have low := hk.trans height
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have split := w.divide
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [eq] at split
  have room := regular_price w r hk height
  have root := ADWideGraph.saved w (HighAvoid.crooked_three w r low)
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  simp only [allRows,demand,saving,UnequalHigh.pair_eq,rooted]
  unfold szabo at bad
  omega

end
end Conjectures.Erdos272.Middle.LargeHeightShort
