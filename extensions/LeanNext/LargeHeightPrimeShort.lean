module

public import LeanNext.LargeHeightShort
public import LeanNext.LargeHeightPrime

/-!
Equations lg:required and lg:lines of paper/tex/large.tex. Leave the
step-two long rows out of the capacity bound. The ordinary and parity
supporting lines price them together with the private triples.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightPrimeShort
open Finset TriplePrice WorstPoint CoverGraph
open LargeHeightCap (saving)
open LargeHeightRoot (rooted)
open LargeHeightShort (raw)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n k : ℕ} {W Y : Block} {c x : ℤ}

def spare (n k : ℕ) := raw n k - capacity k ((n-1)/2)/4

def cells (F : Family) (k : ℕ) := (ordinary F).card+(longProgressions F k 2).card

theorem regular_price (w : Witness F n c W) (r : Second F c x Y)
    (hk : 4 ≤ k) (room : 2*k ≤ n) (height : k ≤ Y.card) :
    (regular F).card ≤ cells F k + spare n k := by
  have short : (smallProgressions F k).card ≤
      if k = 4 then 3 else LargeHeightCap.triples k := by
    split
    next eq => subst k; exact HighAvoid.regular_three w r height
    rw [LargeHeightCap.triples_eq]
    exact r.short_regular w height (WitnessSplit.second_le w r)
  let D := Icc 2 ((n-1)/(k-1))
  have two : 2 ∈ D := by
    refine mem_Icc.mpr ⟨le_rfl,(Nat.le_div_iff_mul_le (by omega : 0 < k-1)).mpr ?_⟩
    omega
  have rows := regular_split w (by omega : 2 ≤ k)
  have cost : (∑ d ∈ D.erase 2, (longProgressions F k d).card) ≤
      ∑ d ∈ D.erase 2, capacity k ((n-1)/d)/4 := by
    apply sum_le_sum
    intro d hd
    have lo := (mem_Icc.mp (mem_erase.mp hd).2).1
    have := step_capacity w (by omega : 2 ≤ k) (by omega : 0 < d)
    omega
  rw [← sum_erase_add D _ two] at rows
  rw [cells,spare,raw,LargeHeightShort.long_sum,
    ← sum_erase_add D (fun d => capacity k ((n-1)/d)/4) two]
  omega

def demand (n h k : ℕ) := n+(n-1)/4+(saving n h+1)/2-spare n k

def allRows (n k : ℕ) := UnequalHigh.pairCount (n-1)+n+(n-1)/4-spare n k

theorem required (w : Witness F n c W) (r : Second F c x Y)
    (hk : 4 ≤ k) (room : 2*k ≤ n) (height : k ≤ Y.card) (bad : szabo n < F.card) :
    allRows n k ≤ cells F k+(avoidRows F c).card+(rooted F c).card ∧
    demand n W.card k ≤ cells F k+(avoidRows F c).card := by
  have low := hk.trans height
  have tiny := (TwoPairs.three_le_second_iff w r).mp (by omega)
  have split := w.divide
  have eq : gaps F c = avoidRows F c := by
    ext T
    simp only [gaps,avoidRows,mem_crooked,mem_avoids]
    tauto
  rw [eq] at split
  have cap := regular_price w r hk room height
  have root := ADWideGraph.saved w (HighAvoid.crooked_three w r low)
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  simp only [allRows,demand,saving,UnequalHigh.pair_eq,rooted]
  unfold szabo at bad
  omega

end
end Conjectures.Erdos272.Middle.LargeHeightPrimeShort
