module

public import LeanNext.ShortPairRebate
public import LeanNext.FixedBridgeThird

/-! Combine the three long-row bounds at slope 144. On the ordinary
grid the two slopes 171 and 172 enter with weights 28 and 153.
The three sets of 90 auxiliary cells cost at most
(181 + 216 + 216) times 1140 covered triples in the scaled bound. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ShortPairSupport
open Finset TriplePrice WorstPoint
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {n : ℕ}

private def check (n : ℕ) : Bool :=
  decide (171*(8*n+90) ≤ LargeHeightGrid.cap n 171 + 1140 ∧
    172*(8*n+90) ≤ LargeHeightGrid.cap n 172 + 1140 ∧
    144*(8*((n-1)/2+1)+90) ≤ LargeHeightGrid.cap ((n-1)/2+1) 144 + 1140 ∧
    144*(8*((n-1)/3+1)+90) ≤ LargeHeightGrid.cap ((n-1)/3+1) 144 + 1140)

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4000 in
private theorem checked : ∀ i ∈ range 155, check (145+i) = true := by decide +kernel

private theorem first (hf : Good F) (hb : Inside n F) (hn : 145 ≤ n)
    (low : 171*(8*n+90) ≤ LargeHeightGrid.cap n 171 + 1140)
    (high : 172*(8*n+90) ≤ LargeHeightGrid.cap n 172 + 1140) :
    216*(144*((longProgressions F 16 1).card+90)) ≤
      181*(LargeHeightFrame.intervals (ordinary F)).card + FixedBridgeThird.ordinaryCap n 144 + 181*1140 := by
  have incl : LargeHeightFrame.intervals (longProgressions F 16 1) ⊆ LargeHeightFrame.intervals (ordinary F) := by
    intro T ht
    obtain ⟨I,hi,sub⟩ := mem_biUnion.mp ht
    exact mem_biUnion.mpr ⟨I,(mem_filter.mp hi).1,sub⟩
  have line (s : ℕ) (ok : s*(8*n+90) ≤ LargeHeightGrid.cap n s + 1140) :
      s*((longProgressions F 16 1).card+90) ≤ (LargeHeightFrame.intervals (ordinary F)).card + LargeHeightGrid.cap n s + 1140 := by
    have eq : (n-1)/1+1 = n := by omega
    have one := ShortPairRebate.step hf hb (by decide : 0 < 1) Subset.rfl s
      (by omega) (by rw [eq]; exact ok)
    rw [eq] at one
    exact one.trans (Nat.add_le_add_right (Nat.add_le_add_right (card_le_card incl) _) _)
  have u := line 171 low
  have v := line 172 high
  change _ ≤ 181*(LargeHeightFrame.intervals (ordinary F)).card + (28*LargeHeightGrid.cap n 171 + 153*LargeHeightGrid.cap n 172) + 181*1140
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
theorem pack (hf : Good F) (hb : Inside n F) (hn : 145 ≤ n) (hu : n ≤ 299) :
    216*(∑ X ∈ F, (privateSet X).card) +
      216*(144*((longProgressions F 16 1).card + (longProgressions F 16 2).card +
        (longProgressions F 16 3).card)) + 7699260 ≤ FixedBridgeThird.budget n 144 := by
  have ok := checked (n-145) (mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le hn,check,decide_eq_true_eq] at ok
  have cover := FixedBridgeThird.combined hf hb
    (show longProgressions F 16 2 ⊆ byStep (regular F) 2 from filter_subset ..)
    (show longProgressions F 16 3 ⊆ byStep (regular F) 3 from filter_subset ..)
  have one := first hf hb hn ok.1 ok.2.1
  have two := ShortPairRebate.step hf hb (by decide : 0 < 2) Subset.rfl 144 (by omega) ok.2.2.1
  have three := ShortPairRebate.step hf hb (by decide : 0 < 3) Subset.rfl 144 (by omega) ok.2.2.2
  rw [FixedBridgeThird.budget,LargeHeightCap.triples_eq,LargeHeightCap.triples_eq]
  linarith only [cover,one,two,three]

end
end Conjectures.Erdos272.Middle.ShortPairSupport
