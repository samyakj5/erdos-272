module

public import LeanNext.ADLowerCount
public import LeanNext.ADGenericFive

/-! Combine the joint graph and ordinary-interval discount with the
fixed-size caps determined by the current mask. The short triples enter
only through their minimum with the avoidance height. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADGenericCount
open Finset WorstPoint ReserveGrid CoverGraph
open ADDepth (Valid)
open ADLowerCount (atThree shortCost)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n t g k : ℕ} {c u : ℤ}

def saving (n : ℕ) := 2*n-59

def test (g k n h t : ℕ) : Bool :=
  decide (1+(4*(n-4)-4)+atThree g k n h+shortCost g k n h t+ADNine.longCost n t ≤
    n+(n-1)/4+UnequalHigh.pairCount (n-1-h)+saving n)

private theorem short_rows (w : Witness F n c W) (hr : Right F c)
    (v : Valid F c g k) (ht : 4 ≤ t) (top : t ≤ W.card) :
    (smallProgressions F t).card ≤ (smallProgressions F 4).card + shortCost g k n W.card t := by
  unfold shortCost
  split
  · exact ADNine.short_bound w ht top
  apply ADExtended.add_sizes (by decide : 1 ≤ 4)
  intro a low high
  rw [ADDepthCount.portion,ite_eq_left low]
  exact le_min (ADNine.fixed w (high.trans_le top))
    (ADDepthCount.fixed w hr v (by omega) (by omega) (high.trans_le top))

private theorem few_triples (w : Witness F n c W) (hr : Right F c)
    (v : Valid F c g k) (hm : 5 ≤ W.card) :
    min W.card (smallProgressions F 4).card ≤ atThree g k n W.card := by
  unfold atThree
  split
  · exact min_le_left _ _
  have incl : smallProgressions F 4 ⊆ ADPin.part F 3 := by
    intro S hs
    obtain ⟨reg,low⟩ := mem_filter.mp hs
    have := (mem_regular.mp reg).2.2
    exact mem_filter.mpr ⟨reg,by omega⟩
  have := (card_le_card incl).trans
    (ADDepthCount.fixed w hr v (by omega) (by decide) (by omega))
  omega

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 93) (v : Valid F c g k)
    (hm : 5 ≤ W.card) (small : W.card ≤ 10) (ht : 4 ≤ t) (lt : t ≤ W.card)
    (ok : test g k n W.card t = true) : F.card ≤ szabo n := by
  rw [test,decide_eq_true_eq,UnequalHigh.pair_eq] at ok
  have short := short_rows w hr v ht lt
  have few := few_triples w hr v hm
  have charge := ADGenericFive.charge w r hk hn hu hm small ht lt
  have partition := UnequalHigh.partition w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold saving at ok
  unfold szabo
  omega

end
end Conjectures.Erdos272.Middle.ADGenericCount
