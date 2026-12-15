module

public import LeanNext.ADDepthCount
public import LeanNext.ADLowerMissing
public import LeanNext.ADLowerFive

/-! Direct estimates at small avoidance heights on boards 80 through 93.
A long ordinary member reduces the number of crooked avoiders. When
there is none, the ordinary progression count loses at least 45.
The zero mask uses the unrestricted fixed-size bounds for short rows. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADLowerCount
open Finset WorstPoint ReserveGrid CoverGraph
open ADDepth (Valid)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y I : Block} {n t g k : ℕ} {c u : ℤ}

def atThree (g k n h : ℕ) : ℕ :=
  if k = 0 then h else min h (ADDepthCount.total g k n 3)

def shortCost (g k n h t : ℕ) : ℕ :=
  if k = 0 then h*(t.choose 3-4)
  else ADFinal.total (ADDepthCount.portion g k n h) (t-1)

def test (g k n h t : ℕ) : Bool :=
  decide (1+(4*(n-4)-4)+atThree g k n h+shortCost g k n h t+ADNine.longCost n t ≤
    n+(n-1)/4+UnequalHigh.pairCount (n-1-h)+min 45 (n-43))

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

private theorem basic (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (v : Valid F c g k)
    (hm : 6 ≤ W.card) (small : W.card ≤ 10) :
    (avoidRows F c).card + (smallProgressions F 4).card ≤
      4*(n-4)-4 + atThree g k n W.card := by
  unfold atThree
  split
  · exact ADNine.matching w r hk (by omega) (by omega)
  exact ADDepthCount.combined w hr r hk v (by omega) (by omega) (by omega)

private theorem central (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 93) (v : Valid F c g k)
    (hm : 6 ≤ W.card) (small : W.card ≤ 10) (hi : I ∈ ordinary F) (len : n ≤ I.card+8) :
    (avoidRows F c).card + (crooked (through F c)).card + (n-1-W.card).choose 2 +
      (n-43) + (smallProgressions F 4).card ≤
      4*(n-4)-4 + (n-1).choose 2 + atThree g k n W.card := by
  have mem := step_sub (F := F) Subset.rfl 1 hi
  have line := byStep_line (F := F) Subset.rfl hi
  have count := ADLowerFive.discount_triples w r hk (by omega) hn hu mem line (by omega)
  unfold atThree
  by_cases zero : k = 0
  · rw [ite_eq_left zero]
    omega
  rw [ite_eq_right zero]
  have incl : smallProgressions F 4 ⊆ ADPin.part F 3 := by
    intro S hs
    obtain ⟨reg,low⟩ := mem_filter.mp hs
    have := (mem_regular.mp reg).2.2
    exact mem_filter.mpr ⟨reg,by omega⟩
  have few := (card_le_card incl).trans (ADDepthCount.fixed w hr v (by omega) (by decide) (by omega))
  have discount := ADLowerFive.discount w r hk (by omega) hn hu mem line
  omega

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 93) (v : Valid F c g k)
    (hm : 6 ≤ W.card) (small : W.card ≤ 10) (ht : 4 ≤ t) (lt : t ≤ W.card)
    (ok : test g k n W.card t = true) : F.card ≤ szabo n := by
  rw [test,decide_eq_true_eq,UnequalHigh.pair_eq] at ok
  have short := short_rows w hr v ht lt
  have partition := UnequalHigh.partition w r hk
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  by_cases has : ∃ I ∈ ordinary F, n ≤ I.card+8
  · obtain ⟨I,hi,len⟩ := has
    have discount := central w hr r hk hn hu v hm small hi len
    have long := ADNine.long_bound (k := t) w (by omega)
    omega
  have miss : ∀ S ∈ ordinary F, S.card+8 < n :=
    fun S hs => lt_of_not_ge (fun len => has ⟨S,hs,len⟩)
  have long := ADLowerMissing.long w hn hu ht (by omega) miss
  have count := basic w hr r hk hn v hm small
  have root := PairRay.rooted w.good w.inside w.point w.misses
  omega

end
end Conjectures.Erdos272.Middle.ADLowerCount
