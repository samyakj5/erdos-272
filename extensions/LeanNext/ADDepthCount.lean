module

public import LeanNext.ADDepth

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-regular,
and Lemma lem:pairs-graph. For each short size t and each step d
choose the occupied visitor that forces the largest reach in d.
Take the minimum with the fixed-size estimate separately for every t.
At size three use the joint matching inequality. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADDepthCount
open Finset WorstPoint ReserveGrid CoverGraph
open ADDepth (Valid reach)
open ADPin (part)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n t h k g u₀ : ℕ} {c u : ℤ}

def units (g k n t d : ℕ) := min (t-reach g k d) ((n-1)/d+2-t)
def total (g k n t : ℕ) := ADFinal.total (units g k n t) ((n-1)/(t-1))
def portion (g k n h t : ℕ) :=
  if 4 ≤ t then min (h*t.choose 2) (total g k n t) else 0

theorem fixed (w : Witness F n c W) (hr : Right F c) (v : Valid F c g k)
    (pos : 0 < k) (lo : 3 ≤ t) (top : t < W.card) :
    (part F t).card ≤ total g k n t := by
  rw [total,ADFinal.total_eq]
  refine le_trans (count_cover (B := Icc 1 ((n-1)/(t-1))) (byStep (part F t)) ?_) ?_
  · intro S hs
    obtain ⟨reg,sz⟩ := mem_filter.mp hs
    have line := (mem_regular.mp reg).2.1.line
    have width := (line.bounds (w.inside (regular_sub _ reg))).2.2
    rw [sz] at width
    have bound : step S ≤ (n-1)/(t-1) := by
      apply (Nat.le_div_iff_mul_le (show 0 < t-1 by omega)).mpr
      rw [Nat.mul_comm]
      omega
    exact ⟨step S,mem_Icc.mpr ⟨line.pos,bound⟩,mem_byStep.mpr ⟨hs,rfl⟩⟩
  apply sum_le_sum
  intro d hd
  have positive : 0 < d := (mem_Icc.mp hd).1
  obtain ⟨a,act,bound⟩ := ADDepth.step v pos positive
  refine (ADExtended.step_indices w hr act act top d).trans
    ((ADWidth.width w.point positive t a a).trans ?_)
  unfold units ADMultiDirect.reach
  omega

theorem combined (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (v : Valid F c g k) (pos : 0 < k) (hm : 5 ≤ W.card)
    (room : 2*W.card+6 ≤ n) :
    (avoidRows F c).card + (smallProgressions F 4).card ≤
      4*(n-4)-4 + min W.card (total g k n 3) := by
  have matchBound := ADNine.matching w r hk hm room
  have avoid := (CoverGraph.bounds w r hk (by omega) (CoreDivisors.price_lt w hm) (by omega)).1
  have triples : smallProgressions F 4 ⊆ part F 3 := by
    intro S hs
    obtain ⟨reg,low⟩ := mem_filter.mp hs
    have := (mem_regular.mp reg).2.2
    exact mem_filter.mpr ⟨reg,by omega⟩
  have few := (card_le_card triples).trans (fixed w hr v pos (by decide) (by omega))
  omega

def test (g k n h u₀ : ℕ) : Bool :=
  decide (1+(4*(n-4)-4)+min h (total g k n 3) +
    ADFinal.total (portion g k n h) (u₀-1)+ADNine.longCost n u₀ ≤
    n+(n-1)/4+UnequalHigh.pairCount (n-1-h))

theorem from_test (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (v : Valid F c g k) (pos : 0 < k) (hm : 5 ≤ W.card)
    (room : 2*W.card+6 ≤ n) (lo : 4 ≤ u₀) (top : u₀ ≤ W.card)
    (ok : test g k n W.card u₀ = true) : F.card ≤ szabo n := by
  have s : (smallProgressions F u₀).card ≤ (smallProgressions F 4).card +
      ADFinal.total (portion g k n W.card) (u₀-1) := by
    apply ADExtended.add_sizes (by decide : 1 ≤ 4)
    intro t low high
    rw [portion,ite_eq_left low]
    exact le_min (ADNine.fixed w (high.trans_le top))
      (fixed w hr v pos (by omega) (high.trans_le top))
  rw [test,decide_eq_true_eq,UnequalHigh.pair_eq] at ok
  have t := ADNine.long_bound (k := u₀) w (by omega)
  have b := combined w hr r hk v pos hm room
  have partition := UnequalHigh.partition w r hk
  have root := PairRay.rooted w.good w.inside w.point w.misses
  have base := base_decomp w.point
  rw [links_card w.point,card_board] at base
  unfold szabo
  omega

end
end Conjectures.Erdos272.Middle.ADDepthCount
